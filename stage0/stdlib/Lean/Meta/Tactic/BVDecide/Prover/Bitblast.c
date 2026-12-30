// Lean compiler output
// Module: Lean.Meta.Tactic.BVDecide.Prover.Bitblast
// Imports: public import Lean.Meta.Tactic.BVDecide.Prover.Basic public import Lean.Meta.Tactic.BVDecide.TacticContext import Lean.Meta.Native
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
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_PersistentArray_toArray___redArg(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
extern lean_object* l_Lean_trace_profiler;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_PersistentArray_append___redArg(lean_object*, lean_object*);
double lean_float_sub(double, double);
uint8_t lean_float_decLt(double, double);
extern lean_object* l_Lean_trace_profiler_useHeartbeats;
extern lean_object* l_Lean_trace_profiler_threshold;
double lean_float_of_nat(lean_object*);
double lean_float_div(double, double);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Name_isPrefixOf(lean_object*, lean_object*);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_IO_lazyPure___redArg(lean_object*);
lean_object* lean_io_error_to_string(lean_object*);
uint8_t l_Lean_Expr_hasSyntheticSorry(lean_object*);
extern lean_object* l_Lean_maxRecDepth;
struct lean_results_1 l_Lean_addAndCompile(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Kernel_enableDiag(lean_object*, uint8_t);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
uint16_t l_Lean_OptionFlags_ofOptions(lean_object*);
uint8_t l_Lean_Kernel_isDiagnosticsEnabled(lean_object*);
uint16_t lean_uint16_land(uint16_t, uint16_t);
uint8_t lean_uint16_dec_eq(uint16_t, uint16_t);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadWithOptionsCoreM_reportViolation(lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
uint64_t lean_uint64_of_nat(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_usize_of_nat(lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Std_Internal_Sat_AIG_toGraphviz_invEdgeStyle(uint8_t);
lean_object* lean_nat_land(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* lean_io_mono_nanos_now();
lean_object* lean_io_get_num_heartbeats();
struct lean_results_1 l_Lean_Meta_nativeEqTrue(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkStrLit(lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_SatAtBVLogical_proveFalse(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_ReifyM_atomsAssignmentMap___redArg(lean_object*);
lean_object* l_Lean_Meta_Tactic_BVDecide_reconstructCounterExample(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_runExternal(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
lean_object* l_System_FilePath_join(lean_object*, lean_object*);
struct lean_results_1 l_IO_FS_writeFile(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_LratCert_ofFile(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_bitblast(lean_object*);
lean_object* l_Std_Tactic_BVDecide_instHashableBVBit_hash___boxed(lean_object*);
lean_object* l_Std_Tactic_BVDecide_instDecidableEqBVBit___boxed(lean_object*, lean_object*);
lean_object* l_Std_Internal_Sat_AIG_toCNF_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_ByteArray_empty;
lean_object* lean_byte_array_push(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Options_set___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Options_set___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl_spec__1___closed__0 = (const lean_object*)&l_Lean_Options_set___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl_spec__1___closed__0_value;
static const lean_ctor_object l_Lean_Options_set___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Options_set___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl_spec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Options_set___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl_spec__1___closed__1 = (const lean_object*)&l_Lean_Options_set___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl_spec__1___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl_spec__1(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl_spec__1___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl___closed__1;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl___closed__2;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "compiler"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "extract_closed"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl___closed__3_value),LEAN_SCALAR_PTR_LITERAL(25, 100, 103, 244, 164, 70, 204, 201)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl___closed__4_value),LEAN_SCALAR_PTR_LITERAL(157, 223, 55, 216, 54, 195, 10, 164)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl___closed__5_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__0___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__0___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__1___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "Compiling proof certificate term"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___lam__0___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___lam__0___closed__0_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___lam__0___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___lam__0___closed__1_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___lam__0___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___lam__0___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 47, .m_capacity = 47, .m_length = 46, .m_data = "Compiling and evaluating reflection proof term"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___lam__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___lam__1___closed__0_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___lam__1___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___lam__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___lam__1___closed__1_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___lam__1___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___lam__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Compiling expr term"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___lam__2___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___lam__2___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___lam__2___closed__0_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___lam__2___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___lam__2___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___lam__2___closed__1_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___lam__2___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___lam__2___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__2_spec__3___redArg(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__4_spec__8(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__4_spec__8___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__2_spec__2_spec__3(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__2_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__3_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__3_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__2_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "<exception thrown while producing trace node message>"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__4___closed__0 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__4___closed__0_value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__4___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__4___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__4(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__2_spec__4(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__2_spec__4___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__2(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "sat"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__0_value),LEAN_SCALAR_PTR_LITERAL(211, 174, 49, 251, 64, 24, 251, 1)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__1_value),LEAN_SCALAR_PTR_LITERAL(194, 95, 140, 15, 16, 100, 236, 219)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__2_value),LEAN_SCALAR_PTR_LITERAL(174, 199, 37, 233, 64, 174, 173, 134)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__3_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___lam__0___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__4_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___lam__1___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__5_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Std"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__6_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "BVDecide"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__7_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "BVLogicalExpr"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__8 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__8_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__6_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__9_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__9_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__1_value),LEAN_SCALAR_PTR_LITERAL(77, 161, 28, 104, 237, 118, 82, 71)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__9_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__9_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__7_value),LEAN_SCALAR_PTR_LITERAL(160, 152, 89, 246, 197, 180, 246, 240)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__9_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__8_value),LEAN_SCALAR_PTR_LITERAL(170, 137, 185, 0, 130, 201, 136, 210)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__9 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__9_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__10;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__11 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__11_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "bv_decide"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__12 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__12_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__12_value),LEAN_SCALAR_PTR_LITERAL(33, 50, 202, 5, 86, 233, 189, 240)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__13 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__13_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "unsat_of_verifyBVExpr_eq_true"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__14 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__14_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 119, .m_capacity = 119, .m_length = 118, .m_data = "Tactic `bv_decide` failed: The LRAT certificate could not be verified; evaluating the following term returned `false`:"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__15 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__15_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__16;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Reflect"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__17 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__17_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "verifyBVExpr"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__18 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__18_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__19_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__6_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__19_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__19_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__1_value),LEAN_SCALAR_PTR_LITERAL(77, 161, 28, 104, 237, 118, 82, 71)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__19_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__19_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__7_value),LEAN_SCALAR_PTR_LITERAL(160, 152, 89, 246, 197, 180, 246, 240)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__19_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__19_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__17_value),LEAN_SCALAR_PTR_LITERAL(32, 92, 17, 213, 68, 211, 219, 250)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__19_value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__18_value),LEAN_SCALAR_PTR_LITERAL(98, 197, 94, 16, 136, 54, 174, 95)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__19 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__19_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__20;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__21_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__6_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__21_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__21_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__1_value),LEAN_SCALAR_PTR_LITERAL(77, 161, 28, 104, 237, 118, 82, 71)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__21_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__21_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__7_value),LEAN_SCALAR_PTR_LITERAL(160, 152, 89, 246, 197, 180, 246, 240)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__21_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__21_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__17_value),LEAN_SCALAR_PTR_LITERAL(32, 92, 17, 213, 68, 211, 219, 250)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__21_value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__14_value),LEAN_SCALAR_PTR_LITERAL(39, 247, 82, 233, 7, 29, 35, 28)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__21 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__21_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__22;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__23;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "String"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__24 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__24_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__24_value),LEAN_SCALAR_PTR_LITERAL(6, 130, 56, 8, 41, 104, 134, 43)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__25 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__25_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__26;
static const lean_closure_object l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___lam__2___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__27 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__27_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__4___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__4___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Obtaining external proof certificate"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__0___closed__0_value)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__0___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__0___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__0___closed__1_value)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__0___closed__2 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__0___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Converting AIG to CNF"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__1___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__1___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__1___closed__0_value)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__1___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__1___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__1___closed__1_value)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__1___closed__2 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "Bitblasting BVLogicalExpr to AIG"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__2___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__2___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__2___closed__0_value)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__2___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__2___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__2___closed__1_value)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__2___closed__2 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__2___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__3(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__5_spec__9___redArg(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__5_spec__9___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__8_spec__19(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__8_spec__19___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__5_spec__8___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__5_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__8(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__8___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__5(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__5___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_init___at___00Std_Internal_Sat_AIG_toCNF_State_empty___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__0_spec__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_init___at___00Std_Internal_Sat_AIG_toCNF_State_empty___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__0_spec__0___boxed(lean_object*);
static const lean_array_object l_Std_Internal_Sat_AIG_toCNF_State_empty___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Std_Internal_Sat_AIG_toCNF_State_empty___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__0___closed__0 = (const lean_object*)&l_Std_Internal_Sat_AIG_toCNF_State_empty___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toCNF_State_empty___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toCNF_State_empty___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__0___boxed(lean_object*);
static const lean_array_object l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__6___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__6___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__12___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "Preparing LRAT reflection term"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__12___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__12___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__12___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__12___closed__0_value)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__12___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__12___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__12___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__12___closed__1_value)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__12___closed__2 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__12___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__1_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__1___closed__0 = (const lean_object*)&l_Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__1___closed__0_value;
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__6_spec__12(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__6_spec__12___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__6(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__6___boxed(lean_object**);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__17_spec__24___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__17_spec__24___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__17___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__17___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__18_spec__26_spec__30_spec__31___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__18_spec__26_spec__30___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__18_spec__26___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__18_spec__26___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__18___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__18___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " -> "};
static const lean_object* l_Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15___redArg___closed__0 = (const lean_object*)&l_Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15___redArg___closed__0_value;
static const lean_string_object l_Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "; "};
static const lean_object* l_Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15___redArg___closed__1 = (const lean_object*)&l_Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15___redArg___closed__1_value;
static const lean_string_object l_Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ";"};
static const lean_object* l_Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15___redArg___closed__2 = (const lean_object*)&l_Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15___redArg___closed__2_value;
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__14___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = " [label=\""};
static const lean_object* l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__14___closed__0 = (const lean_object*)&l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__14___closed__0_value;
static const lean_string_object l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__14___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "false"};
static const lean_object* l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__14___closed__1 = (const lean_object*)&l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__14___closed__1_value;
static const lean_string_object l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__14___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "\", shape=box];"};
static const lean_object* l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__14___closed__2 = (const lean_object*)&l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__14___closed__2_value;
static const lean_string_object l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__14___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "x"};
static const lean_object* l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__14___closed__3 = (const lean_object*)&l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__14___closed__3_value;
static const lean_string_object l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__14___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__14___closed__4 = (const lean_object*)&l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__14___closed__4_value;
static const lean_string_object l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__14___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__14___closed__5 = (const lean_object*)&l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__14___closed__5_value;
static const lean_string_object l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__14___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "\", shape=doublecircle];"};
static const lean_object* l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__14___closed__6 = (const lean_object*)&l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__14___closed__6_value;
static const lean_string_object l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__14___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 21, .m_data = " ∧\",shape=trapezium];"};
static const lean_object* l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__14___closed__7 = (const lean_object*)&l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__14___closed__7_value;
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__14(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__14___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__16(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__16___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__17(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__17___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7___closed__0;
static lean_once_cell_t l_Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7___closed__1;
static const lean_string_object l_Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "Digraph AIG {"};
static const lean_object* l_Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7___closed__2 = (const lean_object*)&l_Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7___closed__2_value;
static const lean_string_object l_Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "}"};
static const lean_object* l_Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7___closed__3 = (const lean_object*)&l_Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7___closed__3_value;
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7(lean_object*);
static const lean_array_object l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__2___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__2___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__5_spec__10(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__5_spec__10___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__5(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__5___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3_spec__5_spec__7_spec__19_spec__24___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3_spec__5_spec__7_spec__19___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3_spec__5_spec__7___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3_spec__5_spec__7___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3_spec__5_spec__7___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3_spec__5_spec__7_spec__20___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3_spec__5_spec__7_spec__20___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3_spec__5_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10___closed__0_value;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "SAT solver found a counter example."};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10___closed__2;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "SAT solver found a proof."};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10___closed__3 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10___closed__3_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10___closed__4;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "."};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10___closed__5 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10___closed__5_value;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "aig.gv"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10___closed__6 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10___closed__6_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10___closed__7;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__13___boxed(lean_object**);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__9_spec__21(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__9_spec__21___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__9(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__9___boxed(lean_object**);
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_lratBitblaster___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__0___boxed, .m_arity = 14, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_lratBitblaster___closed__0_value;
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_lratBitblaster___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__1___boxed, .m_arity = 14, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_lratBitblaster___closed__1_value;
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_lratBitblaster___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__2___boxed, .m_arity = 14, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___closed__2 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_lratBitblaster___closed__2_value;
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_lratBitblaster___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Tactic_BVDecide_instHashableBVBit_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___closed__3 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_lratBitblaster___closed__3_value;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_lratBitblaster___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "bv"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___closed__4 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_lratBitblaster___closed__4_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_lratBitblaster___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__0_value),LEAN_SCALAR_PTR_LITERAL(211, 174, 49, 251, 64, 24, 251, 1)}};
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_lratBitblaster___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_lratBitblaster___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__1_value),LEAN_SCALAR_PTR_LITERAL(194, 95, 140, 15, 16, 100, 236, 219)}};
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_lratBitblaster___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_lratBitblaster___closed__5_value_aux_1),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_lratBitblaster___closed__4_value),LEAN_SCALAR_PTR_LITERAL(139, 41, 106, 94, 234, 34, 111, 146)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___closed__5 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_lratBitblaster___closed__5_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_lratBitblaster___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___closed__6;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_lratBitblaster___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "AIG has "};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___closed__7 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_lratBitblaster___closed__7_value;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_lratBitblaster___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = " nodes."};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___closed__8 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_lratBitblaster___closed__8_value;
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_lratBitblaster___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__12___boxed, .m_arity = 14, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___closed__9 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_lratBitblaster___closed__9_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_lratBitblaster(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__5_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__5_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__5_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__5_spec__8___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3_spec__5_spec__7(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3_spec__5_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__17(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__17___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__18(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__18___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3_spec__5_spec__7_spec__19(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3_spec__5_spec__7_spec__20(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3_spec__5_spec__7_spec__20___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__17_spec__24(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__17_spec__24___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__18_spec__26(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__18_spec__26___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3_spec__5_spec__7_spec__19_spec__24(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__18_spec__26_spec__30(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__18_spec__26_spec__30___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__18_spec__26_spec__30_spec__31(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_lratChecker___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_lratChecker___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__2_spec__4(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__2_spec__4___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__2_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__2_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__2_spec__3___redArg(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__2(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__2___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_lratChecker___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_lratChecker___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_lratChecker___redArg___closed__0_value;
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_lratChecker___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_lratChecker___redArg___lam__0___boxed, .m_arity = 13, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_lratChecker___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_lratChecker___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_lratChecker___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_lratChecker___redArg___closed__0_value)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_lratChecker___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_lratChecker___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_lratChecker___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_lratChecker___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_lratChecker(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_lratChecker___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__2_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl_spec__0(lean_object* v_opts_1_, lean_object* v_opt_2_){
_start:
{
lean_object* v_name_3_; lean_object* v_defValue_4_; lean_object* v_map_5_; lean_object* v___x_6_; 
v_name_3_ = lean_ctor_get(v_opt_2_, 0);
v_defValue_4_ = lean_ctor_get(v_opt_2_, 1);
v_map_5_ = lean_ctor_get(v_opts_1_, 0);
v___x_6_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_5_, v_name_3_);
if (!lean_is_scalar(v___x_6_))
{
lean_object* v_val_7_; 
v_val_7_ = lean_ctor_get(v___x_6_, 0);
lean_inc(v_val_7_);
lean_dec_ref_known(v___x_6_, 1);
if (lean_obj_tag(v_val_7_) == 3)
{
lean_object* v_v_8_; 
v_v_8_ = lean_ctor_get(v_val_7_, 0);
lean_inc(v_v_8_);
lean_dec_ref_known(v_val_7_, 1);
return v_v_8_;
}
else
{
lean_dec(v_val_7_);
lean_inc(v_defValue_4_);
return v_defValue_4_;
}
}
else
{
lean_inc(v_defValue_4_);
return v_defValue_4_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl_spec__0___boxed(lean_object* v_opts_9_, lean_object* v_opt_10_){
_start:
{
lean_object* v_res_11_; 
v_res_11_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl_spec__0(v_opts_9_, v_opt_10_);
lean_dec_ref(v_opt_10_);
lean_dec_ref(v_opts_9_);
return v_res_11_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl_spec__1(lean_object* v_o_15_, lean_object* v_k_16_, uint8_t v_v_17_){
_start:
{
lean_object* v_map_18_; uint8_t v_hasTrace_19_; lean_object* v___x_21_; uint8_t v_isShared_22_; uint8_t v_isSharedCheck_33_; 
v_map_18_ = lean_ctor_get(v_o_15_, 0);
v_hasTrace_19_ = lean_ctor_get_uint8(v_o_15_, sizeof(void*)*1);
v_isSharedCheck_33_ = !lean_is_exclusive(v_o_15_);
if (v_isSharedCheck_33_ == 0)
{
v___x_21_ = v_o_15_;
v_isShared_22_ = v_isSharedCheck_33_;
goto v_resetjp_20_;
}
else
{
lean_inc(v_map_18_);
lean_dec(v_o_15_);
v___x_21_ = lean_box(0);
v_isShared_22_ = v_isSharedCheck_33_;
goto v_resetjp_20_;
}
v_resetjp_20_:
{
lean_object* v___x_23_; lean_object* v___x_24_; 
v___x_23_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_23_, 0, v_v_17_);
lean_inc(v_k_16_);
v___x_24_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_16_, v___x_23_, v_map_18_);
if (v_hasTrace_19_ == 0)
{
lean_object* v___x_25_; uint8_t v___x_26_; lean_object* v___x_28_; 
v___x_25_ = ((lean_object*)(l_Lean_Options_set___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl_spec__1___closed__1));
v___x_26_ = l_Lean_Name_isPrefixOf(v___x_25_, v_k_16_);
lean_dec(v_k_16_);
if (v_isShared_22_ == 0)
{
lean_ctor_set(v___x_21_, 0, v___x_24_);
v___x_28_ = v___x_21_;
goto v_reusejp_27_;
}
else
{
lean_object* v_reuseFailAlloc_29_; 
v_reuseFailAlloc_29_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_29_, 0, v___x_24_);
v___x_28_ = v_reuseFailAlloc_29_;
goto v_reusejp_27_;
}
v_reusejp_27_:
{
lean_ctor_set_uint8(v___x_28_, sizeof(void*)*1, v___x_26_);
return v___x_28_;
}
}
else
{
lean_object* v___x_31_; 
lean_dec(v_k_16_);
if (v_isShared_22_ == 0)
{
lean_ctor_set(v___x_21_, 0, v___x_24_);
v___x_31_ = v___x_21_;
goto v_reusejp_30_;
}
else
{
lean_object* v_reuseFailAlloc_32_; 
v_reuseFailAlloc_32_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_32_, 0, v___x_24_);
lean_ctor_set_uint8(v_reuseFailAlloc_32_, sizeof(void*)*1, v_hasTrace_19_);
v___x_31_ = v_reuseFailAlloc_32_;
goto v_reusejp_30_;
}
v_reusejp_30_:
{
return v___x_31_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl_spec__1___boxed(lean_object* v_o_34_, lean_object* v_k_35_, lean_object* v_v_36_){
_start:
{
uint8_t v_v_boxed_37_; lean_object* v_res_38_; 
v_v_boxed_37_ = lean_unbox(v_v_36_);
v_res_38_ = l_Lean_Options_set___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl_spec__1(v_o_34_, v_k_35_, v_v_boxed_37_);
return v_res_38_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl___closed__0(void){
_start:
{
lean_object* v___x_39_; 
v___x_39_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_39_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl___closed__1(void){
_start:
{
lean_object* v___x_40_; lean_object* v___x_41_; 
v___x_40_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl___closed__0, &l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl___closed__0_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl___closed__0);
v___x_41_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_41_, 0, v___x_40_);
return v___x_41_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl___closed__2(void){
_start:
{
lean_object* v___x_42_; lean_object* v___x_43_; 
v___x_42_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl___closed__1);
v___x_43_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_43_, 0, v___x_42_);
lean_ctor_set(v___x_43_, 1, v___x_42_);
return v___x_43_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl(lean_object* v_name_49_, lean_object* v_value_50_, lean_object* v_type_51_, lean_object* v_a_52_, lean_object* v_a_53_){
_start:
{
lean_object* v_toCold_55_; lean_object* v_currRecDepth_56_; lean_object* v_ref_57_; uint8_t v_suppressElabErrors_58_; uint8_t v_checkDeprecated_59_; uint8_t v_isRecordingDeps_60_; lean_object* v_fileName_61_; lean_object* v_fileMap_62_; lean_object* v_options_63_; lean_object* v_currNamespace_64_; lean_object* v_openDecls_65_; lean_object* v_initHeartbeats_66_; lean_object* v_maxHeartbeats_67_; lean_object* v_quotContext_68_; lean_object* v_currMacroScope_69_; lean_object* v_cancelTk_x3f_70_; lean_object* v_inheritedTraceOptions_71_; lean_object* v___x_72_; lean_object* v___x_73_; lean_object* v___x_74_; uint8_t v___x_75_; lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; uint8_t v___x_79_; uint8_t v___x_80_; uint16_t v___y_82_; lean_object* v___y_83_; lean_object* v_fileName_84_; lean_object* v_fileMap_85_; lean_object* v_currNamespace_86_; lean_object* v_openDecls_87_; lean_object* v_initHeartbeats_88_; lean_object* v_maxHeartbeats_89_; lean_object* v_quotContext_90_; lean_object* v_currMacroScope_91_; lean_object* v_cancelTk_x3f_92_; lean_object* v_inheritedTraceOptions_93_; lean_object* v_currRecDepth_94_; lean_object* v_ref_95_; uint8_t v_suppressElabErrors_96_; uint8_t v_checkDeprecated_97_; uint8_t v_isRecordingDeps_98_; lean_object* v___y_99_; uint8_t v___y_107_; lean_object* v___y_108_; uint16_t v___y_109_; lean_object* v___y_132_; 
v_toCold_55_ = lean_ctor_get(v_a_52_, 0);
v_currRecDepth_56_ = lean_ctor_get(v_a_52_, 1);
v_ref_57_ = lean_ctor_get(v_a_52_, 2);
v_suppressElabErrors_58_ = lean_ctor_get_uint8(v_a_52_, sizeof(void*)*3 + 2);
v_checkDeprecated_59_ = lean_ctor_get_uint8(v_a_52_, sizeof(void*)*3 + 3);
v_isRecordingDeps_60_ = lean_ctor_get_uint8(v_a_52_, sizeof(void*)*3 + 4);
v_fileName_61_ = lean_ctor_get(v_toCold_55_, 0);
v_fileMap_62_ = lean_ctor_get(v_toCold_55_, 1);
v_options_63_ = lean_ctor_get(v_toCold_55_, 2);
v_currNamespace_64_ = lean_ctor_get(v_toCold_55_, 4);
v_openDecls_65_ = lean_ctor_get(v_toCold_55_, 5);
v_initHeartbeats_66_ = lean_ctor_get(v_toCold_55_, 6);
v_maxHeartbeats_67_ = lean_ctor_get(v_toCold_55_, 7);
v_quotContext_68_ = lean_ctor_get(v_toCold_55_, 8);
v_currMacroScope_69_ = lean_ctor_get(v_toCold_55_, 9);
v_cancelTk_x3f_70_ = lean_ctor_get(v_toCold_55_, 10);
v_inheritedTraceOptions_71_ = lean_ctor_get(v_toCold_55_, 11);
v___x_72_ = lean_box(0);
lean_inc(v_name_49_);
v___x_73_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_73_, 0, v_name_49_);
lean_ctor_set(v___x_73_, 1, v___x_72_);
lean_ctor_set(v___x_73_, 2, v_type_51_);
v___x_74_ = lean_box(1);
v___x_75_ = 1;
v___x_76_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_76_, 0, v_name_49_);
lean_ctor_set(v___x_76_, 1, v___x_72_);
v___x_77_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_77_, 0, v___x_73_);
lean_ctor_set(v___x_77_, 1, v_value_50_);
lean_ctor_set(v___x_77_, 2, v___x_74_);
lean_ctor_set(v___x_77_, 3, v___x_76_);
lean_ctor_set_uint8(v___x_77_, sizeof(void*)*4, v___x_75_);
v___x_78_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_78_, 0, v___x_77_);
v___x_79_ = 1;
v___x_80_ = 0;
if (v_isRecordingDeps_60_ == 0)
{
lean_object* v___x_141_; lean_object* v___x_142_; 
v___x_141_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl___closed__5));
lean_inc_ref(v_options_63_);
v___x_142_ = l_Lean_Options_set___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl_spec__1(v_options_63_, v___x_141_, v_isRecordingDeps_60_);
v___y_132_ = v___x_142_;
goto v___jp_131_;
}
else
{
lean_object* v___x_143_; 
lean_inc_ref(v_options_63_);
v___x_143_ = l_Lean_Core_instMonadWithOptionsCoreM_reportViolation(v_options_63_);
v___y_132_ = v___x_143_;
goto v___jp_131_;
}
v___jp_81_:
{
lean_object* v___x_100_; lean_object* v___x_101_; lean_object* v___x_102_; lean_object* v___x_103_; lean_object* v___y_104_; uint8_t v___y_105_; 
v___x_100_ = l_Lean_maxRecDepth;
v___x_101_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl_spec__0(v___y_83_, v___x_100_);
v___x_102_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_102_, 0, v_fileName_84_);
lean_ctor_set(v___x_102_, 1, v_fileMap_85_);
lean_ctor_set(v___x_102_, 2, v___y_83_);
lean_ctor_set(v___x_102_, 3, v___x_101_);
lean_ctor_set(v___x_102_, 4, v_currNamespace_86_);
lean_ctor_set(v___x_102_, 5, v_openDecls_87_);
lean_ctor_set(v___x_102_, 6, v_initHeartbeats_88_);
lean_ctor_set(v___x_102_, 7, v_maxHeartbeats_89_);
lean_ctor_set(v___x_102_, 8, v_quotContext_90_);
lean_ctor_set(v___x_102_, 9, v_currMacroScope_91_);
lean_ctor_set(v___x_102_, 10, v_cancelTk_x3f_92_);
lean_ctor_set(v___x_102_, 11, v_inheritedTraceOptions_93_);
lean_inc(v_ref_95_);
lean_inc(v_currRecDepth_94_);
v___x_103_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_103_, 0, v___x_102_);
lean_ctor_set(v___x_103_, 1, v_currRecDepth_94_);
lean_ctor_set(v___x_103_, 2, v_ref_95_);
lean_ctor_set_uint16(v___x_103_, sizeof(void*)*3, v___y_82_);
lean_ctor_set_uint8(v___x_103_, sizeof(void*)*3 + 2, v_suppressElabErrors_96_);
lean_ctor_set_uint8(v___x_103_, sizeof(void*)*3 + 3, v_checkDeprecated_97_);
lean_ctor_set_uint8(v___x_103_, sizeof(void*)*3 + 4, v_isRecordingDeps_98_);
{
struct lean_results_1 _res = l_Lean_addAndCompile(v___x_78_, v___x_79_, v___x_80_, v___x_103_, v___y_99_);
v___y_104_ = _res.v0;
v___y_105_ = _res.v1;
}
lean_dec_ref_known(v___x_103_, 3);
struct lean_results_1 _res = {v___y_104_, v___y_105_};
return _res;
}
v___jp_106_:
{
lean_object* v___x_110_; lean_object* v_env_111_; lean_object* v_nextMacroScope_112_; lean_object* v_ngen_113_; lean_object* v_auxDeclNGen_114_; lean_object* v_traceState_115_; lean_object* v_recordedDeps_116_; lean_object* v_messages_117_; lean_object* v_infoState_118_; lean_object* v_snapshotTasks_119_; lean_object* v___x_121_; uint8_t v_isShared_122_; uint8_t v_isSharedCheck_129_; 
v___x_110_ = lean_st_ref_take(v_a_53_);
v_env_111_ = lean_ctor_get(v___x_110_, 0);
v_nextMacroScope_112_ = lean_ctor_get(v___x_110_, 1);
v_ngen_113_ = lean_ctor_get(v___x_110_, 2);
v_auxDeclNGen_114_ = lean_ctor_get(v___x_110_, 3);
v_traceState_115_ = lean_ctor_get(v___x_110_, 4);
v_recordedDeps_116_ = lean_ctor_get(v___x_110_, 6);
v_messages_117_ = lean_ctor_get(v___x_110_, 7);
v_infoState_118_ = lean_ctor_get(v___x_110_, 8);
v_snapshotTasks_119_ = lean_ctor_get(v___x_110_, 9);
v_isSharedCheck_129_ = !lean_is_exclusive(v___x_110_);
if (v_isSharedCheck_129_ == 0)
{
lean_object* v_unused_130_; 
v_unused_130_ = lean_ctor_get(v___x_110_, 5);
lean_dec(v_unused_130_);
v___x_121_ = v___x_110_;
v_isShared_122_ = v_isSharedCheck_129_;
goto v_resetjp_120_;
}
else
{
lean_inc(v_snapshotTasks_119_);
lean_inc(v_infoState_118_);
lean_inc(v_messages_117_);
lean_inc(v_recordedDeps_116_);
lean_inc(v_traceState_115_);
lean_inc(v_auxDeclNGen_114_);
lean_inc(v_ngen_113_);
lean_inc(v_nextMacroScope_112_);
lean_inc(v_env_111_);
lean_dec(v___x_110_);
v___x_121_ = lean_box(0);
v_isShared_122_ = v_isSharedCheck_129_;
goto v_resetjp_120_;
}
v_resetjp_120_:
{
lean_object* v___x_123_; lean_object* v___x_124_; lean_object* v___x_126_; 
v___x_123_ = l_Lean_Kernel_enableDiag(v_env_111_, v___y_107_);
v___x_124_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl___closed__2, &l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl___closed__2_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl___closed__2);
if (v_isShared_122_ == 0)
{
lean_ctor_set(v___x_121_, 5, v___x_124_);
lean_ctor_set(v___x_121_, 0, v___x_123_);
v___x_126_ = v___x_121_;
goto v_reusejp_125_;
}
else
{
lean_object* v_reuseFailAlloc_128_; 
v_reuseFailAlloc_128_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_128_, 0, v___x_123_);
lean_ctor_set(v_reuseFailAlloc_128_, 1, v_nextMacroScope_112_);
lean_ctor_set(v_reuseFailAlloc_128_, 2, v_ngen_113_);
lean_ctor_set(v_reuseFailAlloc_128_, 3, v_auxDeclNGen_114_);
lean_ctor_set(v_reuseFailAlloc_128_, 4, v_traceState_115_);
lean_ctor_set(v_reuseFailAlloc_128_, 5, v___x_124_);
lean_ctor_set(v_reuseFailAlloc_128_, 6, v_recordedDeps_116_);
lean_ctor_set(v_reuseFailAlloc_128_, 7, v_messages_117_);
lean_ctor_set(v_reuseFailAlloc_128_, 8, v_infoState_118_);
lean_ctor_set(v_reuseFailAlloc_128_, 9, v_snapshotTasks_119_);
v___x_126_ = v_reuseFailAlloc_128_;
goto v_reusejp_125_;
}
v_reusejp_125_:
{
lean_object* v___x_127_; 
v___x_127_ = lean_st_ref_put(v_a_53_, v___x_126_);
lean_inc_ref(v_inheritedTraceOptions_71_);
lean_inc(v_cancelTk_x3f_70_);
lean_inc(v_currMacroScope_69_);
lean_inc(v_quotContext_68_);
lean_inc(v_maxHeartbeats_67_);
lean_inc(v_initHeartbeats_66_);
lean_inc(v_openDecls_65_);
lean_inc(v_currNamespace_64_);
lean_inc_ref(v_fileMap_62_);
lean_inc_ref(v_fileName_61_);
v___y_82_ = v___y_109_;
v___y_83_ = v___y_108_;
v_fileName_84_ = v_fileName_61_;
v_fileMap_85_ = v_fileMap_62_;
v_currNamespace_86_ = v_currNamespace_64_;
v_openDecls_87_ = v_openDecls_65_;
v_initHeartbeats_88_ = v_initHeartbeats_66_;
v_maxHeartbeats_89_ = v_maxHeartbeats_67_;
v_quotContext_90_ = v_quotContext_68_;
v_currMacroScope_91_ = v_currMacroScope_69_;
v_cancelTk_x3f_92_ = v_cancelTk_x3f_70_;
v_inheritedTraceOptions_93_ = v_inheritedTraceOptions_71_;
v_currRecDepth_94_ = v_currRecDepth_56_;
v_ref_95_ = v_ref_57_;
v_suppressElabErrors_96_ = v_suppressElabErrors_58_;
v_checkDeprecated_97_ = v_checkDeprecated_59_;
v_isRecordingDeps_98_ = v_isRecordingDeps_60_;
v___y_99_ = v_a_53_;
goto v___jp_81_;
}
}
}
v___jp_131_:
{
uint16_t v___x_133_; lean_object* v___x_134_; lean_object* v_env_135_; uint8_t v___x_136_; uint16_t v___x_137_; uint16_t v___x_138_; uint16_t v___x_139_; uint8_t v___x_140_; 
v___x_133_ = l_Lean_OptionFlags_ofOptions(v___y_132_);
v___x_134_ = lean_st_ref_get(v_a_53_);
v_env_135_ = lean_ctor_get(v___x_134_, 0);
lean_inc_ref(v_env_135_);
lean_dec(v___x_134_);
v___x_136_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_135_);
lean_dec_ref(v_env_135_);
v___x_137_ = 512;
v___x_138_ = lean_uint16_land(v___x_133_, v___x_137_);
v___x_139_ = 0;
v___x_140_ = lean_uint16_dec_eq(v___x_138_, v___x_139_);
if (v___x_140_ == 0)
{
if (v___x_136_ == 0)
{
v___y_107_ = v___x_79_;
v___y_108_ = v___y_132_;
v___y_109_ = v___x_133_;
goto v___jp_106_;
}
else
{
lean_inc_ref(v_inheritedTraceOptions_71_);
lean_inc(v_cancelTk_x3f_70_);
lean_inc(v_currMacroScope_69_);
lean_inc(v_quotContext_68_);
lean_inc(v_maxHeartbeats_67_);
lean_inc(v_initHeartbeats_66_);
lean_inc(v_openDecls_65_);
lean_inc(v_currNamespace_64_);
lean_inc_ref(v_fileMap_62_);
lean_inc_ref(v_fileName_61_);
v___y_82_ = v___x_133_;
v___y_83_ = v___y_132_;
v_fileName_84_ = v_fileName_61_;
v_fileMap_85_ = v_fileMap_62_;
v_currNamespace_86_ = v_currNamespace_64_;
v_openDecls_87_ = v_openDecls_65_;
v_initHeartbeats_88_ = v_initHeartbeats_66_;
v_maxHeartbeats_89_ = v_maxHeartbeats_67_;
v_quotContext_90_ = v_quotContext_68_;
v_currMacroScope_91_ = v_currMacroScope_69_;
v_cancelTk_x3f_92_ = v_cancelTk_x3f_70_;
v_inheritedTraceOptions_93_ = v_inheritedTraceOptions_71_;
v_currRecDepth_94_ = v_currRecDepth_56_;
v_ref_95_ = v_ref_57_;
v_suppressElabErrors_96_ = v_suppressElabErrors_58_;
v_checkDeprecated_97_ = v_checkDeprecated_59_;
v_isRecordingDeps_98_ = v_isRecordingDeps_60_;
v___y_99_ = v_a_53_;
goto v___jp_81_;
}
}
else
{
if (v___x_136_ == 0)
{
lean_inc_ref(v_inheritedTraceOptions_71_);
lean_inc(v_cancelTk_x3f_70_);
lean_inc(v_currMacroScope_69_);
lean_inc(v_quotContext_68_);
lean_inc(v_maxHeartbeats_67_);
lean_inc(v_initHeartbeats_66_);
lean_inc(v_openDecls_65_);
lean_inc(v_currNamespace_64_);
lean_inc_ref(v_fileMap_62_);
lean_inc_ref(v_fileName_61_);
v___y_82_ = v___x_133_;
v___y_83_ = v___y_132_;
v_fileName_84_ = v_fileName_61_;
v_fileMap_85_ = v_fileMap_62_;
v_currNamespace_86_ = v_currNamespace_64_;
v_openDecls_87_ = v_openDecls_65_;
v_initHeartbeats_88_ = v_initHeartbeats_66_;
v_maxHeartbeats_89_ = v_maxHeartbeats_67_;
v_quotContext_90_ = v_quotContext_68_;
v_currMacroScope_91_ = v_currMacroScope_69_;
v_cancelTk_x3f_92_ = v_cancelTk_x3f_70_;
v_inheritedTraceOptions_93_ = v_inheritedTraceOptions_71_;
v_currRecDepth_94_ = v_currRecDepth_56_;
v_ref_95_ = v_ref_57_;
v_suppressElabErrors_96_ = v_suppressElabErrors_58_;
v_checkDeprecated_97_ = v_checkDeprecated_59_;
v_isRecordingDeps_98_ = v_isRecordingDeps_60_;
v___y_99_ = v_a_53_;
goto v___jp_81_;
}
else
{
v___y_107_ = v___x_80_;
v___y_108_ = v___y_132_;
v___y_109_ = v___x_133_;
goto v___jp_106_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl___boxed(lean_object* v_name_144_, lean_object* v_value_145_, lean_object* v_type_146_, lean_object* v_a_147_, lean_object* v_a_148_, lean_object* v_a_149_){
_start:
{
lean_object* v_res_150_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl(v_name_144_, v_value_145_, v_type_146_, v_a_147_, v_a_148_);
v_res_150_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_150_, 0, _res.v0);
}
lean_dec(v_a_148_);
lean_dec_ref(v_a_147_);
return v_res_150_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_151_; lean_object* v___x_152_; lean_object* v___x_153_; 
v___x_151_ = lean_unsigned_to_nat(32u);
v___x_152_ = lean_mk_empty_array_with_capacity(v___x_151_);
v___x_153_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_153_, 0, v___x_152_);
return v___x_153_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__0___redArg___closed__1(void){
_start:
{
size_t v___x_154_; lean_object* v___x_155_; lean_object* v___x_156_; lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v___x_159_; 
v___x_154_ = ((size_t)5ULL);
v___x_155_ = lean_unsigned_to_nat(0u);
v___x_156_ = lean_unsigned_to_nat(32u);
v___x_157_ = lean_mk_empty_array_with_capacity(v___x_156_);
v___x_158_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__0___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__0___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__0___redArg___closed__0);
v___x_159_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_159_, 0, v___x_158_);
lean_ctor_set(v___x_159_, 1, v___x_157_);
lean_ctor_set(v___x_159_, 2, v___x_155_);
lean_ctor_set(v___x_159_, 3, v___x_155_);
lean_ctor_set_usize(v___x_159_, 4, v___x_154_);
return v___x_159_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__0___redArg(lean_object* v___y_160_){
_start:
{
lean_object* v___x_162_; lean_object* v_traceState_163_; lean_object* v_traces_164_; lean_object* v___x_165_; lean_object* v_traceState_166_; lean_object* v_env_167_; lean_object* v_nextMacroScope_168_; lean_object* v_ngen_169_; lean_object* v_auxDeclNGen_170_; lean_object* v_cache_171_; lean_object* v_recordedDeps_172_; lean_object* v_messages_173_; lean_object* v_infoState_174_; lean_object* v_snapshotTasks_175_; lean_object* v___x_177_; uint8_t v_isShared_178_; uint8_t v_isSharedCheck_194_; 
v___x_162_ = lean_st_ref_get(v___y_160_);
v_traceState_163_ = lean_ctor_get(v___x_162_, 4);
lean_inc_ref(v_traceState_163_);
lean_dec(v___x_162_);
v_traces_164_ = lean_ctor_get(v_traceState_163_, 0);
lean_inc_ref(v_traces_164_);
lean_dec_ref(v_traceState_163_);
v___x_165_ = lean_st_ref_take(v___y_160_);
v_traceState_166_ = lean_ctor_get(v___x_165_, 4);
v_env_167_ = lean_ctor_get(v___x_165_, 0);
v_nextMacroScope_168_ = lean_ctor_get(v___x_165_, 1);
v_ngen_169_ = lean_ctor_get(v___x_165_, 2);
v_auxDeclNGen_170_ = lean_ctor_get(v___x_165_, 3);
v_cache_171_ = lean_ctor_get(v___x_165_, 5);
v_recordedDeps_172_ = lean_ctor_get(v___x_165_, 6);
v_messages_173_ = lean_ctor_get(v___x_165_, 7);
v_infoState_174_ = lean_ctor_get(v___x_165_, 8);
v_snapshotTasks_175_ = lean_ctor_get(v___x_165_, 9);
v_isSharedCheck_194_ = !lean_is_exclusive(v___x_165_);
if (v_isSharedCheck_194_ == 0)
{
v___x_177_ = v___x_165_;
v_isShared_178_ = v_isSharedCheck_194_;
goto v_resetjp_176_;
}
else
{
lean_inc(v_snapshotTasks_175_);
lean_inc(v_infoState_174_);
lean_inc(v_messages_173_);
lean_inc(v_recordedDeps_172_);
lean_inc(v_cache_171_);
lean_inc(v_traceState_166_);
lean_inc(v_auxDeclNGen_170_);
lean_inc(v_ngen_169_);
lean_inc(v_nextMacroScope_168_);
lean_inc(v_env_167_);
lean_dec(v___x_165_);
v___x_177_ = lean_box(0);
v_isShared_178_ = v_isSharedCheck_194_;
goto v_resetjp_176_;
}
v_resetjp_176_:
{
uint64_t v_tid_179_; lean_object* v___x_181_; uint8_t v_isShared_182_; uint8_t v_isSharedCheck_192_; 
v_tid_179_ = lean_ctor_get_uint64(v_traceState_166_, sizeof(void*)*1);
v_isSharedCheck_192_ = !lean_is_exclusive(v_traceState_166_);
if (v_isSharedCheck_192_ == 0)
{
lean_object* v_unused_193_; 
v_unused_193_ = lean_ctor_get(v_traceState_166_, 0);
lean_dec(v_unused_193_);
v___x_181_ = v_traceState_166_;
v_isShared_182_ = v_isSharedCheck_192_;
goto v_resetjp_180_;
}
else
{
lean_dec(v_traceState_166_);
v___x_181_ = lean_box(0);
v_isShared_182_ = v_isSharedCheck_192_;
goto v_resetjp_180_;
}
v_resetjp_180_:
{
lean_object* v___x_183_; lean_object* v___x_185_; 
v___x_183_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__0___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__0___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__0___redArg___closed__1);
if (v_isShared_182_ == 0)
{
lean_ctor_set(v___x_181_, 0, v___x_183_);
v___x_185_ = v___x_181_;
goto v_reusejp_184_;
}
else
{
lean_object* v_reuseFailAlloc_191_; 
v_reuseFailAlloc_191_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_191_, 0, v___x_183_);
lean_ctor_set_uint64(v_reuseFailAlloc_191_, sizeof(void*)*1, v_tid_179_);
v___x_185_ = v_reuseFailAlloc_191_;
goto v_reusejp_184_;
}
v_reusejp_184_:
{
lean_object* v___x_187_; 
if (v_isShared_178_ == 0)
{
lean_ctor_set(v___x_177_, 4, v___x_185_);
v___x_187_ = v___x_177_;
goto v_reusejp_186_;
}
else
{
lean_object* v_reuseFailAlloc_190_; 
v_reuseFailAlloc_190_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_190_, 0, v_env_167_);
lean_ctor_set(v_reuseFailAlloc_190_, 1, v_nextMacroScope_168_);
lean_ctor_set(v_reuseFailAlloc_190_, 2, v_ngen_169_);
lean_ctor_set(v_reuseFailAlloc_190_, 3, v_auxDeclNGen_170_);
lean_ctor_set(v_reuseFailAlloc_190_, 4, v___x_185_);
lean_ctor_set(v_reuseFailAlloc_190_, 5, v_cache_171_);
lean_ctor_set(v_reuseFailAlloc_190_, 6, v_recordedDeps_172_);
lean_ctor_set(v_reuseFailAlloc_190_, 7, v_messages_173_);
lean_ctor_set(v_reuseFailAlloc_190_, 8, v_infoState_174_);
lean_ctor_set(v_reuseFailAlloc_190_, 9, v_snapshotTasks_175_);
v___x_187_ = v_reuseFailAlloc_190_;
goto v_reusejp_186_;
}
v_reusejp_186_:
{
lean_object* v___x_188_; uint8_t v_tag_189_; 
v___x_188_ = lean_st_ref_put(v___y_160_, v___x_187_);
v_tag_189_ = 0;
struct lean_results_1 _res = {v_traces_164_, v_tag_189_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__0___redArg___boxed(lean_object* v___y_195_, lean_object* v___y_196_){
_start:
{
lean_object* v_res_197_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__0___redArg(v___y_195_);
v_res_197_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_197_, 0, _res.v0);
}
lean_dec(v___y_195_);
return v_res_197_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__0(lean_object* v___y_198_, lean_object* v___y_199_, lean_object* v___y_200_, lean_object* v___y_201_){
_start:
{
return l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__0___redArg(v___y_201_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__0___boxed(lean_object* v___y_205_, lean_object* v___y_206_, lean_object* v___y_207_, lean_object* v___y_208_, lean_object* v___y_209_){
_start:
{
lean_object* v_res_210_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__0(v___y_205_, v___y_206_, v___y_207_, v___y_208_);
v_res_210_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_210_, 0, _res.v0);
}
lean_dec(v___y_208_);
lean_dec_ref(v___y_207_);
lean_dec(v___y_206_);
lean_dec_ref(v___y_205_);
return v_res_210_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__1(lean_object* v_opts_211_, lean_object* v_opt_212_){
_start:
{
lean_object* v_name_213_; lean_object* v_defValue_214_; lean_object* v_map_215_; lean_object* v___x_216_; 
v_name_213_ = lean_ctor_get(v_opt_212_, 0);
v_defValue_214_ = lean_ctor_get(v_opt_212_, 1);
v_map_215_ = lean_ctor_get(v_opts_211_, 0);
v___x_216_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_215_, v_name_213_);
if (!lean_is_scalar(v___x_216_))
{
lean_object* v_val_218_; 
v_val_218_ = lean_ctor_get(v___x_216_, 0);
lean_inc(v_val_218_);
lean_dec_ref_known(v___x_216_, 1);
if (lean_obj_tag(v_val_218_) == 1)
{
uint8_t v_v_219_; 
v_v_219_ = lean_ctor_get_uint8(v_val_218_, 0);
lean_dec_ref_known(v_val_218_, 0);
return v_v_219_;
}
else
{
uint8_t v___x_220_; 
lean_dec(v_val_218_);
v___x_220_ = lean_unbox(v_defValue_214_);
return v___x_220_;
}
}
else
{
uint8_t v___x_217_; 
v___x_217_ = lean_unbox(v_defValue_214_);
return v___x_217_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__1___boxed(lean_object* v_opts_221_, lean_object* v_opt_222_){
_start:
{
uint8_t v_res_223_; lean_object* v_r_224_; 
v_res_223_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__1(v_opts_221_, v_opt_222_);
lean_dec_ref(v_opt_222_);
lean_dec_ref(v_opts_221_);
v_r_224_ = lean_box(v_res_223_);
return v_r_224_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___lam__0(lean_object* v_x_230_, lean_object* v___y_231_, lean_object* v___y_232_, lean_object* v___y_233_, lean_object* v___y_234_){
_start:
{
lean_object* v___x_236_; uint8_t v_tag_237_; 
v___x_236_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___lam__0___closed__2));
v_tag_237_ = 0;
struct lean_results_1 _res = {v___x_236_, v_tag_237_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___lam__0___boxed(lean_object* v_x_238_, lean_object* v___y_239_, lean_object* v___y_240_, lean_object* v___y_241_, lean_object* v___y_242_, lean_object* v___y_243_){
_start:
{
lean_object* v_res_244_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___lam__0(v_x_238_, v___y_239_, v___y_240_, v___y_241_, v___y_242_);
v_res_244_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_244_, 0, _res.v0);
}
lean_dec(v___y_242_);
lean_dec_ref(v___y_241_);
lean_dec(v___y_240_);
lean_dec_ref(v___y_239_);
lean_dec_ref(v_x_238_);
return v_res_244_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___lam__1(lean_object* v_x_250_, lean_object* v___y_251_, lean_object* v___y_252_, lean_object* v___y_253_, lean_object* v___y_254_){
_start:
{
lean_object* v___x_256_; uint8_t v_tag_257_; 
v___x_256_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___lam__1___closed__2));
v_tag_257_ = 0;
struct lean_results_1 _res = {v___x_256_, v_tag_257_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___lam__1___boxed(lean_object* v_x_258_, lean_object* v___y_259_, lean_object* v___y_260_, lean_object* v___y_261_, lean_object* v___y_262_, lean_object* v___y_263_){
_start:
{
lean_object* v_res_264_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___lam__1(v_x_258_, v___y_259_, v___y_260_, v___y_261_, v___y_262_);
v_res_264_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_264_, 0, _res.v0);
}
lean_dec(v___y_262_);
lean_dec_ref(v___y_261_);
lean_dec(v___y_260_);
lean_dec_ref(v___y_259_);
lean_dec_ref(v_x_258_);
return v_res_264_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___lam__2(lean_object* v_x_270_, lean_object* v___y_271_, lean_object* v___y_272_, lean_object* v___y_273_, lean_object* v___y_274_){
_start:
{
lean_object* v___x_276_; uint8_t v_tag_277_; 
v___x_276_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___lam__2___closed__2));
v_tag_277_ = 0;
struct lean_results_1 _res = {v___x_276_, v_tag_277_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___lam__2___boxed(lean_object* v_x_278_, lean_object* v___y_279_, lean_object* v___y_280_, lean_object* v___y_281_, lean_object* v___y_282_, lean_object* v___y_283_){
_start:
{
lean_object* v_res_284_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___lam__2(v_x_278_, v___y_279_, v___y_280_, v___y_281_, v___y_282_);
v_res_284_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_284_, 0, _res.v0);
}
lean_dec(v___y_282_);
lean_dec_ref(v___y_281_);
lean_dec(v___y_280_);
lean_dec_ref(v___y_279_);
lean_dec_ref(v_x_278_);
return v_res_284_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__2_spec__3___redArg(lean_object* v_x_285_){
_start:
{
if (lean_ptr_tag(v_x_285_) == 0)
{
lean_object* v_a_287_; uint8_t v_tag_288_; 
v_a_287_ = lean_ctor_get(v_x_285_, 0);
v_tag_288_ = 1;
lean_inc(v_a_287_);
struct lean_results_1 _res = {v_a_287_, v_tag_288_};
return _res;
}
else
{
lean_object* v_a_289_; uint8_t v_tag_290_; 
v_a_289_ = lean_ctor_get(v_x_285_, 0);
v_tag_290_ = 0;
lean_inc(v_a_289_);
struct lean_results_1 _res = {v_a_289_, v_tag_290_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__2_spec__3___redArg___boxed(lean_object* v_x_291_, lean_object* v___y_292_){
_start:
{
lean_object* v_res_293_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__2_spec__3___redArg(v_x_291_);
v_res_293_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_293_, 0, _res.v0);
}
lean_dec_ref(v_x_291_);
return v_res_293_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__4_spec__8(lean_object* v_e_294_){
_start:
{
if (lean_ptr_tag(v_e_294_) == 0)
{
uint8_t v___x_295_; 
v___x_295_ = 2;
return v___x_295_;
}
else
{
uint8_t v___x_296_; 
v___x_296_ = 0;
return v___x_296_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__4_spec__8___boxed(lean_object* v_e_297_){
_start:
{
uint8_t v_res_298_; lean_object* v_r_299_; 
v_res_298_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__4_spec__8(v_e_297_);
lean_dec_ref(v_e_297_);
v_r_299_ = lean_box(v_res_298_);
return v_r_299_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__2_spec__2_spec__3(size_t v_sz_300_, size_t v_i_301_, lean_object* v_bs_302_){
_start:
{
uint8_t v___x_303_; 
v___x_303_ = lean_usize_dec_lt(v_i_301_, v_sz_300_);
if (v___x_303_ == 0)
{
return v_bs_302_;
}
else
{
lean_object* v_v_304_; lean_object* v_msg_305_; lean_object* v___x_306_; lean_object* v_bs_x27_307_; size_t v___x_308_; size_t v___x_309_; lean_object* v___x_310_; 
v_v_304_ = lean_array_uget_borrowed(v_bs_302_, v_i_301_);
v_msg_305_ = lean_ctor_get(v_v_304_, 1);
lean_inc_ref(v_msg_305_);
v___x_306_ = lean_unsigned_to_nat(0u);
v_bs_x27_307_ = lean_array_uset(v_bs_302_, v_i_301_, v___x_306_);
v___x_308_ = ((size_t)1ULL);
v___x_309_ = lean_usize_add(v_i_301_, v___x_308_);
v___x_310_ = lean_array_uset(v_bs_x27_307_, v_i_301_, v_msg_305_);
v_i_301_ = v___x_309_;
v_bs_302_ = v___x_310_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__2_spec__2_spec__3___boxed(lean_object* v_sz_312_, lean_object* v_i_313_, lean_object* v_bs_314_){
_start:
{
size_t v_sz_boxed_315_; size_t v_i_boxed_316_; lean_object* v_res_317_; 
v_sz_boxed_315_ = lean_unbox_usize(v_sz_312_);
lean_dec(v_sz_312_);
v_i_boxed_316_ = lean_unbox_usize(v_i_313_);
lean_dec(v_i_313_);
v_res_317_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__2_spec__2_spec__3(v_sz_boxed_315_, v_i_boxed_316_, v_bs_314_);
return v_res_317_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__3_spec__6(lean_object* v_msgData_318_, lean_object* v___y_319_, lean_object* v___y_320_, lean_object* v___y_321_, lean_object* v___y_322_){
_start:
{
lean_object* v___x_324_; lean_object* v_env_325_; uint8_t v___x_326_; lean_object* v_env_327_; lean_object* v___x_328_; lean_object* v_toCold_329_; lean_object* v_mctx_330_; lean_object* v_lctx_331_; lean_object* v_options_332_; lean_object* v___x_333_; lean_object* v___x_334_; uint8_t v_tag_335_; 
v___x_324_ = lean_st_ref_get(v___y_322_);
v_env_325_ = lean_ctor_get(v___x_324_, 0);
lean_inc_ref(v_env_325_);
lean_dec(v___x_324_);
v___x_326_ = 0;
v_env_327_ = l_Lean_Environment_setRecordingDeps(v_env_325_, v___x_326_);
v___x_328_ = lean_st_ref_get(v___y_320_);
v_toCold_329_ = lean_ctor_get(v___y_321_, 0);
v_mctx_330_ = lean_ctor_get(v___x_328_, 0);
lean_inc_ref(v_mctx_330_);
lean_dec(v___x_328_);
v_lctx_331_ = lean_ctor_get(v___y_319_, 2);
v_options_332_ = lean_ctor_get(v_toCold_329_, 2);
lean_inc_ref(v_options_332_);
lean_inc_ref(v_lctx_331_);
v___x_333_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_333_, 0, v_env_327_);
lean_ctor_set(v___x_333_, 1, v_mctx_330_);
lean_ctor_set(v___x_333_, 2, v_lctx_331_);
lean_ctor_set(v___x_333_, 3, v_options_332_);
v___x_334_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_334_, 0, v___x_333_);
lean_ctor_set(v___x_334_, 1, v_msgData_318_);
v_tag_335_ = 0;
struct lean_results_1 _res = {v___x_334_, v_tag_335_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__3_spec__6___boxed(lean_object* v_msgData_336_, lean_object* v___y_337_, lean_object* v___y_338_, lean_object* v___y_339_, lean_object* v___y_340_, lean_object* v___y_341_){
_start:
{
lean_object* v_res_342_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__3_spec__6(v_msgData_336_, v___y_337_, v___y_338_, v___y_339_, v___y_340_);
v_res_342_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_342_, 0, _res.v0);
}
lean_dec(v___y_340_);
lean_dec_ref(v___y_339_);
lean_dec(v___y_338_);
lean_dec_ref(v___y_337_);
return v_res_342_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__2_spec__2(lean_object* v_oldTraces_343_, lean_object* v_data_344_, lean_object* v_ref_345_, lean_object* v_msg_346_, lean_object* v___y_347_, lean_object* v___y_348_, lean_object* v___y_349_, lean_object* v___y_350_){
_start:
{
lean_object* v_toCold_352_; lean_object* v_currRecDepth_353_; lean_object* v_ref_354_; uint16_t v_optionFlags_355_; uint8_t v_suppressElabErrors_356_; uint8_t v_checkDeprecated_357_; uint8_t v_isRecordingDeps_358_; lean_object* v_ref_359_; lean_object* v___x_360_; lean_object* v___x_361_; lean_object* v_traceState_362_; lean_object* v_traces_363_; lean_object* v___x_364_; size_t v_sz_365_; size_t v___x_366_; lean_object* v___x_367_; lean_object* v_msg_368_; lean_object* v___y_369_; uint8_t v___y_370_; lean_object* v___x_371_; lean_object* v_traceState_372_; lean_object* v_env_373_; lean_object* v_nextMacroScope_374_; lean_object* v_ngen_375_; lean_object* v_auxDeclNGen_376_; lean_object* v_cache_377_; lean_object* v_recordedDeps_378_; lean_object* v_messages_379_; lean_object* v_infoState_380_; lean_object* v_snapshotTasks_381_; lean_object* v___x_383_; uint8_t v_isShared_384_; uint8_t v_isSharedCheck_402_; 
v_toCold_352_ = lean_ctor_get(v___y_349_, 0);
v_currRecDepth_353_ = lean_ctor_get(v___y_349_, 1);
v_ref_354_ = lean_ctor_get(v___y_349_, 2);
v_optionFlags_355_ = lean_ctor_get_uint16(v___y_349_, sizeof(void*)*3);
v_suppressElabErrors_356_ = lean_ctor_get_uint8(v___y_349_, sizeof(void*)*3 + 2);
v_checkDeprecated_357_ = lean_ctor_get_uint8(v___y_349_, sizeof(void*)*3 + 3);
v_isRecordingDeps_358_ = lean_ctor_get_uint8(v___y_349_, sizeof(void*)*3 + 4);
v_ref_359_ = l_Lean_replaceRef(v_ref_345_, v_ref_354_);
lean_inc(v_currRecDepth_353_);
lean_inc_ref(v_toCold_352_);
v___x_360_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_360_, 0, v_toCold_352_);
lean_ctor_set(v___x_360_, 1, v_currRecDepth_353_);
lean_ctor_set(v___x_360_, 2, v_ref_359_);
lean_ctor_set_uint16(v___x_360_, sizeof(void*)*3, v_optionFlags_355_);
lean_ctor_set_uint8(v___x_360_, sizeof(void*)*3 + 2, v_suppressElabErrors_356_);
lean_ctor_set_uint8(v___x_360_, sizeof(void*)*3 + 3, v_checkDeprecated_357_);
lean_ctor_set_uint8(v___x_360_, sizeof(void*)*3 + 4, v_isRecordingDeps_358_);
v___x_361_ = lean_st_ref_get(v___y_350_);
v_traceState_362_ = lean_ctor_get(v___x_361_, 4);
lean_inc_ref(v_traceState_362_);
lean_dec(v___x_361_);
v_traces_363_ = lean_ctor_get(v_traceState_362_, 0);
lean_inc_ref(v_traces_363_);
lean_dec_ref(v_traceState_362_);
v___x_364_ = l_Lean_PersistentArray_toArray___redArg(v_traces_363_);
lean_dec_ref(v_traces_363_);
v_sz_365_ = lean_array_size(v___x_364_);
v___x_366_ = ((size_t)0ULL);
v___x_367_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__2_spec__2_spec__3(v_sz_365_, v___x_366_, v___x_364_);
v_msg_368_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_msg_368_, 0, v_data_344_);
lean_ctor_set(v_msg_368_, 1, v_msg_346_);
lean_ctor_set(v_msg_368_, 2, v___x_367_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__3_spec__6(v_msg_368_, v___y_347_, v___y_348_, v___x_360_, v___y_350_);
v___y_369_ = _res.v0;
v___y_370_ = _res.v1;
}
lean_dec_ref_known(v___x_360_, 3);
v___x_371_ = lean_st_ref_take(v___y_350_);
v_traceState_372_ = lean_ctor_get(v___x_371_, 4);
v_env_373_ = lean_ctor_get(v___x_371_, 0);
v_nextMacroScope_374_ = lean_ctor_get(v___x_371_, 1);
v_ngen_375_ = lean_ctor_get(v___x_371_, 2);
v_auxDeclNGen_376_ = lean_ctor_get(v___x_371_, 3);
v_cache_377_ = lean_ctor_get(v___x_371_, 5);
v_recordedDeps_378_ = lean_ctor_get(v___x_371_, 6);
v_messages_379_ = lean_ctor_get(v___x_371_, 7);
v_infoState_380_ = lean_ctor_get(v___x_371_, 8);
v_snapshotTasks_381_ = lean_ctor_get(v___x_371_, 9);
v_isSharedCheck_402_ = !lean_is_exclusive(v___x_371_);
if (v_isSharedCheck_402_ == 0)
{
v___x_383_ = v___x_371_;
v_isShared_384_ = v_isSharedCheck_402_;
goto v_resetjp_382_;
}
else
{
lean_inc(v_snapshotTasks_381_);
lean_inc(v_infoState_380_);
lean_inc(v_messages_379_);
lean_inc(v_recordedDeps_378_);
lean_inc(v_cache_377_);
lean_inc(v_traceState_372_);
lean_inc(v_auxDeclNGen_376_);
lean_inc(v_ngen_375_);
lean_inc(v_nextMacroScope_374_);
lean_inc(v_env_373_);
lean_dec(v___x_371_);
v___x_383_ = lean_box(0);
v_isShared_384_ = v_isSharedCheck_402_;
goto v_resetjp_382_;
}
v_resetjp_382_:
{
uint64_t v_tid_385_; lean_object* v___x_387_; uint8_t v_isShared_388_; uint8_t v_isSharedCheck_400_; 
v_tid_385_ = lean_ctor_get_uint64(v_traceState_372_, sizeof(void*)*1);
v_isSharedCheck_400_ = !lean_is_exclusive(v_traceState_372_);
if (v_isSharedCheck_400_ == 0)
{
lean_object* v_unused_401_; 
v_unused_401_ = lean_ctor_get(v_traceState_372_, 0);
lean_dec(v_unused_401_);
v___x_387_ = v_traceState_372_;
v_isShared_388_ = v_isSharedCheck_400_;
goto v_resetjp_386_;
}
else
{
lean_dec(v_traceState_372_);
v___x_387_ = lean_box(0);
v_isShared_388_ = v_isSharedCheck_400_;
goto v_resetjp_386_;
}
v_resetjp_386_:
{
lean_object* v___x_389_; lean_object* v___x_390_; lean_object* v___x_391_; lean_object* v___x_393_; 
v___x_389_ = lean_box(0);
v___x_390_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_390_, 0, v_ref_345_);
lean_ctor_set(v___x_390_, 1, v___y_369_);
v___x_391_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_343_, v___x_390_);
if (v_isShared_388_ == 0)
{
lean_ctor_set(v___x_387_, 0, v___x_391_);
v___x_393_ = v___x_387_;
goto v_reusejp_392_;
}
else
{
lean_object* v_reuseFailAlloc_399_; 
v_reuseFailAlloc_399_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_399_, 0, v___x_391_);
lean_ctor_set_uint64(v_reuseFailAlloc_399_, sizeof(void*)*1, v_tid_385_);
v___x_393_ = v_reuseFailAlloc_399_;
goto v_reusejp_392_;
}
v_reusejp_392_:
{
lean_object* v___x_395_; 
if (v_isShared_384_ == 0)
{
lean_ctor_set(v___x_383_, 4, v___x_393_);
v___x_395_ = v___x_383_;
goto v_reusejp_394_;
}
else
{
lean_object* v_reuseFailAlloc_398_; 
v_reuseFailAlloc_398_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_398_, 0, v_env_373_);
lean_ctor_set(v_reuseFailAlloc_398_, 1, v_nextMacroScope_374_);
lean_ctor_set(v_reuseFailAlloc_398_, 2, v_ngen_375_);
lean_ctor_set(v_reuseFailAlloc_398_, 3, v_auxDeclNGen_376_);
lean_ctor_set(v_reuseFailAlloc_398_, 4, v___x_393_);
lean_ctor_set(v_reuseFailAlloc_398_, 5, v_cache_377_);
lean_ctor_set(v_reuseFailAlloc_398_, 6, v_recordedDeps_378_);
lean_ctor_set(v_reuseFailAlloc_398_, 7, v_messages_379_);
lean_ctor_set(v_reuseFailAlloc_398_, 8, v_infoState_380_);
lean_ctor_set(v_reuseFailAlloc_398_, 9, v_snapshotTasks_381_);
v___x_395_ = v_reuseFailAlloc_398_;
goto v_reusejp_394_;
}
v_reusejp_394_:
{
lean_object* v___x_396_; uint8_t v_tag_397_; 
v___x_396_ = lean_st_ref_put(v___y_350_, v___x_395_);
v_tag_397_ = 0;
struct lean_results_1 _res = {v___x_389_, v_tag_397_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__2_spec__2___boxed(lean_object* v_oldTraces_403_, lean_object* v_data_404_, lean_object* v_ref_405_, lean_object* v_msg_406_, lean_object* v___y_407_, lean_object* v___y_408_, lean_object* v___y_409_, lean_object* v___y_410_, lean_object* v___y_411_){
_start:
{
lean_object* v_res_412_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__2_spec__2(v_oldTraces_403_, v_data_404_, v_ref_405_, v_msg_406_, v___y_407_, v___y_408_, v___y_409_, v___y_410_);
v_res_412_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_412_, 0, _res.v0);
}
lean_dec(v___y_410_);
lean_dec_ref(v___y_409_);
lean_dec(v___y_408_);
lean_dec_ref(v___y_407_);
return v_res_412_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__4___closed__1(void){
_start:
{
lean_object* v___x_414_; lean_object* v___x_415_; 
v___x_414_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__4___closed__0));
v___x_415_ = l_Lean_stringToMessageData(v___x_414_);
return v___x_415_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__4(lean_object* v_cls_416_, uint8_t v_collapsed_417_, lean_object* v_tag_418_, lean_object* v_opts_419_, uint8_t v_clsEnabled_420_, lean_object* v_oldTraces_421_, lean_object* v_msg_422_, lean_object* v_resStartStop_423_, lean_object* v___y_424_, lean_object* v___y_425_, lean_object* v___y_426_, lean_object* v___y_427_){
_start:
{
lean_object* v_fst_429_; lean_object* v_snd_430_; lean_object* v___y_432_; lean_object* v___y_433_; lean_object* v_data_434_; lean_object* v_fst_439_; lean_object* v_snd_440_; lean_object* v___x_441_; uint8_t v___x_442_; lean_object* v___y_444_; lean_object* v_a_445_; uint8_t v___y_460_; double v___y_493_; 
v_fst_429_ = lean_ctor_get(v_resStartStop_423_, 0);
lean_inc(v_fst_429_);
v_snd_430_ = lean_ctor_get(v_resStartStop_423_, 1);
lean_inc(v_snd_430_);
lean_dec_ref(v_resStartStop_423_);
v_fst_439_ = lean_ctor_get(v_snd_430_, 0);
lean_inc(v_fst_439_);
v_snd_440_ = lean_ctor_get(v_snd_430_, 1);
lean_inc(v_snd_440_);
lean_dec(v_snd_430_);
v___x_441_ = l_Lean_trace_profiler;
v___x_442_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__1(v_opts_419_, v___x_441_);
if (v___x_442_ == 0)
{
v___y_460_ = v___x_442_;
goto v___jp_459_;
}
else
{
lean_object* v___x_498_; uint8_t v___x_499_; 
v___x_498_ = l_Lean_trace_profiler_useHeartbeats;
v___x_499_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__1(v_opts_419_, v___x_498_);
if (v___x_499_ == 0)
{
lean_object* v___x_500_; lean_object* v___x_501_; double v___x_502_; double v___x_503_; double v___x_504_; 
v___x_500_ = l_Lean_trace_profiler_threshold;
v___x_501_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl_spec__0(v_opts_419_, v___x_500_);
v___x_502_ = lean_float_of_nat(v___x_501_);
lean_dec(v___x_501_);
v___x_503_ = lean_float_of_bits(4652007308841189376ULL);
v___x_504_ = lean_float_div(v___x_502_, v___x_503_);
v___y_493_ = v___x_504_;
goto v___jp_492_;
}
else
{
lean_object* v___x_505_; lean_object* v___x_506_; double v___x_507_; 
v___x_505_ = l_Lean_trace_profiler_threshold;
v___x_506_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl_spec__0(v_opts_419_, v___x_505_);
v___x_507_ = lean_float_of_nat(v___x_506_);
lean_dec(v___x_506_);
v___y_493_ = v___x_507_;
goto v___jp_492_;
}
}
v___jp_431_:
{
lean_object* v___y_435_; uint8_t v___y_436_; 
lean_inc(v___y_433_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__2_spec__2(v_oldTraces_421_, v_data_434_, v___y_433_, v___y_432_, v___y_424_, v___y_425_, v___y_426_, v___y_427_);
v___y_435_ = _res.v0;
v___y_436_ = _res.v1;
}
if (v___y_436_ == 0)
{
lean_object* v___y_437_; uint8_t v___y_438_; 
lean_dec(v___y_435_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__2_spec__3___redArg(v_fst_429_);
v___y_437_ = _res.v0;
v___y_438_ = _res.v1;
}
lean_dec(v_fst_429_);
struct lean_results_1 _res = {v___y_437_, v___y_438_};
return _res;
}
else
{
lean_dec(v_fst_429_);
struct lean_results_1 _res = {v___y_435_, v___y_436_};
return _res;
}
}
v___jp_443_:
{
uint8_t v_result_446_; lean_object* v___x_447_; lean_object* v___x_448_; double v___x_449_; lean_object* v_data_450_; 
v_result_446_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__4_spec__8(v_fst_429_);
v___x_447_ = lean_box(v_result_446_);
v___x_448_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_448_, 0, v___x_447_);
v___x_449_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_418_);
lean_inc_ref(v___x_448_);
lean_inc(v_cls_416_);
v_data_450_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_450_, 0, v_cls_416_);
lean_ctor_set(v_data_450_, 1, v___x_448_);
lean_ctor_set(v_data_450_, 2, v_tag_418_);
lean_ctor_set_float(v_data_450_, sizeof(void*)*3, v___x_449_);
lean_ctor_set_float(v_data_450_, sizeof(void*)*3 + 8, v___x_449_);
lean_ctor_set_uint8(v_data_450_, sizeof(void*)*3 + 16, v_collapsed_417_);
if (v___x_442_ == 0)
{
lean_dec_ref_known(v___x_448_, 1);
lean_dec(v_snd_440_);
lean_dec(v_fst_439_);
lean_dec_ref(v_tag_418_);
lean_dec(v_cls_416_);
v___y_432_ = v_a_445_;
v___y_433_ = v___y_444_;
v_data_434_ = v_data_450_;
goto v___jp_431_;
}
else
{
lean_object* v_data_451_; double v___x_452_; double v___x_453_; 
lean_dec_ref_known(v_data_450_, 3);
v_data_451_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_451_, 0, v_cls_416_);
lean_ctor_set(v_data_451_, 1, v___x_448_);
lean_ctor_set(v_data_451_, 2, v_tag_418_);
v___x_452_ = lean_unbox_float(v_fst_439_);
lean_dec(v_fst_439_);
lean_ctor_set_float(v_data_451_, sizeof(void*)*3, v___x_452_);
v___x_453_ = lean_unbox_float(v_snd_440_);
lean_dec(v_snd_440_);
lean_ctor_set_float(v_data_451_, sizeof(void*)*3 + 8, v___x_453_);
lean_ctor_set_uint8(v_data_451_, sizeof(void*)*3 + 16, v_collapsed_417_);
v___y_432_ = v_a_445_;
v___y_433_ = v___y_444_;
v_data_434_ = v_data_451_;
goto v___jp_431_;
}
}
v___jp_454_:
{
lean_object* v_ref_455_; lean_object* v___x_456_; 
v_ref_455_ = lean_ctor_get(v___y_426_, 2);
lean_inc(v___y_427_);
lean_inc_ref(v___y_426_);
lean_inc(v___y_425_);
lean_inc_ref(v___y_424_);
lean_inc(v_fst_429_);
v___x_456_ = lean_apply_6(v_msg_422_, v_fst_429_, v___y_424_, v___y_425_, v___y_426_, v___y_427_, lean_box(0));
if (lean_ptr_tag(v___x_456_) == 0)
{
lean_object* v_a_457_; 
v_a_457_ = lean_ctor_get(v___x_456_, 0);
lean_inc(v_a_457_);
lean_dec_ref_known(v___x_456_, 1);
v___y_444_ = v_ref_455_;
v_a_445_ = v_a_457_;
goto v___jp_443_;
}
else
{
lean_object* v___x_458_; 
lean_dec_ref_known(v___x_456_, 1);
v___x_458_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__4___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__4___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__4___closed__1);
v___y_444_ = v_ref_455_;
v_a_445_ = v___x_458_;
goto v___jp_443_;
}
}
v___jp_459_:
{
if (v_clsEnabled_420_ == 0)
{
if (v___y_460_ == 0)
{
lean_object* v___x_461_; lean_object* v_traceState_462_; lean_object* v_env_463_; lean_object* v_nextMacroScope_464_; lean_object* v_ngen_465_; lean_object* v_auxDeclNGen_466_; lean_object* v_cache_467_; lean_object* v_recordedDeps_468_; lean_object* v_messages_469_; lean_object* v_infoState_470_; lean_object* v_snapshotTasks_471_; lean_object* v___x_473_; uint8_t v_isShared_474_; uint8_t v_isSharedCheck_491_; 
lean_dec(v_snd_440_);
lean_dec(v_fst_439_);
lean_dec_ref(v_msg_422_);
lean_dec_ref(v_tag_418_);
lean_dec(v_cls_416_);
v___x_461_ = lean_st_ref_take(v___y_427_);
v_traceState_462_ = lean_ctor_get(v___x_461_, 4);
v_env_463_ = lean_ctor_get(v___x_461_, 0);
v_nextMacroScope_464_ = lean_ctor_get(v___x_461_, 1);
v_ngen_465_ = lean_ctor_get(v___x_461_, 2);
v_auxDeclNGen_466_ = lean_ctor_get(v___x_461_, 3);
v_cache_467_ = lean_ctor_get(v___x_461_, 5);
v_recordedDeps_468_ = lean_ctor_get(v___x_461_, 6);
v_messages_469_ = lean_ctor_get(v___x_461_, 7);
v_infoState_470_ = lean_ctor_get(v___x_461_, 8);
v_snapshotTasks_471_ = lean_ctor_get(v___x_461_, 9);
v_isSharedCheck_491_ = !lean_is_exclusive(v___x_461_);
if (v_isSharedCheck_491_ == 0)
{
v___x_473_ = v___x_461_;
v_isShared_474_ = v_isSharedCheck_491_;
goto v_resetjp_472_;
}
else
{
lean_inc(v_snapshotTasks_471_);
lean_inc(v_infoState_470_);
lean_inc(v_messages_469_);
lean_inc(v_recordedDeps_468_);
lean_inc(v_cache_467_);
lean_inc(v_traceState_462_);
lean_inc(v_auxDeclNGen_466_);
lean_inc(v_ngen_465_);
lean_inc(v_nextMacroScope_464_);
lean_inc(v_env_463_);
lean_dec(v___x_461_);
v___x_473_ = lean_box(0);
v_isShared_474_ = v_isSharedCheck_491_;
goto v_resetjp_472_;
}
v_resetjp_472_:
{
uint64_t v_tid_475_; lean_object* v_traces_476_; lean_object* v___x_478_; uint8_t v_isShared_479_; uint8_t v_isSharedCheck_490_; 
v_tid_475_ = lean_ctor_get_uint64(v_traceState_462_, sizeof(void*)*1);
v_traces_476_ = lean_ctor_get(v_traceState_462_, 0);
v_isSharedCheck_490_ = !lean_is_exclusive(v_traceState_462_);
if (v_isSharedCheck_490_ == 0)
{
v___x_478_ = v_traceState_462_;
v_isShared_479_ = v_isSharedCheck_490_;
goto v_resetjp_477_;
}
else
{
lean_inc(v_traces_476_);
lean_dec(v_traceState_462_);
v___x_478_ = lean_box(0);
v_isShared_479_ = v_isSharedCheck_490_;
goto v_resetjp_477_;
}
v_resetjp_477_:
{
lean_object* v___x_480_; lean_object* v___x_482_; 
v___x_480_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_421_, v_traces_476_);
lean_dec_ref(v_traces_476_);
if (v_isShared_479_ == 0)
{
lean_ctor_set(v___x_478_, 0, v___x_480_);
v___x_482_ = v___x_478_;
goto v_reusejp_481_;
}
else
{
lean_object* v_reuseFailAlloc_489_; 
v_reuseFailAlloc_489_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_489_, 0, v___x_480_);
lean_ctor_set_uint64(v_reuseFailAlloc_489_, sizeof(void*)*1, v_tid_475_);
v___x_482_ = v_reuseFailAlloc_489_;
goto v_reusejp_481_;
}
v_reusejp_481_:
{
lean_object* v___x_484_; 
if (v_isShared_474_ == 0)
{
lean_ctor_set(v___x_473_, 4, v___x_482_);
v___x_484_ = v___x_473_;
goto v_reusejp_483_;
}
else
{
lean_object* v_reuseFailAlloc_488_; 
v_reuseFailAlloc_488_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_488_, 0, v_env_463_);
lean_ctor_set(v_reuseFailAlloc_488_, 1, v_nextMacroScope_464_);
lean_ctor_set(v_reuseFailAlloc_488_, 2, v_ngen_465_);
lean_ctor_set(v_reuseFailAlloc_488_, 3, v_auxDeclNGen_466_);
lean_ctor_set(v_reuseFailAlloc_488_, 4, v___x_482_);
lean_ctor_set(v_reuseFailAlloc_488_, 5, v_cache_467_);
lean_ctor_set(v_reuseFailAlloc_488_, 6, v_recordedDeps_468_);
lean_ctor_set(v_reuseFailAlloc_488_, 7, v_messages_469_);
lean_ctor_set(v_reuseFailAlloc_488_, 8, v_infoState_470_);
lean_ctor_set(v_reuseFailAlloc_488_, 9, v_snapshotTasks_471_);
v___x_484_ = v_reuseFailAlloc_488_;
goto v_reusejp_483_;
}
v_reusejp_483_:
{
lean_object* v___x_485_; lean_object* v___y_486_; uint8_t v___y_487_; 
v___x_485_ = lean_st_ref_put(v___y_427_, v___x_484_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__2_spec__3___redArg(v_fst_429_);
v___y_486_ = _res.v0;
v___y_487_ = _res.v1;
}
lean_dec(v_fst_429_);
struct lean_results_1 _res = {v___y_486_, v___y_487_};
return _res;
}
}
}
}
}
else
{
goto v___jp_454_;
}
}
else
{
goto v___jp_454_;
}
}
v___jp_492_:
{
double v___x_494_; double v___x_495_; double v___x_496_; uint8_t v___x_497_; 
v___x_494_ = lean_unbox_float(v_snd_440_);
v___x_495_ = lean_unbox_float(v_fst_439_);
v___x_496_ = lean_float_sub(v___x_494_, v___x_495_);
v___x_497_ = lean_float_decLt(v___y_493_, v___x_496_);
v___y_460_ = v___x_497_;
goto v___jp_459_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__4___boxed(lean_object* v_cls_508_, lean_object* v_collapsed_509_, lean_object* v_tag_510_, lean_object* v_opts_511_, lean_object* v_clsEnabled_512_, lean_object* v_oldTraces_513_, lean_object* v_msg_514_, lean_object* v_resStartStop_515_, lean_object* v___y_516_, lean_object* v___y_517_, lean_object* v___y_518_, lean_object* v___y_519_, lean_object* v___y_520_){
_start:
{
uint8_t v_collapsed_boxed_521_; uint8_t v_clsEnabled_boxed_522_; lean_object* v_res_523_; 
v_collapsed_boxed_521_ = lean_unbox(v_collapsed_509_);
v_clsEnabled_boxed_522_ = lean_unbox(v_clsEnabled_512_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__4(v_cls_508_, v_collapsed_boxed_521_, v_tag_510_, v_opts_511_, v_clsEnabled_boxed_522_, v_oldTraces_513_, v_msg_514_, v_resStartStop_515_, v___y_516_, v___y_517_, v___y_518_, v___y_519_);
v_res_523_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_523_, 0, _res.v0);
}
lean_dec(v___y_519_);
lean_dec_ref(v___y_518_);
lean_dec(v___y_517_);
lean_dec_ref(v___y_516_);
lean_dec_ref(v_opts_511_);
return v_res_523_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__2_spec__4(lean_object* v_e_524_){
_start:
{
if (lean_ptr_tag(v_e_524_) == 0)
{
uint8_t v___x_525_; 
v___x_525_ = 2;
return v___x_525_;
}
else
{
lean_object* v_a_526_; uint8_t v___x_527_; 
v_a_526_ = lean_ctor_get(v_e_524_, 0);
v___x_527_ = l_Lean_Expr_hasSyntheticSorry(v_a_526_);
if (v___x_527_ == 0)
{
uint8_t v___x_528_; 
v___x_528_ = 0;
return v___x_528_;
}
else
{
uint8_t v___x_529_; 
v___x_529_ = 1;
return v___x_529_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__2_spec__4___boxed(lean_object* v_e_530_){
_start:
{
uint8_t v_res_531_; lean_object* v_r_532_; 
v_res_531_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__2_spec__4(v_e_530_);
lean_dec_ref(v_e_530_);
v_r_532_ = lean_box(v_res_531_);
return v_r_532_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__2(lean_object* v_cls_533_, uint8_t v_collapsed_534_, lean_object* v_tag_535_, lean_object* v_opts_536_, uint8_t v_clsEnabled_537_, lean_object* v_oldTraces_538_, lean_object* v_msg_539_, lean_object* v_resStartStop_540_, lean_object* v___y_541_, lean_object* v___y_542_, lean_object* v___y_543_, lean_object* v___y_544_){
_start:
{
lean_object* v_fst_546_; lean_object* v_snd_547_; lean_object* v___y_549_; lean_object* v___y_550_; lean_object* v_data_551_; lean_object* v_fst_557_; lean_object* v_snd_558_; lean_object* v___x_559_; uint8_t v___x_560_; lean_object* v___y_562_; lean_object* v_a_563_; uint8_t v___y_578_; double v___y_611_; 
v_fst_546_ = lean_ctor_get(v_resStartStop_540_, 0);
lean_inc(v_fst_546_);
v_snd_547_ = lean_ctor_get(v_resStartStop_540_, 1);
lean_inc(v_snd_547_);
lean_dec_ref(v_resStartStop_540_);
v_fst_557_ = lean_ctor_get(v_snd_547_, 0);
lean_inc(v_fst_557_);
v_snd_558_ = lean_ctor_get(v_snd_547_, 1);
lean_inc(v_snd_558_);
lean_dec(v_snd_547_);
v___x_559_ = l_Lean_trace_profiler;
v___x_560_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__1(v_opts_536_, v___x_559_);
if (v___x_560_ == 0)
{
v___y_578_ = v___x_560_;
goto v___jp_577_;
}
else
{
lean_object* v___x_616_; uint8_t v___x_617_; 
v___x_616_ = l_Lean_trace_profiler_useHeartbeats;
v___x_617_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__1(v_opts_536_, v___x_616_);
if (v___x_617_ == 0)
{
lean_object* v___x_618_; lean_object* v___x_619_; double v___x_620_; double v___x_621_; double v___x_622_; 
v___x_618_ = l_Lean_trace_profiler_threshold;
v___x_619_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl_spec__0(v_opts_536_, v___x_618_);
v___x_620_ = lean_float_of_nat(v___x_619_);
lean_dec(v___x_619_);
v___x_621_ = lean_float_of_bits(4652007308841189376ULL);
v___x_622_ = lean_float_div(v___x_620_, v___x_621_);
v___y_611_ = v___x_622_;
goto v___jp_610_;
}
else
{
lean_object* v___x_623_; lean_object* v___x_624_; double v___x_625_; 
v___x_623_ = l_Lean_trace_profiler_threshold;
v___x_624_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl_spec__0(v_opts_536_, v___x_623_);
v___x_625_ = lean_float_of_nat(v___x_624_);
lean_dec(v___x_624_);
v___y_611_ = v___x_625_;
goto v___jp_610_;
}
}
v___jp_548_:
{
lean_object* v___y_552_; uint8_t v___y_553_; 
lean_inc(v___y_550_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__2_spec__2(v_oldTraces_538_, v_data_551_, v___y_550_, v___y_549_, v___y_541_, v___y_542_, v___y_543_, v___y_544_);
v___y_552_ = _res.v0;
v___y_553_ = _res.v1;
}
if (v___y_553_ == 0)
{
lean_object* v___y_554_; uint8_t v___y_555_; 
lean_dec(v___y_552_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__2_spec__3___redArg(v_fst_546_);
v___y_554_ = _res.v0;
v___y_555_ = _res.v1;
}
lean_dec(v_fst_546_);
struct lean_results_1 _res = {v___y_554_, v___y_555_};
return _res;
}
else
{
uint8_t v_tag_556_; 
lean_dec(v_fst_546_);
v_tag_556_ = 1;
struct lean_results_1 _res = {v___y_552_, v_tag_556_};
return _res;
}
}
v___jp_561_:
{
uint8_t v_result_564_; lean_object* v___x_565_; lean_object* v___x_566_; double v___x_567_; lean_object* v_data_568_; 
v_result_564_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__2_spec__4(v_fst_546_);
v___x_565_ = lean_box(v_result_564_);
v___x_566_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_566_, 0, v___x_565_);
v___x_567_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_535_);
lean_inc_ref(v___x_566_);
lean_inc(v_cls_533_);
v_data_568_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_568_, 0, v_cls_533_);
lean_ctor_set(v_data_568_, 1, v___x_566_);
lean_ctor_set(v_data_568_, 2, v_tag_535_);
lean_ctor_set_float(v_data_568_, sizeof(void*)*3, v___x_567_);
lean_ctor_set_float(v_data_568_, sizeof(void*)*3 + 8, v___x_567_);
lean_ctor_set_uint8(v_data_568_, sizeof(void*)*3 + 16, v_collapsed_534_);
if (v___x_560_ == 0)
{
lean_dec_ref_known(v___x_566_, 1);
lean_dec(v_snd_558_);
lean_dec(v_fst_557_);
lean_dec_ref(v_tag_535_);
lean_dec(v_cls_533_);
v___y_549_ = v_a_563_;
v___y_550_ = v___y_562_;
v_data_551_ = v_data_568_;
goto v___jp_548_;
}
else
{
lean_object* v_data_569_; double v___x_570_; double v___x_571_; 
lean_dec_ref_known(v_data_568_, 3);
v_data_569_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_569_, 0, v_cls_533_);
lean_ctor_set(v_data_569_, 1, v___x_566_);
lean_ctor_set(v_data_569_, 2, v_tag_535_);
v___x_570_ = lean_unbox_float(v_fst_557_);
lean_dec(v_fst_557_);
lean_ctor_set_float(v_data_569_, sizeof(void*)*3, v___x_570_);
v___x_571_ = lean_unbox_float(v_snd_558_);
lean_dec(v_snd_558_);
lean_ctor_set_float(v_data_569_, sizeof(void*)*3 + 8, v___x_571_);
lean_ctor_set_uint8(v_data_569_, sizeof(void*)*3 + 16, v_collapsed_534_);
v___y_549_ = v_a_563_;
v___y_550_ = v___y_562_;
v_data_551_ = v_data_569_;
goto v___jp_548_;
}
}
v___jp_572_:
{
lean_object* v_ref_573_; lean_object* v___x_574_; 
v_ref_573_ = lean_ctor_get(v___y_543_, 2);
lean_inc(v___y_544_);
lean_inc_ref(v___y_543_);
lean_inc(v___y_542_);
lean_inc_ref(v___y_541_);
lean_inc(v_fst_546_);
v___x_574_ = lean_apply_6(v_msg_539_, v_fst_546_, v___y_541_, v___y_542_, v___y_543_, v___y_544_, lean_box(0));
if (lean_ptr_tag(v___x_574_) == 0)
{
lean_object* v_a_575_; 
v_a_575_ = lean_ctor_get(v___x_574_, 0);
lean_inc(v_a_575_);
lean_dec_ref_known(v___x_574_, 1);
v___y_562_ = v_ref_573_;
v_a_563_ = v_a_575_;
goto v___jp_561_;
}
else
{
lean_object* v___x_576_; 
lean_dec_ref_known(v___x_574_, 1);
v___x_576_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__4___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__4___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__4___closed__1);
v___y_562_ = v_ref_573_;
v_a_563_ = v___x_576_;
goto v___jp_561_;
}
}
v___jp_577_:
{
if (v_clsEnabled_537_ == 0)
{
if (v___y_578_ == 0)
{
lean_object* v___x_579_; lean_object* v_traceState_580_; lean_object* v_env_581_; lean_object* v_nextMacroScope_582_; lean_object* v_ngen_583_; lean_object* v_auxDeclNGen_584_; lean_object* v_cache_585_; lean_object* v_recordedDeps_586_; lean_object* v_messages_587_; lean_object* v_infoState_588_; lean_object* v_snapshotTasks_589_; lean_object* v___x_591_; uint8_t v_isShared_592_; uint8_t v_isSharedCheck_609_; 
lean_dec(v_snd_558_);
lean_dec(v_fst_557_);
lean_dec_ref(v_msg_539_);
lean_dec_ref(v_tag_535_);
lean_dec(v_cls_533_);
v___x_579_ = lean_st_ref_take(v___y_544_);
v_traceState_580_ = lean_ctor_get(v___x_579_, 4);
v_env_581_ = lean_ctor_get(v___x_579_, 0);
v_nextMacroScope_582_ = lean_ctor_get(v___x_579_, 1);
v_ngen_583_ = lean_ctor_get(v___x_579_, 2);
v_auxDeclNGen_584_ = lean_ctor_get(v___x_579_, 3);
v_cache_585_ = lean_ctor_get(v___x_579_, 5);
v_recordedDeps_586_ = lean_ctor_get(v___x_579_, 6);
v_messages_587_ = lean_ctor_get(v___x_579_, 7);
v_infoState_588_ = lean_ctor_get(v___x_579_, 8);
v_snapshotTasks_589_ = lean_ctor_get(v___x_579_, 9);
v_isSharedCheck_609_ = !lean_is_exclusive(v___x_579_);
if (v_isSharedCheck_609_ == 0)
{
v___x_591_ = v___x_579_;
v_isShared_592_ = v_isSharedCheck_609_;
goto v_resetjp_590_;
}
else
{
lean_inc(v_snapshotTasks_589_);
lean_inc(v_infoState_588_);
lean_inc(v_messages_587_);
lean_inc(v_recordedDeps_586_);
lean_inc(v_cache_585_);
lean_inc(v_traceState_580_);
lean_inc(v_auxDeclNGen_584_);
lean_inc(v_ngen_583_);
lean_inc(v_nextMacroScope_582_);
lean_inc(v_env_581_);
lean_dec(v___x_579_);
v___x_591_ = lean_box(0);
v_isShared_592_ = v_isSharedCheck_609_;
goto v_resetjp_590_;
}
v_resetjp_590_:
{
uint64_t v_tid_593_; lean_object* v_traces_594_; lean_object* v___x_596_; uint8_t v_isShared_597_; uint8_t v_isSharedCheck_608_; 
v_tid_593_ = lean_ctor_get_uint64(v_traceState_580_, sizeof(void*)*1);
v_traces_594_ = lean_ctor_get(v_traceState_580_, 0);
v_isSharedCheck_608_ = !lean_is_exclusive(v_traceState_580_);
if (v_isSharedCheck_608_ == 0)
{
v___x_596_ = v_traceState_580_;
v_isShared_597_ = v_isSharedCheck_608_;
goto v_resetjp_595_;
}
else
{
lean_inc(v_traces_594_);
lean_dec(v_traceState_580_);
v___x_596_ = lean_box(0);
v_isShared_597_ = v_isSharedCheck_608_;
goto v_resetjp_595_;
}
v_resetjp_595_:
{
lean_object* v___x_598_; lean_object* v___x_600_; 
v___x_598_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_538_, v_traces_594_);
lean_dec_ref(v_traces_594_);
if (v_isShared_597_ == 0)
{
lean_ctor_set(v___x_596_, 0, v___x_598_);
v___x_600_ = v___x_596_;
goto v_reusejp_599_;
}
else
{
lean_object* v_reuseFailAlloc_607_; 
v_reuseFailAlloc_607_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_607_, 0, v___x_598_);
lean_ctor_set_uint64(v_reuseFailAlloc_607_, sizeof(void*)*1, v_tid_593_);
v___x_600_ = v_reuseFailAlloc_607_;
goto v_reusejp_599_;
}
v_reusejp_599_:
{
lean_object* v___x_602_; 
if (v_isShared_592_ == 0)
{
lean_ctor_set(v___x_591_, 4, v___x_600_);
v___x_602_ = v___x_591_;
goto v_reusejp_601_;
}
else
{
lean_object* v_reuseFailAlloc_606_; 
v_reuseFailAlloc_606_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_606_, 0, v_env_581_);
lean_ctor_set(v_reuseFailAlloc_606_, 1, v_nextMacroScope_582_);
lean_ctor_set(v_reuseFailAlloc_606_, 2, v_ngen_583_);
lean_ctor_set(v_reuseFailAlloc_606_, 3, v_auxDeclNGen_584_);
lean_ctor_set(v_reuseFailAlloc_606_, 4, v___x_600_);
lean_ctor_set(v_reuseFailAlloc_606_, 5, v_cache_585_);
lean_ctor_set(v_reuseFailAlloc_606_, 6, v_recordedDeps_586_);
lean_ctor_set(v_reuseFailAlloc_606_, 7, v_messages_587_);
lean_ctor_set(v_reuseFailAlloc_606_, 8, v_infoState_588_);
lean_ctor_set(v_reuseFailAlloc_606_, 9, v_snapshotTasks_589_);
v___x_602_ = v_reuseFailAlloc_606_;
goto v_reusejp_601_;
}
v_reusejp_601_:
{
lean_object* v___x_603_; lean_object* v___y_604_; uint8_t v___y_605_; 
v___x_603_ = lean_st_ref_put(v___y_544_, v___x_602_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__2_spec__3___redArg(v_fst_546_);
v___y_604_ = _res.v0;
v___y_605_ = _res.v1;
}
lean_dec(v_fst_546_);
struct lean_results_1 _res = {v___y_604_, v___y_605_};
return _res;
}
}
}
}
}
else
{
goto v___jp_572_;
}
}
else
{
goto v___jp_572_;
}
}
v___jp_610_:
{
double v___x_612_; double v___x_613_; double v___x_614_; uint8_t v___x_615_; 
v___x_612_ = lean_unbox_float(v_snd_558_);
v___x_613_ = lean_unbox_float(v_fst_557_);
v___x_614_ = lean_float_sub(v___x_612_, v___x_613_);
v___x_615_ = lean_float_decLt(v___y_611_, v___x_614_);
v___y_578_ = v___x_615_;
goto v___jp_577_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__2___boxed(lean_object* v_cls_626_, lean_object* v_collapsed_627_, lean_object* v_tag_628_, lean_object* v_opts_629_, lean_object* v_clsEnabled_630_, lean_object* v_oldTraces_631_, lean_object* v_msg_632_, lean_object* v_resStartStop_633_, lean_object* v___y_634_, lean_object* v___y_635_, lean_object* v___y_636_, lean_object* v___y_637_, lean_object* v___y_638_){
_start:
{
uint8_t v_collapsed_boxed_639_; uint8_t v_clsEnabled_boxed_640_; lean_object* v_res_641_; 
v_collapsed_boxed_639_ = lean_unbox(v_collapsed_627_);
v_clsEnabled_boxed_640_ = lean_unbox(v_clsEnabled_630_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__2(v_cls_626_, v_collapsed_boxed_639_, v_tag_628_, v_opts_629_, v_clsEnabled_boxed_640_, v_oldTraces_631_, v_msg_632_, v_resStartStop_633_, v___y_634_, v___y_635_, v___y_636_, v___y_637_);
v_res_641_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_641_, 0, _res.v0);
}
lean_dec(v___y_637_);
lean_dec_ref(v___y_636_);
lean_dec(v___y_635_);
lean_dec_ref(v___y_634_);
lean_dec_ref(v_opts_629_);
return v_res_641_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__3___redArg(lean_object* v_msg_642_, lean_object* v___y_643_, lean_object* v___y_644_, lean_object* v___y_645_, lean_object* v___y_646_){
_start:
{
lean_object* v_ref_648_; lean_object* v___y_649_; uint8_t v___y_650_; lean_object* v___x_651_; uint8_t v_tag_652_; 
v_ref_648_ = lean_ctor_get(v___y_645_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__3_spec__6(v_msg_642_, v___y_643_, v___y_644_, v___y_645_, v___y_646_);
v___y_649_ = _res.v0;
v___y_650_ = _res.v1;
}
lean_inc(v_ref_648_);
v___x_651_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_651_, 0, v_ref_648_);
lean_ctor_set(v___x_651_, 1, v___y_649_);
v_tag_652_ = 1;
struct lean_results_1 _res = {v___x_651_, v_tag_652_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__3___redArg___boxed(lean_object* v_msg_653_, lean_object* v___y_654_, lean_object* v___y_655_, lean_object* v___y_656_, lean_object* v___y_657_, lean_object* v___y_658_){
_start:
{
lean_object* v_res_659_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__3___redArg(v_msg_653_, v___y_654_, v___y_655_, v___y_656_, v___y_657_);
v_res_659_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_659_, 0, _res.v0);
}
lean_dec(v___y_657_);
lean_dec_ref(v___y_656_);
lean_dec(v___y_655_);
lean_dec_ref(v___y_654_);
return v_res_659_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__10(void){
_start:
{
lean_object* v___x_677_; lean_object* v___x_678_; lean_object* v___x_679_; 
v___x_677_ = lean_box(0);
v___x_678_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__9));
v___x_679_ = l_Lean_mkConst(v___x_678_, v___x_677_);
return v___x_679_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__16(void){
_start:
{
lean_object* v___x_686_; lean_object* v___x_687_; 
v___x_686_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__15));
v___x_687_ = l_Lean_stringToMessageData(v___x_686_);
return v___x_687_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__20(void){
_start:
{
lean_object* v___x_696_; lean_object* v___x_697_; lean_object* v___x_698_; 
v___x_696_ = lean_box(0);
v___x_697_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__19));
v___x_698_ = l_Lean_mkConst(v___x_697_, v___x_696_);
return v___x_698_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__22(void){
_start:
{
lean_object* v___x_705_; lean_object* v___x_706_; lean_object* v___x_707_; 
v___x_705_ = lean_box(0);
v___x_706_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__21));
v___x_707_ = l_Lean_mkConst(v___x_706_, v___x_705_);
return v___x_707_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__23(void){
_start:
{
lean_object* v___x_708_; lean_object* v___x_709_; lean_object* v___x_710_; 
v___x_708_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__3));
v___x_709_ = ((lean_object*)(l_Lean_Options_set___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl_spec__1___closed__1));
v___x_710_ = l_Lean_Name_append(v___x_709_, v___x_708_);
return v___x_710_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__26(void){
_start:
{
lean_object* v___x_714_; lean_object* v___x_715_; lean_object* v___x_716_; 
v___x_714_ = lean_box(0);
v___x_715_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__25));
v___x_716_ = l_Lean_mkConst(v___x_715_, v___x_714_);
return v___x_716_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof(lean_object* v_cert_718_, lean_object* v_ctx_719_, lean_object* v_reflectionResult_720_, lean_object* v_a_721_, lean_object* v_a_722_, lean_object* v_a_723_, lean_object* v_a_724_){
_start:
{
lean_object* v_satExpr_726_; lean_object* v___x_728_; uint8_t v_isShared_729_; uint8_t v_isSharedCheck_1015_; 
v_satExpr_726_ = lean_ctor_get(v_reflectionResult_720_, 0);
v_isSharedCheck_1015_ = !lean_is_exclusive(v_reflectionResult_720_);
if (v_isSharedCheck_1015_ == 0)
{
lean_object* v_unused_1016_; 
v_unused_1016_ = lean_ctor_get(v_reflectionResult_720_, 1);
lean_dec(v_unused_1016_);
v___x_728_ = v_reflectionResult_720_;
v_isShared_729_ = v_isSharedCheck_1015_;
goto v_resetjp_727_;
}
else
{
lean_inc(v_satExpr_726_);
lean_dec(v_reflectionResult_720_);
v___x_728_ = lean_box(0);
v_isShared_729_ = v_isSharedCheck_1015_;
goto v_resetjp_727_;
}
v_resetjp_727_:
{
lean_object* v_toCold_730_; lean_object* v_options_731_; lean_object* v_exprDef_732_; lean_object* v_certDef_733_; lean_object* v_expr_734_; lean_object* v_ref_735_; lean_object* v_inheritedTraceOptions_736_; uint8_t v_hasTrace_737_; lean_object* v___x_738_; lean_object* v___x_739_; lean_object* v___f_740_; lean_object* v___f_741_; lean_object* v___x_742_; lean_object* v___x_743_; lean_object* v___x_744_; lean_object* v___x_745_; uint8_t v___x_746_; lean_object* v___x_747_; uint8_t v___y_749_; lean_object* v___y_750_; lean_object* v___y_751_; lean_object* v___y_752_; lean_object* v_a_753_; uint8_t v___y_769_; lean_object* v___y_770_; lean_object* v___y_771_; lean_object* v___y_772_; lean_object* v_a_773_; uint8_t v___y_776_; lean_object* v___y_777_; lean_object* v___y_778_; lean_object* v___y_779_; lean_object* v_a_780_; uint8_t v___y_783_; lean_object* v___y_784_; lean_object* v___y_785_; lean_object* v___y_786_; lean_object* v_a_787_; uint8_t v___y_798_; lean_object* v___y_799_; lean_object* v___y_800_; lean_object* v___y_801_; lean_object* v_a_802_; uint8_t v___y_805_; lean_object* v___y_806_; lean_object* v___y_807_; lean_object* v___y_808_; lean_object* v_a_809_; lean_object* v___y_812_; uint8_t v___y_813_; lean_object* v___y_814_; lean_object* v___y_815_; lean_object* v___y_816_; lean_object* v___y_817_; lean_object* v___y_818_; lean_object* v___y_855_; lean_object* v___y_905_; lean_object* v___y_906_; lean_object* v___y_907_; uint8_t v___y_908_; lean_object* v_a_909_; lean_object* v___y_922_; lean_object* v___y_923_; lean_object* v___y_924_; uint8_t v___y_925_; lean_object* v_a_926_; lean_object* v___y_936_; lean_object* v___y_937_; lean_object* v___y_938_; uint8_t v___y_939_; lean_object* v___y_955_; 
v_toCold_730_ = lean_ctor_get(v_a_723_, 0);
v_options_731_ = lean_ctor_get(v_toCold_730_, 2);
v_exprDef_732_ = lean_ctor_get(v_ctx_719_, 0);
lean_inc(v_exprDef_732_);
v_certDef_733_ = lean_ctor_get(v_ctx_719_, 1);
lean_inc(v_certDef_733_);
lean_dec_ref(v_ctx_719_);
v_expr_734_ = lean_ctor_get(v_satExpr_726_, 2);
lean_inc_ref(v_expr_734_);
lean_dec_ref(v_satExpr_726_);
v_ref_735_ = lean_ctor_get(v_a_723_, 2);
v_inheritedTraceOptions_736_ = lean_ctor_get(v_toCold_730_, 11);
v_hasTrace_737_ = lean_ctor_get_uint8(v_options_731_, sizeof(void*)*1);
v___x_738_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__1));
v___x_739_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__3));
v___f_740_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__4));
v___f_741_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__5));
v___x_742_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__6));
v___x_743_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__7));
v___x_744_ = lean_box(0);
v___x_745_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__10, &l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__10_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__10);
v___x_746_ = 1;
v___x_747_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__11));
if (v_hasTrace_737_ == 0)
{
lean_object* v___x_966_; 
lean_inc(v_exprDef_732_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl(v_exprDef_732_, v_expr_734_, v___x_745_, v_a_723_, v_a_724_);
v___x_966_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_966_, 0, _res.v0);
}
v___y_955_ = v___x_966_;
goto v___jp_954_;
}
else
{
lean_object* v___f_967_; lean_object* v___x_968_; uint8_t v___x_969_; lean_object* v___y_971_; lean_object* v___y_972_; lean_object* v_a_973_; lean_object* v___y_986_; lean_object* v___y_987_; lean_object* v_a_988_; 
v___f_967_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__27));
v___x_968_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__23, &l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__23_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__23);
v___x_969_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_736_, v_options_731_, v___x_968_);
if (v___x_969_ == 0)
{
lean_object* v___x_1012_; uint8_t v___x_1013_; 
v___x_1012_ = l_Lean_trace_profiler;
v___x_1013_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__1(v_options_731_, v___x_1012_);
if (v___x_1013_ == 0)
{
lean_object* v___x_1014_; 
lean_inc(v_exprDef_732_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl(v_exprDef_732_, v_expr_734_, v___x_745_, v_a_723_, v_a_724_);
v___x_1014_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1014_, 0, _res.v0);
}
v___y_955_ = v___x_1014_;
goto v___jp_954_;
}
else
{
goto v___jp_997_;
}
}
else
{
goto v___jp_997_;
}
v___jp_970_:
{
lean_object* v___x_974_; double v___x_975_; double v___x_976_; double v___x_977_; double v___x_978_; double v___x_979_; lean_object* v___x_980_; lean_object* v___x_981_; lean_object* v___x_982_; lean_object* v___x_983_; lean_object* v___x_984_; 
v___x_974_ = lean_io_mono_nanos_now();
v___x_975_ = lean_float_of_nat(v___y_972_);
lean_dec(v___y_972_);
v___x_976_ = lean_float_of_bits(4741671816366391296ULL);
v___x_977_ = lean_float_div(v___x_975_, v___x_976_);
v___x_978_ = lean_float_of_nat(v___x_974_);
lean_dec(v___x_974_);
v___x_979_ = lean_float_div(v___x_978_, v___x_976_);
v___x_980_ = lean_box_float(v___x_977_);
v___x_981_ = lean_box_float(v___x_979_);
v___x_982_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_982_, 0, v___x_980_);
lean_ctor_set(v___x_982_, 1, v___x_981_);
v___x_983_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_983_, 0, v_a_973_);
lean_ctor_set(v___x_983_, 1, v___x_982_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__4(v___x_739_, v___x_746_, v___x_747_, v_options_731_, v___x_969_, v___y_971_, v___f_967_, v___x_983_, v_a_721_, v_a_722_, v_a_723_, v_a_724_);
v___x_984_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_984_, 0, _res.v0);
}
v___y_955_ = v___x_984_;
goto v___jp_954_;
}
v___jp_985_:
{
lean_object* v___x_989_; double v___x_990_; double v___x_991_; lean_object* v___x_992_; lean_object* v___x_993_; lean_object* v___x_994_; lean_object* v___x_995_; lean_object* v___x_996_; 
v___x_989_ = lean_io_get_num_heartbeats();
v___x_990_ = lean_float_of_nat(v___y_986_);
lean_dec(v___y_986_);
v___x_991_ = lean_float_of_nat(v___x_989_);
lean_dec(v___x_989_);
v___x_992_ = lean_box_float(v___x_990_);
v___x_993_ = lean_box_float(v___x_991_);
v___x_994_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_994_, 0, v___x_992_);
lean_ctor_set(v___x_994_, 1, v___x_993_);
v___x_995_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_995_, 0, v_a_988_);
lean_ctor_set(v___x_995_, 1, v___x_994_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__4(v___x_739_, v___x_746_, v___x_747_, v_options_731_, v___x_969_, v___y_987_, v___f_967_, v___x_995_, v_a_721_, v_a_722_, v_a_723_, v_a_724_);
v___x_996_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_996_, 0, _res.v0);
}
v___y_955_ = v___x_996_;
goto v___jp_954_;
}
v___jp_997_:
{
lean_object* v___y_998_; uint8_t v___y_999_; lean_object* v___x_1000_; uint8_t v___x_1001_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__0___redArg(v_a_724_);
v___y_998_ = _res.v0;
v___y_999_ = _res.v1;
}
v___x_1000_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1001_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__1(v_options_731_, v___x_1000_);
if (v___x_1001_ == 0)
{
lean_object* v___x_1002_; lean_object* v___y_1003_; uint8_t v___y_1004_; 
v___x_1002_ = lean_io_mono_nanos_now();
lean_inc(v_exprDef_732_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl(v_exprDef_732_, v_expr_734_, v___x_745_, v_a_723_, v_a_724_);
v___y_1003_ = _res.v0;
v___y_1004_ = _res.v1;
}
if (v___y_1004_ == 0)
{
lean_object* v___x_1005_; 
v___x_1005_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1005_, 0, v___y_1003_);
v___y_971_ = v___y_998_;
v___y_972_ = v___x_1002_;
v_a_973_ = v___x_1005_;
goto v___jp_970_;
}
else
{
lean_object* v___x_1006_; 
v___x_1006_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1006_, 0, v___y_1003_);
v___y_971_ = v___y_998_;
v___y_972_ = v___x_1002_;
v_a_973_ = v___x_1006_;
goto v___jp_970_;
}
}
else
{
lean_object* v___x_1007_; lean_object* v___y_1008_; uint8_t v___y_1009_; 
v___x_1007_ = lean_io_get_num_heartbeats();
lean_inc(v_exprDef_732_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl(v_exprDef_732_, v_expr_734_, v___x_745_, v_a_723_, v_a_724_);
v___y_1008_ = _res.v0;
v___y_1009_ = _res.v1;
}
if (v___y_1009_ == 0)
{
lean_object* v___x_1010_; 
v___x_1010_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1010_, 0, v___y_1008_);
v___y_986_ = v___x_1007_;
v___y_987_ = v___y_998_;
v_a_988_ = v___x_1010_;
goto v___jp_985_;
}
else
{
lean_object* v___x_1011_; 
v___x_1011_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1011_, 0, v___y_1008_);
v___y_986_ = v___x_1007_;
v___y_987_ = v___y_998_;
v_a_988_ = v___x_1011_;
goto v___jp_985_;
}
}
}
}
v___jp_748_:
{
lean_object* v___x_754_; double v___x_755_; double v___x_756_; double v___x_757_; double v___x_758_; double v___x_759_; lean_object* v___x_760_; lean_object* v___x_761_; lean_object* v___x_763_; 
v___x_754_ = lean_io_mono_nanos_now();
v___x_755_ = lean_float_of_nat(v___y_752_);
lean_dec(v___y_752_);
v___x_756_ = lean_float_of_bits(4741671816366391296ULL);
v___x_757_ = lean_float_div(v___x_755_, v___x_756_);
v___x_758_ = lean_float_of_nat(v___x_754_);
lean_dec(v___x_754_);
v___x_759_ = lean_float_div(v___x_758_, v___x_756_);
v___x_760_ = lean_box_float(v___x_757_);
v___x_761_ = lean_box_float(v___x_759_);
if (v_isShared_729_ == 0)
{
lean_ctor_set(v___x_728_, 1, v___x_761_);
lean_ctor_set(v___x_728_, 0, v___x_760_);
v___x_763_ = v___x_728_;
goto v_reusejp_762_;
}
else
{
lean_object* v_reuseFailAlloc_767_; 
v_reuseFailAlloc_767_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_767_, 0, v___x_760_);
lean_ctor_set(v_reuseFailAlloc_767_, 1, v___x_761_);
v___x_763_ = v_reuseFailAlloc_767_;
goto v_reusejp_762_;
}
v_reusejp_762_:
{
lean_object* v___x_764_; 
v___x_764_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_764_, 0, v_a_753_);
lean_ctor_set(v___x_764_, 1, v___x_763_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__2(v___x_739_, v___x_746_, v___x_747_, v___y_751_, v___y_749_, v___y_750_, v___f_741_, v___x_764_, v_a_721_, v_a_722_, v_a_723_, v_a_724_);
}
}
v___jp_768_:
{
lean_object* v___x_774_; 
v___x_774_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_774_, 0, v_a_773_);
v___y_749_ = v___y_769_;
v___y_750_ = v___y_771_;
v___y_751_ = v___y_770_;
v___y_752_ = v___y_772_;
v_a_753_ = v___x_774_;
goto v___jp_748_;
}
v___jp_775_:
{
lean_object* v___x_781_; 
v___x_781_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_781_, 0, v_a_780_);
v___y_749_ = v___y_776_;
v___y_750_ = v___y_778_;
v___y_751_ = v___y_777_;
v___y_752_ = v___y_779_;
v_a_753_ = v___x_781_;
goto v___jp_748_;
}
v___jp_782_:
{
lean_object* v___x_788_; double v___x_789_; double v___x_790_; lean_object* v___x_791_; lean_object* v___x_792_; lean_object* v___x_793_; lean_object* v___x_794_; 
v___x_788_ = lean_io_get_num_heartbeats();
v___x_789_ = lean_float_of_nat(v___y_784_);
lean_dec(v___y_784_);
v___x_790_ = lean_float_of_nat(v___x_788_);
lean_dec(v___x_788_);
v___x_791_ = lean_box_float(v___x_789_);
v___x_792_ = lean_box_float(v___x_790_);
v___x_793_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_793_, 0, v___x_791_);
lean_ctor_set(v___x_793_, 1, v___x_792_);
v___x_794_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_794_, 0, v_a_787_);
lean_ctor_set(v___x_794_, 1, v___x_793_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__2(v___x_739_, v___x_746_, v___x_747_, v___y_786_, v___y_783_, v___y_785_, v___f_741_, v___x_794_, v_a_721_, v_a_722_, v_a_723_, v_a_724_);
}
v___jp_797_:
{
lean_object* v___x_803_; 
v___x_803_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_803_, 0, v_a_802_);
v___y_783_ = v___y_798_;
v___y_784_ = v___y_799_;
v___y_785_ = v___y_801_;
v___y_786_ = v___y_800_;
v_a_787_ = v___x_803_;
goto v___jp_782_;
}
v___jp_804_:
{
lean_object* v___x_810_; 
v___x_810_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_810_, 0, v_a_809_);
v___y_783_ = v___y_805_;
v___y_784_ = v___y_806_;
v___y_785_ = v___y_808_;
v___y_786_ = v___y_807_;
v_a_787_ = v___x_810_;
goto v___jp_782_;
}
v___jp_811_:
{
lean_object* v___y_819_; uint8_t v___y_820_; lean_object* v___x_821_; uint8_t v___x_822_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__0___redArg(v_a_724_);
v___y_819_ = _res.v0;
v___y_820_ = _res.v1;
}
v___x_821_ = l_Lean_trace_profiler_useHeartbeats;
v___x_822_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__1(v___y_817_, v___x_821_);
if (v___x_822_ == 0)
{
lean_object* v___x_823_; lean_object* v___x_824_; lean_object* v___x_825_; lean_object* v___y_826_; uint8_t v___y_827_; 
v___x_823_ = lean_io_mono_nanos_now();
v___x_824_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__13));
lean_inc(v___y_812_);
v___x_825_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_825_, 0, v___y_812_);
lean_inc_ref(v___y_816_);
{
struct lean_results_1 _res = l_Lean_Meta_nativeEqTrue(v___x_824_, v___y_816_, v___x_825_, v___x_822_, v_a_721_, v_a_722_, v_a_723_, v_a_724_);
v___y_826_ = _res.v0;
v___y_827_ = _res.v1;
}
if (v___y_827_ == 0)
{
if (!lean_is_scalar(v___y_826_))
{
lean_object* v_prf_828_; lean_object* v___x_829_; lean_object* v___x_830_; lean_object* v___x_831_; lean_object* v___x_832_; 
lean_dec_ref(v___y_816_);
v_prf_828_ = lean_ctor_get(v___y_826_, 0);
lean_inc_ref(v_prf_828_);
lean_dec_ref_known(v___y_826_, 1);
v___x_829_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__14));
lean_inc_ref(v___y_815_);
v___x_830_ = l_Lean_Name_mkStr5(v___x_742_, v___x_738_, v___x_743_, v___y_815_, v___x_829_);
v___x_831_ = l_Lean_mkConst(v___x_830_, v___x_744_);
v___x_832_ = l_Lean_mkApp3(v___x_831_, v___y_814_, v___y_818_, v_prf_828_);
v___y_776_ = v___y_813_;
v___y_777_ = v___y_817_;
v___y_778_ = v___y_819_;
v___y_779_ = v___x_823_;
v_a_780_ = v___x_832_;
goto v___jp_775_;
}
else
{
lean_object* v___x_833_; lean_object* v___x_834_; lean_object* v___x_835_; lean_object* v___y_836_; uint8_t v___y_837_; 
lean_dec_ref(v___y_818_);
lean_dec_ref(v___y_814_);
v___x_833_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__16, &l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__16_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__16);
v___x_834_ = l_Lean_indentExpr(v___y_816_);
v___x_835_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_835_, 0, v___x_833_);
lean_ctor_set(v___x_835_, 1, v___x_834_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__3___redArg(v___x_835_, v_a_721_, v_a_722_, v_a_723_, v_a_724_);
v___y_836_ = _res.v0;
v___y_837_ = _res.v1;
}
v___y_769_ = v___y_813_;
v___y_770_ = v___y_817_;
v___y_771_ = v___y_819_;
v___y_772_ = v___x_823_;
v_a_773_ = v___y_836_;
goto v___jp_768_;
}
}
else
{
lean_dec_ref(v___y_818_);
lean_dec_ref(v___y_816_);
lean_dec_ref(v___y_814_);
v___y_769_ = v___y_813_;
v___y_770_ = v___y_817_;
v___y_771_ = v___y_819_;
v___y_772_ = v___x_823_;
v_a_773_ = v___y_826_;
goto v___jp_768_;
}
}
else
{
lean_object* v___x_838_; lean_object* v___x_839_; lean_object* v___x_840_; uint8_t v___x_841_; lean_object* v___y_842_; uint8_t v___y_843_; 
lean_del_object(v___x_728_);
v___x_838_ = lean_io_get_num_heartbeats();
v___x_839_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__13));
lean_inc(v___y_812_);
v___x_840_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_840_, 0, v___y_812_);
v___x_841_ = 0;
lean_inc_ref(v___y_816_);
{
struct lean_results_1 _res = l_Lean_Meta_nativeEqTrue(v___x_839_, v___y_816_, v___x_840_, v___x_841_, v_a_721_, v_a_722_, v_a_723_, v_a_724_);
v___y_842_ = _res.v0;
v___y_843_ = _res.v1;
}
if (v___y_843_ == 0)
{
if (!lean_is_scalar(v___y_842_))
{
lean_object* v_prf_844_; lean_object* v___x_845_; lean_object* v___x_846_; lean_object* v___x_847_; lean_object* v___x_848_; 
lean_dec_ref(v___y_816_);
v_prf_844_ = lean_ctor_get(v___y_842_, 0);
lean_inc_ref(v_prf_844_);
lean_dec_ref_known(v___y_842_, 1);
v___x_845_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__14));
lean_inc_ref(v___y_815_);
v___x_846_ = l_Lean_Name_mkStr5(v___x_742_, v___x_738_, v___x_743_, v___y_815_, v___x_845_);
v___x_847_ = l_Lean_mkConst(v___x_846_, v___x_744_);
v___x_848_ = l_Lean_mkApp3(v___x_847_, v___y_814_, v___y_818_, v_prf_844_);
v___y_805_ = v___y_813_;
v___y_806_ = v___x_838_;
v___y_807_ = v___y_817_;
v___y_808_ = v___y_819_;
v_a_809_ = v___x_848_;
goto v___jp_804_;
}
else
{
lean_object* v___x_849_; lean_object* v___x_850_; lean_object* v___x_851_; lean_object* v___y_852_; uint8_t v___y_853_; 
lean_dec_ref(v___y_818_);
lean_dec_ref(v___y_814_);
v___x_849_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__16, &l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__16_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__16);
v___x_850_ = l_Lean_indentExpr(v___y_816_);
v___x_851_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_851_, 0, v___x_849_);
lean_ctor_set(v___x_851_, 1, v___x_850_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__3___redArg(v___x_851_, v_a_721_, v_a_722_, v_a_723_, v_a_724_);
v___y_852_ = _res.v0;
v___y_853_ = _res.v1;
}
v___y_798_ = v___y_813_;
v___y_799_ = v___x_838_;
v___y_800_ = v___y_817_;
v___y_801_ = v___y_819_;
v_a_802_ = v___y_852_;
goto v___jp_797_;
}
}
else
{
lean_dec_ref(v___y_818_);
lean_dec_ref(v___y_816_);
lean_dec_ref(v___y_814_);
v___y_798_ = v___y_813_;
v___y_799_ = v___x_838_;
v___y_800_ = v___y_817_;
v___y_801_ = v___y_819_;
v_a_802_ = v___y_842_;
goto v___jp_797_;
}
}
}
v___jp_854_:
{
if (lean_ptr_tag(v___y_855_) == 0)
{
lean_object* v___x_857_; uint8_t v_isShared_858_; uint8_t v_isSharedCheck_900_; 
v_isSharedCheck_900_ = !lean_is_exclusive(v___y_855_);
if (v_isSharedCheck_900_ == 0)
{
lean_object* v_unused_901_; 
v_unused_901_ = lean_ctor_get(v___y_855_, 0);
lean_dec(v_unused_901_);
v___x_857_ = v___y_855_;
v_isShared_858_ = v_isSharedCheck_900_;
goto v_resetjp_856_;
}
else
{
lean_dec(v___y_855_);
v___x_857_ = lean_box(0);
v_isShared_858_ = v_isSharedCheck_900_;
goto v_resetjp_856_;
}
v_resetjp_856_:
{
lean_object* v___x_859_; lean_object* v___x_860_; lean_object* v___x_861_; lean_object* v___x_862_; lean_object* v___x_863_; 
v___x_859_ = l_Lean_mkConst(v_exprDef_732_, v___x_744_);
v___x_860_ = l_Lean_mkConst(v_certDef_733_, v___x_744_);
v___x_861_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__17));
v___x_862_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__20, &l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__20_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__20);
lean_inc_ref(v___x_860_);
lean_inc_ref(v___x_859_);
v___x_863_ = l_Lean_mkAppB(v___x_862_, v___x_859_, v___x_860_);
if (v_hasTrace_737_ == 0)
{
lean_object* v___x_864_; lean_object* v___x_866_; 
lean_del_object(v___x_728_);
v___x_864_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__13));
lean_inc(v_ref_735_);
if (v_isShared_858_ == 0)
{
lean_ctor_set_tag(v___x_857_, 1);
lean_ctor_set(v___x_857_, 0, v_ref_735_);
v___x_866_ = v___x_857_;
goto v_reusejp_865_;
}
else
{
lean_object* v_reuseFailAlloc_879_; 
v_reuseFailAlloc_879_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_879_, 0, v_ref_735_);
v___x_866_ = v_reuseFailAlloc_879_;
goto v_reusejp_865_;
}
v_reusejp_865_:
{
lean_object* v___y_867_; uint8_t v___y_868_; 
lean_inc_ref(v___x_863_);
{
struct lean_results_1 _res = l_Lean_Meta_nativeEqTrue(v___x_864_, v___x_863_, v___x_866_, v_hasTrace_737_, v_a_721_, v_a_722_, v_a_723_, v_a_724_);
v___y_867_ = _res.v0;
v___y_868_ = _res.v1;
}
if (v___y_868_ == 0)
{
if (!lean_is_scalar(v___y_867_))
{
lean_object* v_prf_869_; lean_object* v___x_870_; lean_object* v___x_871_; uint8_t v_tag_872_; 
lean_dec_ref(v___x_863_);
v_prf_869_ = lean_ctor_get(v___y_867_, 0);
lean_inc_ref(v_prf_869_);
lean_dec_ref_known(v___y_867_, 1);
v___x_870_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__22, &l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__22_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__22);
v___x_871_ = l_Lean_mkApp3(v___x_870_, v___x_859_, v___x_860_, v_prf_869_);
v_tag_872_ = 0;
struct lean_results_1 _res = {v___x_871_, v_tag_872_};
return _res;
}
else
{
lean_object* v___x_873_; lean_object* v___x_874_; lean_object* v___x_875_; 
lean_dec_ref(v___x_860_);
lean_dec_ref(v___x_859_);
v___x_873_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__16, &l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__16_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__16);
v___x_874_ = l_Lean_indentExpr(v___x_863_);
v___x_875_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_875_, 0, v___x_873_);
lean_ctor_set(v___x_875_, 1, v___x_874_);
return l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__3___redArg(v___x_875_, v_a_721_, v_a_722_, v_a_723_, v_a_724_);
}
}
else
{
uint8_t v_tag_878_; 
lean_dec_ref(v___x_863_);
lean_dec_ref(v___x_860_);
lean_dec_ref(v___x_859_);
v_tag_878_ = 1;
struct lean_results_1 _res = {v___y_867_, v_tag_878_};
return _res;
}
}
}
else
{
lean_object* v___x_880_; uint8_t v___x_881_; 
v___x_880_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__23, &l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__23_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__23);
v___x_881_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_736_, v_options_731_, v___x_880_);
if (v___x_881_ == 0)
{
lean_object* v___x_882_; uint8_t v___x_883_; 
v___x_882_ = l_Lean_trace_profiler;
v___x_883_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__1(v_options_731_, v___x_882_);
if (v___x_883_ == 0)
{
lean_object* v___x_884_; lean_object* v___x_886_; 
lean_del_object(v___x_728_);
v___x_884_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__13));
lean_inc(v_ref_735_);
if (v_isShared_858_ == 0)
{
lean_ctor_set_tag(v___x_857_, 1);
lean_ctor_set(v___x_857_, 0, v_ref_735_);
v___x_886_ = v___x_857_;
goto v_reusejp_885_;
}
else
{
lean_object* v_reuseFailAlloc_899_; 
v_reuseFailAlloc_899_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_899_, 0, v_ref_735_);
v___x_886_ = v_reuseFailAlloc_899_;
goto v_reusejp_885_;
}
v_reusejp_885_:
{
lean_object* v___y_887_; uint8_t v___y_888_; 
lean_inc_ref(v___x_863_);
{
struct lean_results_1 _res = l_Lean_Meta_nativeEqTrue(v___x_884_, v___x_863_, v___x_886_, v___x_883_, v_a_721_, v_a_722_, v_a_723_, v_a_724_);
v___y_887_ = _res.v0;
v___y_888_ = _res.v1;
}
if (v___y_888_ == 0)
{
if (!lean_is_scalar(v___y_887_))
{
lean_object* v_prf_889_; lean_object* v___x_890_; lean_object* v___x_891_; uint8_t v_tag_892_; 
lean_dec_ref(v___x_863_);
v_prf_889_ = lean_ctor_get(v___y_887_, 0);
lean_inc_ref(v_prf_889_);
lean_dec_ref_known(v___y_887_, 1);
v___x_890_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__22, &l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__22_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__22);
v___x_891_ = l_Lean_mkApp3(v___x_890_, v___x_859_, v___x_860_, v_prf_889_);
v_tag_892_ = 0;
struct lean_results_1 _res = {v___x_891_, v_tag_892_};
return _res;
}
else
{
lean_object* v___x_893_; lean_object* v___x_894_; lean_object* v___x_895_; 
lean_dec_ref(v___x_860_);
lean_dec_ref(v___x_859_);
v___x_893_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__16, &l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__16_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__16);
v___x_894_ = l_Lean_indentExpr(v___x_863_);
v___x_895_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_895_, 0, v___x_893_);
lean_ctor_set(v___x_895_, 1, v___x_894_);
return l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__3___redArg(v___x_895_, v_a_721_, v_a_722_, v_a_723_, v_a_724_);
}
}
else
{
uint8_t v_tag_898_; 
lean_dec_ref(v___x_863_);
lean_dec_ref(v___x_860_);
lean_dec_ref(v___x_859_);
v_tag_898_ = 1;
struct lean_results_1 _res = {v___y_887_, v_tag_898_};
return _res;
}
}
}
else
{
lean_del_object(v___x_857_);
v___y_812_ = v_ref_735_;
v___y_813_ = v___x_881_;
v___y_814_ = v___x_859_;
v___y_815_ = v___x_861_;
v___y_816_ = v___x_863_;
v___y_817_ = v_options_731_;
v___y_818_ = v___x_860_;
goto v___jp_811_;
}
}
else
{
lean_del_object(v___x_857_);
v___y_812_ = v_ref_735_;
v___y_813_ = v___x_881_;
v___y_814_ = v___x_859_;
v___y_815_ = v___x_861_;
v___y_816_ = v___x_863_;
v___y_817_ = v_options_731_;
v___y_818_ = v___x_860_;
goto v___jp_811_;
}
}
}
}
else
{
lean_object* v_a_902_; uint8_t v_tag_903_; 
lean_dec(v_certDef_733_);
lean_dec(v_exprDef_732_);
lean_del_object(v___x_728_);
v_a_902_ = lean_ctor_get(v___y_855_, 0);
lean_inc(v_a_902_);
lean_dec_ref_known(v___y_855_, 1);
v_tag_903_ = 1;
struct lean_results_1 _res = {v_a_902_, v_tag_903_};
return _res;
}
}
v___jp_904_:
{
lean_object* v___x_910_; double v___x_911_; double v___x_912_; double v___x_913_; double v___x_914_; double v___x_915_; lean_object* v___x_916_; lean_object* v___x_917_; lean_object* v___x_918_; lean_object* v___x_919_; lean_object* v___x_920_; 
v___x_910_ = lean_io_mono_nanos_now();
v___x_911_ = lean_float_of_nat(v___y_907_);
lean_dec(v___y_907_);
v___x_912_ = lean_float_of_bits(4741671816366391296ULL);
v___x_913_ = lean_float_div(v___x_911_, v___x_912_);
v___x_914_ = lean_float_of_nat(v___x_910_);
lean_dec(v___x_910_);
v___x_915_ = lean_float_div(v___x_914_, v___x_912_);
v___x_916_ = lean_box_float(v___x_913_);
v___x_917_ = lean_box_float(v___x_915_);
v___x_918_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_918_, 0, v___x_916_);
lean_ctor_set(v___x_918_, 1, v___x_917_);
v___x_919_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_919_, 0, v_a_909_);
lean_ctor_set(v___x_919_, 1, v___x_918_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__4(v___x_739_, v___x_746_, v___x_747_, v___y_906_, v___y_908_, v___y_905_, v___f_740_, v___x_919_, v_a_721_, v_a_722_, v_a_723_, v_a_724_);
v___x_920_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_920_, 0, _res.v0);
}
v___y_855_ = v___x_920_;
goto v___jp_854_;
}
v___jp_921_:
{
lean_object* v___x_927_; double v___x_928_; double v___x_929_; lean_object* v___x_930_; lean_object* v___x_931_; lean_object* v___x_932_; lean_object* v___x_933_; lean_object* v___x_934_; 
v___x_927_ = lean_io_get_num_heartbeats();
v___x_928_ = lean_float_of_nat(v___y_924_);
lean_dec(v___y_924_);
v___x_929_ = lean_float_of_nat(v___x_927_);
lean_dec(v___x_927_);
v___x_930_ = lean_box_float(v___x_928_);
v___x_931_ = lean_box_float(v___x_929_);
v___x_932_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_932_, 0, v___x_930_);
lean_ctor_set(v___x_932_, 1, v___x_931_);
v___x_933_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_933_, 0, v_a_926_);
lean_ctor_set(v___x_933_, 1, v___x_932_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__4(v___x_739_, v___x_746_, v___x_747_, v___y_923_, v___y_925_, v___y_922_, v___f_740_, v___x_933_, v_a_721_, v_a_722_, v_a_723_, v_a_724_);
v___x_934_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_934_, 0, _res.v0);
}
v___y_855_ = v___x_934_;
goto v___jp_854_;
}
v___jp_935_:
{
lean_object* v___y_940_; uint8_t v___y_941_; lean_object* v___x_942_; uint8_t v___x_943_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__0___redArg(v_a_724_);
v___y_940_ = _res.v0;
v___y_941_ = _res.v1;
}
v___x_942_ = l_Lean_trace_profiler_useHeartbeats;
v___x_943_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__1(v___y_936_, v___x_942_);
if (v___x_943_ == 0)
{
lean_object* v___x_944_; lean_object* v___y_945_; uint8_t v___y_946_; 
v___x_944_ = lean_io_mono_nanos_now();
lean_inc(v_certDef_733_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl(v_certDef_733_, v___y_937_, v___y_938_, v_a_723_, v_a_724_);
v___y_945_ = _res.v0;
v___y_946_ = _res.v1;
}
if (v___y_946_ == 0)
{
lean_object* v___x_947_; 
v___x_947_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_947_, 0, v___y_945_);
v___y_905_ = v___y_940_;
v___y_906_ = v___y_936_;
v___y_907_ = v___x_944_;
v___y_908_ = v___y_939_;
v_a_909_ = v___x_947_;
goto v___jp_904_;
}
else
{
lean_object* v___x_948_; 
v___x_948_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_948_, 0, v___y_945_);
v___y_905_ = v___y_940_;
v___y_906_ = v___y_936_;
v___y_907_ = v___x_944_;
v___y_908_ = v___y_939_;
v_a_909_ = v___x_948_;
goto v___jp_904_;
}
}
else
{
lean_object* v___x_949_; lean_object* v___y_950_; uint8_t v___y_951_; 
v___x_949_ = lean_io_get_num_heartbeats();
lean_inc(v_certDef_733_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl(v_certDef_733_, v___y_937_, v___y_938_, v_a_723_, v_a_724_);
v___y_950_ = _res.v0;
v___y_951_ = _res.v1;
}
if (v___y_951_ == 0)
{
lean_object* v___x_952_; 
v___x_952_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_952_, 0, v___y_950_);
v___y_922_ = v___y_940_;
v___y_923_ = v___y_936_;
v___y_924_ = v___x_949_;
v___y_925_ = v___y_939_;
v_a_926_ = v___x_952_;
goto v___jp_921_;
}
else
{
lean_object* v___x_953_; 
v___x_953_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_953_, 0, v___y_950_);
v___y_922_ = v___y_940_;
v___y_923_ = v___y_936_;
v___y_924_ = v___x_949_;
v___y_925_ = v___y_939_;
v_a_926_ = v___x_953_;
goto v___jp_921_;
}
}
}
v___jp_954_:
{
if (lean_ptr_tag(v___y_955_) == 0)
{
lean_object* v___x_956_; lean_object* v___x_957_; 
lean_dec_ref_known(v___y_955_, 1);
v___x_956_ = l_Lean_mkStrLit(v_cert_718_);
v___x_957_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__26, &l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__26_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__26);
if (v_hasTrace_737_ == 0)
{
lean_object* v___x_958_; 
lean_inc(v_certDef_733_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl(v_certDef_733_, v___x_956_, v___x_957_, v_a_723_, v_a_724_);
v___x_958_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_958_, 0, _res.v0);
}
v___y_855_ = v___x_958_;
goto v___jp_854_;
}
else
{
lean_object* v___x_959_; uint8_t v___x_960_; 
v___x_959_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__23, &l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__23_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__23);
v___x_960_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_736_, v_options_731_, v___x_959_);
if (v___x_960_ == 0)
{
lean_object* v___x_961_; uint8_t v___x_962_; 
v___x_961_ = l_Lean_trace_profiler;
v___x_962_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__1(v_options_731_, v___x_961_);
if (v___x_962_ == 0)
{
lean_object* v___x_963_; 
lean_inc(v_certDef_733_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl(v_certDef_733_, v___x_956_, v___x_957_, v_a_723_, v_a_724_);
v___x_963_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_963_, 0, _res.v0);
}
v___y_855_ = v___x_963_;
goto v___jp_854_;
}
else
{
v___y_936_ = v_options_731_;
v___y_937_ = v___x_956_;
v___y_938_ = v___x_957_;
v___y_939_ = v___x_960_;
goto v___jp_935_;
}
}
else
{
v___y_936_ = v_options_731_;
v___y_937_ = v___x_956_;
v___y_938_ = v___x_957_;
v___y_939_ = v___x_960_;
goto v___jp_935_;
}
}
}
else
{
lean_object* v_a_964_; uint8_t v_tag_965_; 
lean_dec(v_certDef_733_);
lean_dec(v_exprDef_732_);
lean_del_object(v___x_728_);
lean_dec_ref(v_cert_718_);
v_a_964_ = lean_ctor_get(v___y_955_, 0);
lean_inc(v_a_964_);
lean_dec_ref_known(v___y_955_, 1);
v_tag_965_ = 1;
struct lean_results_1 _res = {v_a_964_, v_tag_965_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___boxed(lean_object* v_cert_1017_, lean_object* v_ctx_1018_, lean_object* v_reflectionResult_1019_, lean_object* v_a_1020_, lean_object* v_a_1021_, lean_object* v_a_1022_, lean_object* v_a_1023_, lean_object* v_a_1024_){
_start:
{
lean_object* v_res_1025_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof(v_cert_1017_, v_ctx_1018_, v_reflectionResult_1019_, v_a_1020_, v_a_1021_, v_a_1022_, v_a_1023_);
v_res_1025_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1025_, 0, _res.v0);
}
lean_dec(v_a_1023_);
lean_dec_ref(v_a_1022_);
lean_dec(v_a_1021_);
lean_dec_ref(v_a_1020_);
return v_res_1025_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__2_spec__3(lean_object* v_00_u03b1_1026_, lean_object* v_x_1027_, lean_object* v___y_1028_, lean_object* v___y_1029_, lean_object* v___y_1030_, lean_object* v___y_1031_){
_start:
{
return l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__2_spec__3___redArg(v_x_1027_);
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__2_spec__3___boxed(lean_object* v_00_u03b1_1035_, lean_object* v_x_1036_, lean_object* v___y_1037_, lean_object* v___y_1038_, lean_object* v___y_1039_, lean_object* v___y_1040_, lean_object* v___y_1041_){
_start:
{
lean_object* v_res_1042_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__2_spec__3(v_00_u03b1_1035_, v_x_1036_, v___y_1037_, v___y_1038_, v___y_1039_, v___y_1040_);
v_res_1042_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1042_, 0, _res.v0);
}
lean_dec(v___y_1040_);
lean_dec_ref(v___y_1039_);
lean_dec(v___y_1038_);
lean_dec_ref(v___y_1037_);
lean_dec_ref(v_x_1036_);
return v_res_1042_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__3(lean_object* v_00_u03b1_1043_, lean_object* v_msg_1044_, lean_object* v___y_1045_, lean_object* v___y_1046_, lean_object* v___y_1047_, lean_object* v___y_1048_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__3___redArg(v_msg_1044_, v___y_1045_, v___y_1046_, v___y_1047_, v___y_1048_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__3___boxed(lean_object* v_00_u03b1_1052_, lean_object* v_msg_1053_, lean_object* v___y_1054_, lean_object* v___y_1055_, lean_object* v___y_1056_, lean_object* v___y_1057_, lean_object* v___y_1058_){
_start:
{
lean_object* v_res_1059_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__3(v_00_u03b1_1052_, v_msg_1053_, v___y_1054_, v___y_1055_, v___y_1056_, v___y_1057_);
v_res_1059_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1059_, 0, _res.v0);
}
lean_dec(v___y_1057_);
lean_dec_ref(v___y_1056_);
lean_dec(v___y_1055_);
lean_dec_ref(v___y_1054_);
return v_res_1059_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__4___redArg(lean_object* v___y_1060_){
_start:
{
lean_object* v___x_1062_; lean_object* v_traceState_1063_; lean_object* v_traces_1064_; lean_object* v___x_1065_; lean_object* v_traceState_1066_; lean_object* v_env_1067_; lean_object* v_nextMacroScope_1068_; lean_object* v_ngen_1069_; lean_object* v_auxDeclNGen_1070_; lean_object* v_cache_1071_; lean_object* v_recordedDeps_1072_; lean_object* v_messages_1073_; lean_object* v_infoState_1074_; lean_object* v_snapshotTasks_1075_; lean_object* v___x_1077_; uint8_t v_isShared_1078_; uint8_t v_isSharedCheck_1096_; 
v___x_1062_ = lean_st_ref_get(v___y_1060_);
v_traceState_1063_ = lean_ctor_get(v___x_1062_, 4);
lean_inc_ref(v_traceState_1063_);
lean_dec(v___x_1062_);
v_traces_1064_ = lean_ctor_get(v_traceState_1063_, 0);
lean_inc_ref(v_traces_1064_);
lean_dec_ref(v_traceState_1063_);
v___x_1065_ = lean_st_ref_take(v___y_1060_);
v_traceState_1066_ = lean_ctor_get(v___x_1065_, 4);
v_env_1067_ = lean_ctor_get(v___x_1065_, 0);
v_nextMacroScope_1068_ = lean_ctor_get(v___x_1065_, 1);
v_ngen_1069_ = lean_ctor_get(v___x_1065_, 2);
v_auxDeclNGen_1070_ = lean_ctor_get(v___x_1065_, 3);
v_cache_1071_ = lean_ctor_get(v___x_1065_, 5);
v_recordedDeps_1072_ = lean_ctor_get(v___x_1065_, 6);
v_messages_1073_ = lean_ctor_get(v___x_1065_, 7);
v_infoState_1074_ = lean_ctor_get(v___x_1065_, 8);
v_snapshotTasks_1075_ = lean_ctor_get(v___x_1065_, 9);
v_isSharedCheck_1096_ = !lean_is_exclusive(v___x_1065_);
if (v_isSharedCheck_1096_ == 0)
{
v___x_1077_ = v___x_1065_;
v_isShared_1078_ = v_isSharedCheck_1096_;
goto v_resetjp_1076_;
}
else
{
lean_inc(v_snapshotTasks_1075_);
lean_inc(v_infoState_1074_);
lean_inc(v_messages_1073_);
lean_inc(v_recordedDeps_1072_);
lean_inc(v_cache_1071_);
lean_inc(v_traceState_1066_);
lean_inc(v_auxDeclNGen_1070_);
lean_inc(v_ngen_1069_);
lean_inc(v_nextMacroScope_1068_);
lean_inc(v_env_1067_);
lean_dec(v___x_1065_);
v___x_1077_ = lean_box(0);
v_isShared_1078_ = v_isSharedCheck_1096_;
goto v_resetjp_1076_;
}
v_resetjp_1076_:
{
uint64_t v_tid_1079_; lean_object* v___x_1081_; uint8_t v_isShared_1082_; uint8_t v_isSharedCheck_1094_; 
v_tid_1079_ = lean_ctor_get_uint64(v_traceState_1066_, sizeof(void*)*1);
v_isSharedCheck_1094_ = !lean_is_exclusive(v_traceState_1066_);
if (v_isSharedCheck_1094_ == 0)
{
lean_object* v_unused_1095_; 
v_unused_1095_ = lean_ctor_get(v_traceState_1066_, 0);
lean_dec(v_unused_1095_);
v___x_1081_ = v_traceState_1066_;
v_isShared_1082_ = v_isSharedCheck_1094_;
goto v_resetjp_1080_;
}
else
{
lean_dec(v_traceState_1066_);
v___x_1081_ = lean_box(0);
v_isShared_1082_ = v_isSharedCheck_1094_;
goto v_resetjp_1080_;
}
v_resetjp_1080_:
{
lean_object* v___x_1083_; lean_object* v___x_1084_; lean_object* v___x_1085_; lean_object* v___x_1087_; 
v___x_1083_ = lean_unsigned_to_nat(32u);
v___x_1084_ = lean_mk_empty_array_with_capacity(v___x_1083_);
lean_dec_ref(v___x_1084_);
v___x_1085_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__0___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__0___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__0___redArg___closed__1);
if (v_isShared_1082_ == 0)
{
lean_ctor_set(v___x_1081_, 0, v___x_1085_);
v___x_1087_ = v___x_1081_;
goto v_reusejp_1086_;
}
else
{
lean_object* v_reuseFailAlloc_1093_; 
v_reuseFailAlloc_1093_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1093_, 0, v___x_1085_);
lean_ctor_set_uint64(v_reuseFailAlloc_1093_, sizeof(void*)*1, v_tid_1079_);
v___x_1087_ = v_reuseFailAlloc_1093_;
goto v_reusejp_1086_;
}
v_reusejp_1086_:
{
lean_object* v___x_1089_; 
if (v_isShared_1078_ == 0)
{
lean_ctor_set(v___x_1077_, 4, v___x_1087_);
v___x_1089_ = v___x_1077_;
goto v_reusejp_1088_;
}
else
{
lean_object* v_reuseFailAlloc_1092_; 
v_reuseFailAlloc_1092_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1092_, 0, v_env_1067_);
lean_ctor_set(v_reuseFailAlloc_1092_, 1, v_nextMacroScope_1068_);
lean_ctor_set(v_reuseFailAlloc_1092_, 2, v_ngen_1069_);
lean_ctor_set(v_reuseFailAlloc_1092_, 3, v_auxDeclNGen_1070_);
lean_ctor_set(v_reuseFailAlloc_1092_, 4, v___x_1087_);
lean_ctor_set(v_reuseFailAlloc_1092_, 5, v_cache_1071_);
lean_ctor_set(v_reuseFailAlloc_1092_, 6, v_recordedDeps_1072_);
lean_ctor_set(v_reuseFailAlloc_1092_, 7, v_messages_1073_);
lean_ctor_set(v_reuseFailAlloc_1092_, 8, v_infoState_1074_);
lean_ctor_set(v_reuseFailAlloc_1092_, 9, v_snapshotTasks_1075_);
v___x_1089_ = v_reuseFailAlloc_1092_;
goto v_reusejp_1088_;
}
v_reusejp_1088_:
{
lean_object* v___x_1090_; uint8_t v_tag_1091_; 
v___x_1090_ = lean_st_ref_put(v___y_1060_, v___x_1089_);
v_tag_1091_ = 0;
struct lean_results_1 _res = {v_traces_1064_, v_tag_1091_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__4___redArg___boxed(lean_object* v___y_1097_, lean_object* v___y_1098_){
_start:
{
lean_object* v_res_1099_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__4___redArg(v___y_1097_);
v_res_1099_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1099_, 0, _res.v0);
}
lean_dec(v___y_1097_);
return v_res_1099_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__4(lean_object* v___y_1100_, lean_object* v___y_1101_, lean_object* v___y_1102_, lean_object* v___y_1103_, lean_object* v___y_1104_, lean_object* v___y_1105_, lean_object* v___y_1106_, lean_object* v___y_1107_, lean_object* v___y_1108_, lean_object* v___y_1109_, lean_object* v___y_1110_, lean_object* v___y_1111_){
_start:
{
return l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__4___redArg(v___y_1111_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__4___boxed(lean_object* v___y_1115_, lean_object* v___y_1116_, lean_object* v___y_1117_, lean_object* v___y_1118_, lean_object* v___y_1119_, lean_object* v___y_1120_, lean_object* v___y_1121_, lean_object* v___y_1122_, lean_object* v___y_1123_, lean_object* v___y_1124_, lean_object* v___y_1125_, lean_object* v___y_1126_, lean_object* v___y_1127_){
_start:
{
lean_object* v_res_1128_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__4(v___y_1115_, v___y_1116_, v___y_1117_, v___y_1118_, v___y_1119_, v___y_1120_, v___y_1121_, v___y_1122_, v___y_1123_, v___y_1124_, v___y_1125_, v___y_1126_);
v_res_1128_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1128_, 0, _res.v0);
}
lean_dec(v___y_1126_);
lean_dec_ref(v___y_1125_);
lean_dec(v___y_1124_);
lean_dec_ref(v___y_1123_);
lean_dec(v___y_1122_);
lean_dec_ref(v___y_1121_);
lean_dec(v___y_1120_);
lean_dec_ref(v___y_1119_);
lean_dec(v___y_1118_);
lean_dec(v___y_1117_);
lean_dec_ref(v___y_1116_);
lean_dec(v___y_1115_);
return v_res_1128_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__0(lean_object* v_x_1134_, lean_object* v___y_1135_, lean_object* v___y_1136_, lean_object* v___y_1137_, lean_object* v___y_1138_, lean_object* v___y_1139_, lean_object* v___y_1140_, lean_object* v___y_1141_, lean_object* v___y_1142_, lean_object* v___y_1143_, lean_object* v___y_1144_, lean_object* v___y_1145_, lean_object* v___y_1146_){
_start:
{
lean_object* v___x_1148_; uint8_t v_tag_1149_; 
v___x_1148_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__0___closed__2));
v_tag_1149_ = 0;
struct lean_results_1 _res = {v___x_1148_, v_tag_1149_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__0___boxed(lean_object* v_x_1150_, lean_object* v___y_1151_, lean_object* v___y_1152_, lean_object* v___y_1153_, lean_object* v___y_1154_, lean_object* v___y_1155_, lean_object* v___y_1156_, lean_object* v___y_1157_, lean_object* v___y_1158_, lean_object* v___y_1159_, lean_object* v___y_1160_, lean_object* v___y_1161_, lean_object* v___y_1162_, lean_object* v___y_1163_){
_start:
{
lean_object* v_res_1164_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__0(v_x_1150_, v___y_1151_, v___y_1152_, v___y_1153_, v___y_1154_, v___y_1155_, v___y_1156_, v___y_1157_, v___y_1158_, v___y_1159_, v___y_1160_, v___y_1161_, v___y_1162_);
v_res_1164_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1164_, 0, _res.v0);
}
lean_dec(v___y_1162_);
lean_dec_ref(v___y_1161_);
lean_dec(v___y_1160_);
lean_dec_ref(v___y_1159_);
lean_dec(v___y_1158_);
lean_dec_ref(v___y_1157_);
lean_dec(v___y_1156_);
lean_dec_ref(v___y_1155_);
lean_dec(v___y_1154_);
lean_dec(v___y_1153_);
lean_dec_ref(v___y_1152_);
lean_dec(v___y_1151_);
lean_dec_ref(v_x_1150_);
return v_res_1164_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__1(lean_object* v_x_1170_, lean_object* v___y_1171_, lean_object* v___y_1172_, lean_object* v___y_1173_, lean_object* v___y_1174_, lean_object* v___y_1175_, lean_object* v___y_1176_, lean_object* v___y_1177_, lean_object* v___y_1178_, lean_object* v___y_1179_, lean_object* v___y_1180_, lean_object* v___y_1181_, lean_object* v___y_1182_){
_start:
{
lean_object* v___x_1184_; uint8_t v_tag_1185_; 
v___x_1184_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__1___closed__2));
v_tag_1185_ = 0;
struct lean_results_1 _res = {v___x_1184_, v_tag_1185_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__1___boxed(lean_object* v_x_1186_, lean_object* v___y_1187_, lean_object* v___y_1188_, lean_object* v___y_1189_, lean_object* v___y_1190_, lean_object* v___y_1191_, lean_object* v___y_1192_, lean_object* v___y_1193_, lean_object* v___y_1194_, lean_object* v___y_1195_, lean_object* v___y_1196_, lean_object* v___y_1197_, lean_object* v___y_1198_, lean_object* v___y_1199_){
_start:
{
lean_object* v_res_1200_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__1(v_x_1186_, v___y_1187_, v___y_1188_, v___y_1189_, v___y_1190_, v___y_1191_, v___y_1192_, v___y_1193_, v___y_1194_, v___y_1195_, v___y_1196_, v___y_1197_, v___y_1198_);
v_res_1200_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1200_, 0, _res.v0);
}
lean_dec(v___y_1198_);
lean_dec_ref(v___y_1197_);
lean_dec(v___y_1196_);
lean_dec_ref(v___y_1195_);
lean_dec(v___y_1194_);
lean_dec_ref(v___y_1193_);
lean_dec(v___y_1192_);
lean_dec_ref(v___y_1191_);
lean_dec(v___y_1190_);
lean_dec(v___y_1189_);
lean_dec_ref(v___y_1188_);
lean_dec(v___y_1187_);
lean_dec_ref(v_x_1186_);
return v_res_1200_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__2(lean_object* v_x_1206_, lean_object* v___y_1207_, lean_object* v___y_1208_, lean_object* v___y_1209_, lean_object* v___y_1210_, lean_object* v___y_1211_, lean_object* v___y_1212_, lean_object* v___y_1213_, lean_object* v___y_1214_, lean_object* v___y_1215_, lean_object* v___y_1216_, lean_object* v___y_1217_, lean_object* v___y_1218_){
_start:
{
lean_object* v___x_1220_; uint8_t v_tag_1221_; 
v___x_1220_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__2___closed__2));
v_tag_1221_ = 0;
struct lean_results_1 _res = {v___x_1220_, v_tag_1221_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__2___boxed(lean_object* v_x_1222_, lean_object* v___y_1223_, lean_object* v___y_1224_, lean_object* v___y_1225_, lean_object* v___y_1226_, lean_object* v___y_1227_, lean_object* v___y_1228_, lean_object* v___y_1229_, lean_object* v___y_1230_, lean_object* v___y_1231_, lean_object* v___y_1232_, lean_object* v___y_1233_, lean_object* v___y_1234_, lean_object* v___y_1235_){
_start:
{
lean_object* v_res_1236_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__2(v_x_1222_, v___y_1223_, v___y_1224_, v___y_1225_, v___y_1226_, v___y_1227_, v___y_1228_, v___y_1229_, v___y_1230_, v___y_1231_, v___y_1232_, v___y_1233_, v___y_1234_);
v_res_1236_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1236_, 0, _res.v0);
}
lean_dec(v___y_1234_);
lean_dec_ref(v___y_1233_);
lean_dec(v___y_1232_);
lean_dec_ref(v___y_1231_);
lean_dec(v___y_1230_);
lean_dec_ref(v___y_1229_);
lean_dec(v___y_1228_);
lean_dec_ref(v___y_1227_);
lean_dec(v___y_1226_);
lean_dec(v___y_1225_);
lean_dec_ref(v___y_1224_);
lean_dec(v___y_1223_);
lean_dec_ref(v_x_1222_);
return v_res_1236_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__3(lean_object* v_bvExpr_1237_, lean_object* v_x_1238_){
_start:
{
lean_object* v___x_1239_; 
v___x_1239_ = l_Std_Tactic_BVDecide_BVLogicalExpr_bitblast(v_bvExpr_1237_);
return v___x_1239_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__4(lean_object* v___f_1240_, lean_object* v___y_1241_, lean_object* v___y_1242_, lean_object* v___y_1243_, lean_object* v___y_1244_, lean_object* v___y_1245_, lean_object* v___y_1246_, lean_object* v___y_1247_, lean_object* v___y_1248_, lean_object* v___y_1249_, lean_object* v___y_1250_, lean_object* v___y_1251_){
_start:
{
lean_object* v_ref_1253_; lean_object* v___y_1254_; uint8_t v___y_1255_; 
v_ref_1253_ = lean_ctor_get(v___y_1250_, 2);
{
struct lean_results_1 _res = l_IO_lazyPure___redArg(v___f_1240_);
v___y_1254_ = _res.v0;
v___y_1255_ = _res.v1;
}
if (v___y_1255_ == 0)
{
uint8_t v_tag_1256_; 
v_tag_1256_ = 0;
struct lean_results_1 _res = {v___y_1254_, v_tag_1256_};
return _res;
}
else
{
lean_object* v___x_1257_; lean_object* v___x_1258_; lean_object* v___x_1259_; lean_object* v___x_1260_; uint8_t v_tag_1261_; 
v___x_1257_ = lean_io_error_to_string(v___y_1254_);
v___x_1258_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1258_, 0, v___x_1257_);
v___x_1259_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1259_, 0, v___x_1258_);
lean_inc(v_ref_1253_);
v___x_1260_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1260_, 0, v_ref_1253_);
lean_ctor_set(v___x_1260_, 1, v___x_1259_);
v_tag_1261_ = 1;
struct lean_results_1 _res = {v___x_1260_, v_tag_1261_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__4___boxed(lean_object* v___f_1262_, lean_object* v___y_1263_, lean_object* v___y_1264_, lean_object* v___y_1265_, lean_object* v___y_1266_, lean_object* v___y_1267_, lean_object* v___y_1268_, lean_object* v___y_1269_, lean_object* v___y_1270_, lean_object* v___y_1271_, lean_object* v___y_1272_, lean_object* v___y_1273_, lean_object* v___y_1274_){
_start:
{
lean_object* v_res_1275_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__4(v___f_1262_, v___y_1263_, v___y_1264_, v___y_1265_, v___y_1266_, v___y_1267_, v___y_1268_, v___y_1269_, v___y_1270_, v___y_1271_, v___y_1272_, v___y_1273_);
v_res_1275_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1275_, 0, _res.v0);
}
lean_dec(v___y_1273_);
lean_dec_ref(v___y_1272_);
lean_dec(v___y_1271_);
lean_dec_ref(v___y_1270_);
lean_dec(v___y_1269_);
lean_dec_ref(v___y_1268_);
lean_dec(v___y_1267_);
lean_dec_ref(v___y_1266_);
lean_dec(v___y_1265_);
lean_dec(v___y_1264_);
lean_dec_ref(v___y_1263_);
return v_res_1275_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__5_spec__9___redArg(lean_object* v_x_1276_){
_start:
{
if (lean_ptr_tag(v_x_1276_) == 0)
{
lean_object* v_a_1278_; uint8_t v_tag_1279_; 
v_a_1278_ = lean_ctor_get(v_x_1276_, 0);
v_tag_1279_ = 1;
lean_inc(v_a_1278_);
struct lean_results_1 _res = {v_a_1278_, v_tag_1279_};
return _res;
}
else
{
lean_object* v_a_1280_; uint8_t v_tag_1281_; 
v_a_1280_ = lean_ctor_get(v_x_1276_, 0);
v_tag_1281_ = 0;
lean_inc(v_a_1280_);
struct lean_results_1 _res = {v_a_1280_, v_tag_1281_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__5_spec__9___redArg___boxed(lean_object* v_x_1282_, lean_object* v___y_1283_){
_start:
{
lean_object* v_res_1284_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__5_spec__9___redArg(v_x_1282_);
v_res_1284_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1284_, 0, _res.v0);
}
lean_dec_ref(v_x_1282_);
return v_res_1284_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__8_spec__19(lean_object* v_e_1285_){
_start:
{
if (lean_ptr_tag(v_e_1285_) == 0)
{
uint8_t v___x_1286_; 
v___x_1286_ = 2;
return v___x_1286_;
}
else
{
uint8_t v___x_1287_; 
v___x_1287_ = 0;
return v___x_1287_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__8_spec__19___boxed(lean_object* v_e_1288_){
_start:
{
uint8_t v_res_1289_; lean_object* v_r_1290_; 
v_res_1289_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__8_spec__19(v_e_1288_);
lean_dec_ref(v_e_1288_);
v_r_1290_ = lean_box(v_res_1289_);
return v_r_1290_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__5_spec__8___redArg(lean_object* v_oldTraces_1291_, lean_object* v_data_1292_, lean_object* v_ref_1293_, lean_object* v_msg_1294_, lean_object* v___y_1295_, lean_object* v___y_1296_, lean_object* v___y_1297_, lean_object* v___y_1298_){
_start:
{
lean_object* v_toCold_1300_; lean_object* v_currRecDepth_1301_; lean_object* v_ref_1302_; uint16_t v_optionFlags_1303_; uint8_t v_suppressElabErrors_1304_; uint8_t v_checkDeprecated_1305_; uint8_t v_isRecordingDeps_1306_; lean_object* v_ref_1307_; lean_object* v___x_1308_; lean_object* v___x_1309_; lean_object* v_traceState_1310_; lean_object* v_traces_1311_; lean_object* v___x_1312_; size_t v_sz_1313_; size_t v___x_1314_; lean_object* v___x_1315_; lean_object* v_msg_1316_; lean_object* v___y_1317_; uint8_t v___y_1318_; lean_object* v___x_1319_; lean_object* v_traceState_1320_; lean_object* v_env_1321_; lean_object* v_nextMacroScope_1322_; lean_object* v_ngen_1323_; lean_object* v_auxDeclNGen_1324_; lean_object* v_cache_1325_; lean_object* v_recordedDeps_1326_; lean_object* v_messages_1327_; lean_object* v_infoState_1328_; lean_object* v_snapshotTasks_1329_; lean_object* v___x_1331_; uint8_t v_isShared_1332_; uint8_t v_isSharedCheck_1350_; 
v_toCold_1300_ = lean_ctor_get(v___y_1297_, 0);
v_currRecDepth_1301_ = lean_ctor_get(v___y_1297_, 1);
v_ref_1302_ = lean_ctor_get(v___y_1297_, 2);
v_optionFlags_1303_ = lean_ctor_get_uint16(v___y_1297_, sizeof(void*)*3);
v_suppressElabErrors_1304_ = lean_ctor_get_uint8(v___y_1297_, sizeof(void*)*3 + 2);
v_checkDeprecated_1305_ = lean_ctor_get_uint8(v___y_1297_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1306_ = lean_ctor_get_uint8(v___y_1297_, sizeof(void*)*3 + 4);
v_ref_1307_ = l_Lean_replaceRef(v_ref_1293_, v_ref_1302_);
lean_inc(v_currRecDepth_1301_);
lean_inc_ref(v_toCold_1300_);
v___x_1308_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1308_, 0, v_toCold_1300_);
lean_ctor_set(v___x_1308_, 1, v_currRecDepth_1301_);
lean_ctor_set(v___x_1308_, 2, v_ref_1307_);
lean_ctor_set_uint16(v___x_1308_, sizeof(void*)*3, v_optionFlags_1303_);
lean_ctor_set_uint8(v___x_1308_, sizeof(void*)*3 + 2, v_suppressElabErrors_1304_);
lean_ctor_set_uint8(v___x_1308_, sizeof(void*)*3 + 3, v_checkDeprecated_1305_);
lean_ctor_set_uint8(v___x_1308_, sizeof(void*)*3 + 4, v_isRecordingDeps_1306_);
v___x_1309_ = lean_st_ref_get(v___y_1298_);
v_traceState_1310_ = lean_ctor_get(v___x_1309_, 4);
lean_inc_ref(v_traceState_1310_);
lean_dec(v___x_1309_);
v_traces_1311_ = lean_ctor_get(v_traceState_1310_, 0);
lean_inc_ref(v_traces_1311_);
lean_dec_ref(v_traceState_1310_);
v___x_1312_ = l_Lean_PersistentArray_toArray___redArg(v_traces_1311_);
lean_dec_ref(v_traces_1311_);
v_sz_1313_ = lean_array_size(v___x_1312_);
v___x_1314_ = ((size_t)0ULL);
v___x_1315_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__2_spec__2_spec__3(v_sz_1313_, v___x_1314_, v___x_1312_);
v_msg_1316_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_msg_1316_, 0, v_data_1292_);
lean_ctor_set(v_msg_1316_, 1, v_msg_1294_);
lean_ctor_set(v_msg_1316_, 2, v___x_1315_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__3_spec__6(v_msg_1316_, v___y_1295_, v___y_1296_, v___x_1308_, v___y_1298_);
v___y_1317_ = _res.v0;
v___y_1318_ = _res.v1;
}
lean_dec_ref_known(v___x_1308_, 3);
v___x_1319_ = lean_st_ref_take(v___y_1298_);
v_traceState_1320_ = lean_ctor_get(v___x_1319_, 4);
v_env_1321_ = lean_ctor_get(v___x_1319_, 0);
v_nextMacroScope_1322_ = lean_ctor_get(v___x_1319_, 1);
v_ngen_1323_ = lean_ctor_get(v___x_1319_, 2);
v_auxDeclNGen_1324_ = lean_ctor_get(v___x_1319_, 3);
v_cache_1325_ = lean_ctor_get(v___x_1319_, 5);
v_recordedDeps_1326_ = lean_ctor_get(v___x_1319_, 6);
v_messages_1327_ = lean_ctor_get(v___x_1319_, 7);
v_infoState_1328_ = lean_ctor_get(v___x_1319_, 8);
v_snapshotTasks_1329_ = lean_ctor_get(v___x_1319_, 9);
v_isSharedCheck_1350_ = !lean_is_exclusive(v___x_1319_);
if (v_isSharedCheck_1350_ == 0)
{
v___x_1331_ = v___x_1319_;
v_isShared_1332_ = v_isSharedCheck_1350_;
goto v_resetjp_1330_;
}
else
{
lean_inc(v_snapshotTasks_1329_);
lean_inc(v_infoState_1328_);
lean_inc(v_messages_1327_);
lean_inc(v_recordedDeps_1326_);
lean_inc(v_cache_1325_);
lean_inc(v_traceState_1320_);
lean_inc(v_auxDeclNGen_1324_);
lean_inc(v_ngen_1323_);
lean_inc(v_nextMacroScope_1322_);
lean_inc(v_env_1321_);
lean_dec(v___x_1319_);
v___x_1331_ = lean_box(0);
v_isShared_1332_ = v_isSharedCheck_1350_;
goto v_resetjp_1330_;
}
v_resetjp_1330_:
{
uint64_t v_tid_1333_; lean_object* v___x_1335_; uint8_t v_isShared_1336_; uint8_t v_isSharedCheck_1348_; 
v_tid_1333_ = lean_ctor_get_uint64(v_traceState_1320_, sizeof(void*)*1);
v_isSharedCheck_1348_ = !lean_is_exclusive(v_traceState_1320_);
if (v_isSharedCheck_1348_ == 0)
{
lean_object* v_unused_1349_; 
v_unused_1349_ = lean_ctor_get(v_traceState_1320_, 0);
lean_dec(v_unused_1349_);
v___x_1335_ = v_traceState_1320_;
v_isShared_1336_ = v_isSharedCheck_1348_;
goto v_resetjp_1334_;
}
else
{
lean_dec(v_traceState_1320_);
v___x_1335_ = lean_box(0);
v_isShared_1336_ = v_isSharedCheck_1348_;
goto v_resetjp_1334_;
}
v_resetjp_1334_:
{
lean_object* v___x_1337_; lean_object* v___x_1338_; lean_object* v___x_1339_; lean_object* v___x_1341_; 
v___x_1337_ = lean_box(0);
v___x_1338_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1338_, 0, v_ref_1293_);
lean_ctor_set(v___x_1338_, 1, v___y_1317_);
v___x_1339_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_1291_, v___x_1338_);
if (v_isShared_1336_ == 0)
{
lean_ctor_set(v___x_1335_, 0, v___x_1339_);
v___x_1341_ = v___x_1335_;
goto v_reusejp_1340_;
}
else
{
lean_object* v_reuseFailAlloc_1347_; 
v_reuseFailAlloc_1347_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1347_, 0, v___x_1339_);
lean_ctor_set_uint64(v_reuseFailAlloc_1347_, sizeof(void*)*1, v_tid_1333_);
v___x_1341_ = v_reuseFailAlloc_1347_;
goto v_reusejp_1340_;
}
v_reusejp_1340_:
{
lean_object* v___x_1343_; 
if (v_isShared_1332_ == 0)
{
lean_ctor_set(v___x_1331_, 4, v___x_1341_);
v___x_1343_ = v___x_1331_;
goto v_reusejp_1342_;
}
else
{
lean_object* v_reuseFailAlloc_1346_; 
v_reuseFailAlloc_1346_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1346_, 0, v_env_1321_);
lean_ctor_set(v_reuseFailAlloc_1346_, 1, v_nextMacroScope_1322_);
lean_ctor_set(v_reuseFailAlloc_1346_, 2, v_ngen_1323_);
lean_ctor_set(v_reuseFailAlloc_1346_, 3, v_auxDeclNGen_1324_);
lean_ctor_set(v_reuseFailAlloc_1346_, 4, v___x_1341_);
lean_ctor_set(v_reuseFailAlloc_1346_, 5, v_cache_1325_);
lean_ctor_set(v_reuseFailAlloc_1346_, 6, v_recordedDeps_1326_);
lean_ctor_set(v_reuseFailAlloc_1346_, 7, v_messages_1327_);
lean_ctor_set(v_reuseFailAlloc_1346_, 8, v_infoState_1328_);
lean_ctor_set(v_reuseFailAlloc_1346_, 9, v_snapshotTasks_1329_);
v___x_1343_ = v_reuseFailAlloc_1346_;
goto v_reusejp_1342_;
}
v_reusejp_1342_:
{
lean_object* v___x_1344_; uint8_t v_tag_1345_; 
v___x_1344_ = lean_st_ref_put(v___y_1298_, v___x_1343_);
v_tag_1345_ = 0;
struct lean_results_1 _res = {v___x_1337_, v_tag_1345_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__5_spec__8___redArg___boxed(lean_object* v_oldTraces_1351_, lean_object* v_data_1352_, lean_object* v_ref_1353_, lean_object* v_msg_1354_, lean_object* v___y_1355_, lean_object* v___y_1356_, lean_object* v___y_1357_, lean_object* v___y_1358_, lean_object* v___y_1359_){
_start:
{
lean_object* v_res_1360_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__5_spec__8___redArg(v_oldTraces_1351_, v_data_1352_, v_ref_1353_, v_msg_1354_, v___y_1355_, v___y_1356_, v___y_1357_, v___y_1358_);
v_res_1360_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1360_, 0, _res.v0);
}
lean_dec(v___y_1358_);
lean_dec_ref(v___y_1357_);
lean_dec(v___y_1356_);
lean_dec_ref(v___y_1355_);
return v_res_1360_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__8(lean_object* v_cls_1361_, uint8_t v_collapsed_1362_, lean_object* v_tag_1363_, lean_object* v_opts_1364_, uint8_t v_clsEnabled_1365_, lean_object* v_oldTraces_1366_, lean_object* v_msg_1367_, lean_object* v_resStartStop_1368_, lean_object* v___y_1369_, lean_object* v___y_1370_, lean_object* v___y_1371_, lean_object* v___y_1372_, lean_object* v___y_1373_, lean_object* v___y_1374_, lean_object* v___y_1375_, lean_object* v___y_1376_, lean_object* v___y_1377_, lean_object* v___y_1378_, lean_object* v___y_1379_, lean_object* v___y_1380_){
_start:
{
lean_object* v_fst_1382_; lean_object* v_snd_1383_; lean_object* v___y_1385_; lean_object* v___y_1386_; lean_object* v_data_1387_; lean_object* v_fst_1393_; lean_object* v_snd_1394_; lean_object* v___x_1395_; uint8_t v___x_1396_; lean_object* v___y_1398_; lean_object* v_a_1399_; uint8_t v___y_1414_; double v___y_1447_; 
v_fst_1382_ = lean_ctor_get(v_resStartStop_1368_, 0);
lean_inc(v_fst_1382_);
v_snd_1383_ = lean_ctor_get(v_resStartStop_1368_, 1);
lean_inc(v_snd_1383_);
lean_dec_ref(v_resStartStop_1368_);
v_fst_1393_ = lean_ctor_get(v_snd_1383_, 0);
lean_inc(v_fst_1393_);
v_snd_1394_ = lean_ctor_get(v_snd_1383_, 1);
lean_inc(v_snd_1394_);
lean_dec(v_snd_1383_);
v___x_1395_ = l_Lean_trace_profiler;
v___x_1396_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__1(v_opts_1364_, v___x_1395_);
if (v___x_1396_ == 0)
{
v___y_1414_ = v___x_1396_;
goto v___jp_1413_;
}
else
{
lean_object* v___x_1452_; uint8_t v___x_1453_; 
v___x_1452_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1453_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__1(v_opts_1364_, v___x_1452_);
if (v___x_1453_ == 0)
{
lean_object* v___x_1454_; lean_object* v___x_1455_; double v___x_1456_; double v___x_1457_; double v___x_1458_; 
v___x_1454_ = l_Lean_trace_profiler_threshold;
v___x_1455_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl_spec__0(v_opts_1364_, v___x_1454_);
v___x_1456_ = lean_float_of_nat(v___x_1455_);
lean_dec(v___x_1455_);
v___x_1457_ = lean_float_of_bits(4652007308841189376ULL);
v___x_1458_ = lean_float_div(v___x_1456_, v___x_1457_);
v___y_1447_ = v___x_1458_;
goto v___jp_1446_;
}
else
{
lean_object* v___x_1459_; lean_object* v___x_1460_; double v___x_1461_; 
v___x_1459_ = l_Lean_trace_profiler_threshold;
v___x_1460_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl_spec__0(v_opts_1364_, v___x_1459_);
v___x_1461_ = lean_float_of_nat(v___x_1460_);
lean_dec(v___x_1460_);
v___y_1447_ = v___x_1461_;
goto v___jp_1446_;
}
}
v___jp_1384_:
{
lean_object* v___y_1388_; uint8_t v___y_1389_; 
lean_inc(v___y_1386_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__5_spec__8___redArg(v_oldTraces_1366_, v_data_1387_, v___y_1386_, v___y_1385_, v___y_1377_, v___y_1378_, v___y_1379_, v___y_1380_);
v___y_1388_ = _res.v0;
v___y_1389_ = _res.v1;
}
if (v___y_1389_ == 0)
{
lean_object* v___y_1390_; uint8_t v___y_1391_; 
lean_dec(v___y_1388_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__5_spec__9___redArg(v_fst_1382_);
v___y_1390_ = _res.v0;
v___y_1391_ = _res.v1;
}
lean_dec(v_fst_1382_);
struct lean_results_1 _res = {v___y_1390_, v___y_1391_};
return _res;
}
else
{
uint8_t v_tag_1392_; 
lean_dec(v_fst_1382_);
v_tag_1392_ = 1;
struct lean_results_1 _res = {v___y_1388_, v_tag_1392_};
return _res;
}
}
v___jp_1397_:
{
uint8_t v_result_1400_; lean_object* v___x_1401_; lean_object* v___x_1402_; double v___x_1403_; lean_object* v_data_1404_; 
v_result_1400_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__8_spec__19(v_fst_1382_);
v___x_1401_ = lean_box(v_result_1400_);
v___x_1402_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1402_, 0, v___x_1401_);
v___x_1403_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_1363_);
lean_inc_ref(v___x_1402_);
lean_inc(v_cls_1361_);
v_data_1404_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_1404_, 0, v_cls_1361_);
lean_ctor_set(v_data_1404_, 1, v___x_1402_);
lean_ctor_set(v_data_1404_, 2, v_tag_1363_);
lean_ctor_set_float(v_data_1404_, sizeof(void*)*3, v___x_1403_);
lean_ctor_set_float(v_data_1404_, sizeof(void*)*3 + 8, v___x_1403_);
lean_ctor_set_uint8(v_data_1404_, sizeof(void*)*3 + 16, v_collapsed_1362_);
if (v___x_1396_ == 0)
{
lean_dec_ref_known(v___x_1402_, 1);
lean_dec(v_snd_1394_);
lean_dec(v_fst_1393_);
lean_dec_ref(v_tag_1363_);
lean_dec(v_cls_1361_);
v___y_1385_ = v_a_1399_;
v___y_1386_ = v___y_1398_;
v_data_1387_ = v_data_1404_;
goto v___jp_1384_;
}
else
{
lean_object* v_data_1405_; double v___x_1406_; double v___x_1407_; 
lean_dec_ref_known(v_data_1404_, 3);
v_data_1405_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_1405_, 0, v_cls_1361_);
lean_ctor_set(v_data_1405_, 1, v___x_1402_);
lean_ctor_set(v_data_1405_, 2, v_tag_1363_);
v___x_1406_ = lean_unbox_float(v_fst_1393_);
lean_dec(v_fst_1393_);
lean_ctor_set_float(v_data_1405_, sizeof(void*)*3, v___x_1406_);
v___x_1407_ = lean_unbox_float(v_snd_1394_);
lean_dec(v_snd_1394_);
lean_ctor_set_float(v_data_1405_, sizeof(void*)*3 + 8, v___x_1407_);
lean_ctor_set_uint8(v_data_1405_, sizeof(void*)*3 + 16, v_collapsed_1362_);
v___y_1385_ = v_a_1399_;
v___y_1386_ = v___y_1398_;
v_data_1387_ = v_data_1405_;
goto v___jp_1384_;
}
}
v___jp_1408_:
{
lean_object* v_ref_1409_; lean_object* v___x_1410_; 
v_ref_1409_ = lean_ctor_get(v___y_1379_, 2);
lean_inc(v___y_1380_);
lean_inc_ref(v___y_1379_);
lean_inc(v___y_1378_);
lean_inc_ref(v___y_1377_);
lean_inc(v___y_1376_);
lean_inc_ref(v___y_1375_);
lean_inc(v___y_1374_);
lean_inc_ref(v___y_1373_);
lean_inc(v___y_1372_);
lean_inc(v___y_1371_);
lean_inc_ref(v___y_1370_);
lean_inc(v___y_1369_);
lean_inc(v_fst_1382_);
v___x_1410_ = lean_apply_14(v_msg_1367_, v_fst_1382_, v___y_1369_, v___y_1370_, v___y_1371_, v___y_1372_, v___y_1373_, v___y_1374_, v___y_1375_, v___y_1376_, v___y_1377_, v___y_1378_, v___y_1379_, v___y_1380_, lean_box(0));
if (lean_ptr_tag(v___x_1410_) == 0)
{
lean_object* v_a_1411_; 
v_a_1411_ = lean_ctor_get(v___x_1410_, 0);
lean_inc(v_a_1411_);
lean_dec_ref_known(v___x_1410_, 1);
v___y_1398_ = v_ref_1409_;
v_a_1399_ = v_a_1411_;
goto v___jp_1397_;
}
else
{
lean_object* v___x_1412_; 
lean_dec_ref_known(v___x_1410_, 1);
v___x_1412_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__4___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__4___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__4___closed__1);
v___y_1398_ = v_ref_1409_;
v_a_1399_ = v___x_1412_;
goto v___jp_1397_;
}
}
v___jp_1413_:
{
if (v_clsEnabled_1365_ == 0)
{
if (v___y_1414_ == 0)
{
lean_object* v___x_1415_; lean_object* v_traceState_1416_; lean_object* v_env_1417_; lean_object* v_nextMacroScope_1418_; lean_object* v_ngen_1419_; lean_object* v_auxDeclNGen_1420_; lean_object* v_cache_1421_; lean_object* v_recordedDeps_1422_; lean_object* v_messages_1423_; lean_object* v_infoState_1424_; lean_object* v_snapshotTasks_1425_; lean_object* v___x_1427_; uint8_t v_isShared_1428_; uint8_t v_isSharedCheck_1445_; 
lean_dec(v_snd_1394_);
lean_dec(v_fst_1393_);
lean_dec_ref(v_msg_1367_);
lean_dec_ref(v_tag_1363_);
lean_dec(v_cls_1361_);
v___x_1415_ = lean_st_ref_take(v___y_1380_);
v_traceState_1416_ = lean_ctor_get(v___x_1415_, 4);
v_env_1417_ = lean_ctor_get(v___x_1415_, 0);
v_nextMacroScope_1418_ = lean_ctor_get(v___x_1415_, 1);
v_ngen_1419_ = lean_ctor_get(v___x_1415_, 2);
v_auxDeclNGen_1420_ = lean_ctor_get(v___x_1415_, 3);
v_cache_1421_ = lean_ctor_get(v___x_1415_, 5);
v_recordedDeps_1422_ = lean_ctor_get(v___x_1415_, 6);
v_messages_1423_ = lean_ctor_get(v___x_1415_, 7);
v_infoState_1424_ = lean_ctor_get(v___x_1415_, 8);
v_snapshotTasks_1425_ = lean_ctor_get(v___x_1415_, 9);
v_isSharedCheck_1445_ = !lean_is_exclusive(v___x_1415_);
if (v_isSharedCheck_1445_ == 0)
{
v___x_1427_ = v___x_1415_;
v_isShared_1428_ = v_isSharedCheck_1445_;
goto v_resetjp_1426_;
}
else
{
lean_inc(v_snapshotTasks_1425_);
lean_inc(v_infoState_1424_);
lean_inc(v_messages_1423_);
lean_inc(v_recordedDeps_1422_);
lean_inc(v_cache_1421_);
lean_inc(v_traceState_1416_);
lean_inc(v_auxDeclNGen_1420_);
lean_inc(v_ngen_1419_);
lean_inc(v_nextMacroScope_1418_);
lean_inc(v_env_1417_);
lean_dec(v___x_1415_);
v___x_1427_ = lean_box(0);
v_isShared_1428_ = v_isSharedCheck_1445_;
goto v_resetjp_1426_;
}
v_resetjp_1426_:
{
uint64_t v_tid_1429_; lean_object* v_traces_1430_; lean_object* v___x_1432_; uint8_t v_isShared_1433_; uint8_t v_isSharedCheck_1444_; 
v_tid_1429_ = lean_ctor_get_uint64(v_traceState_1416_, sizeof(void*)*1);
v_traces_1430_ = lean_ctor_get(v_traceState_1416_, 0);
v_isSharedCheck_1444_ = !lean_is_exclusive(v_traceState_1416_);
if (v_isSharedCheck_1444_ == 0)
{
v___x_1432_ = v_traceState_1416_;
v_isShared_1433_ = v_isSharedCheck_1444_;
goto v_resetjp_1431_;
}
else
{
lean_inc(v_traces_1430_);
lean_dec(v_traceState_1416_);
v___x_1432_ = lean_box(0);
v_isShared_1433_ = v_isSharedCheck_1444_;
goto v_resetjp_1431_;
}
v_resetjp_1431_:
{
lean_object* v___x_1434_; lean_object* v___x_1436_; 
v___x_1434_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_1366_, v_traces_1430_);
lean_dec_ref(v_traces_1430_);
if (v_isShared_1433_ == 0)
{
lean_ctor_set(v___x_1432_, 0, v___x_1434_);
v___x_1436_ = v___x_1432_;
goto v_reusejp_1435_;
}
else
{
lean_object* v_reuseFailAlloc_1443_; 
v_reuseFailAlloc_1443_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1443_, 0, v___x_1434_);
lean_ctor_set_uint64(v_reuseFailAlloc_1443_, sizeof(void*)*1, v_tid_1429_);
v___x_1436_ = v_reuseFailAlloc_1443_;
goto v_reusejp_1435_;
}
v_reusejp_1435_:
{
lean_object* v___x_1438_; 
if (v_isShared_1428_ == 0)
{
lean_ctor_set(v___x_1427_, 4, v___x_1436_);
v___x_1438_ = v___x_1427_;
goto v_reusejp_1437_;
}
else
{
lean_object* v_reuseFailAlloc_1442_; 
v_reuseFailAlloc_1442_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1442_, 0, v_env_1417_);
lean_ctor_set(v_reuseFailAlloc_1442_, 1, v_nextMacroScope_1418_);
lean_ctor_set(v_reuseFailAlloc_1442_, 2, v_ngen_1419_);
lean_ctor_set(v_reuseFailAlloc_1442_, 3, v_auxDeclNGen_1420_);
lean_ctor_set(v_reuseFailAlloc_1442_, 4, v___x_1436_);
lean_ctor_set(v_reuseFailAlloc_1442_, 5, v_cache_1421_);
lean_ctor_set(v_reuseFailAlloc_1442_, 6, v_recordedDeps_1422_);
lean_ctor_set(v_reuseFailAlloc_1442_, 7, v_messages_1423_);
lean_ctor_set(v_reuseFailAlloc_1442_, 8, v_infoState_1424_);
lean_ctor_set(v_reuseFailAlloc_1442_, 9, v_snapshotTasks_1425_);
v___x_1438_ = v_reuseFailAlloc_1442_;
goto v_reusejp_1437_;
}
v_reusejp_1437_:
{
lean_object* v___x_1439_; lean_object* v___y_1440_; uint8_t v___y_1441_; 
v___x_1439_ = lean_st_ref_put(v___y_1380_, v___x_1438_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__5_spec__9___redArg(v_fst_1382_);
v___y_1440_ = _res.v0;
v___y_1441_ = _res.v1;
}
lean_dec(v_fst_1382_);
struct lean_results_1 _res = {v___y_1440_, v___y_1441_};
return _res;
}
}
}
}
}
else
{
goto v___jp_1408_;
}
}
else
{
goto v___jp_1408_;
}
}
v___jp_1446_:
{
double v___x_1448_; double v___x_1449_; double v___x_1450_; uint8_t v___x_1451_; 
v___x_1448_ = lean_unbox_float(v_snd_1394_);
v___x_1449_ = lean_unbox_float(v_fst_1393_);
v___x_1450_ = lean_float_sub(v___x_1448_, v___x_1449_);
v___x_1451_ = lean_float_decLt(v___y_1447_, v___x_1450_);
v___y_1414_ = v___x_1451_;
goto v___jp_1413_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__8___boxed(lean_object** _args){
lean_object* v_cls_1462_ = _args[0];
lean_object* v_collapsed_1463_ = _args[1];
lean_object* v_tag_1464_ = _args[2];
lean_object* v_opts_1465_ = _args[3];
lean_object* v_clsEnabled_1466_ = _args[4];
lean_object* v_oldTraces_1467_ = _args[5];
lean_object* v_msg_1468_ = _args[6];
lean_object* v_resStartStop_1469_ = _args[7];
lean_object* v___y_1470_ = _args[8];
lean_object* v___y_1471_ = _args[9];
lean_object* v___y_1472_ = _args[10];
lean_object* v___y_1473_ = _args[11];
lean_object* v___y_1474_ = _args[12];
lean_object* v___y_1475_ = _args[13];
lean_object* v___y_1476_ = _args[14];
lean_object* v___y_1477_ = _args[15];
lean_object* v___y_1478_ = _args[16];
lean_object* v___y_1479_ = _args[17];
lean_object* v___y_1480_ = _args[18];
lean_object* v___y_1481_ = _args[19];
lean_object* v___y_1482_ = _args[20];
_start:
{
uint8_t v_collapsed_boxed_1483_; uint8_t v_clsEnabled_boxed_1484_; lean_object* v_res_1485_; 
v_collapsed_boxed_1483_ = lean_unbox(v_collapsed_1463_);
v_clsEnabled_boxed_1484_ = lean_unbox(v_clsEnabled_1466_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__8(v_cls_1462_, v_collapsed_boxed_1483_, v_tag_1464_, v_opts_1465_, v_clsEnabled_boxed_1484_, v_oldTraces_1467_, v_msg_1468_, v_resStartStop_1469_, v___y_1470_, v___y_1471_, v___y_1472_, v___y_1473_, v___y_1474_, v___y_1475_, v___y_1476_, v___y_1477_, v___y_1478_, v___y_1479_, v___y_1480_, v___y_1481_);
v_res_1485_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1485_, 0, _res.v0);
}
lean_dec(v___y_1481_);
lean_dec_ref(v___y_1480_);
lean_dec(v___y_1479_);
lean_dec_ref(v___y_1478_);
lean_dec(v___y_1477_);
lean_dec_ref(v___y_1476_);
lean_dec(v___y_1475_);
lean_dec_ref(v___y_1474_);
lean_dec(v___y_1473_);
lean_dec(v___y_1472_);
lean_dec_ref(v___y_1471_);
lean_dec(v___y_1470_);
lean_dec_ref(v_opts_1465_);
return v_res_1485_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__5(lean_object* v___f_1486_, lean_object* v_cls_1487_, uint8_t v___x_1488_, lean_object* v___x_1489_, lean_object* v___f_1490_, lean_object* v___f_1491_, lean_object* v_opts_1492_, lean_object* v___y_1493_, lean_object* v___y_1494_, lean_object* v___y_1495_, lean_object* v___y_1496_, lean_object* v___y_1497_, lean_object* v___y_1498_, lean_object* v___y_1499_, lean_object* v___y_1500_, lean_object* v___y_1501_, lean_object* v___y_1502_, lean_object* v___y_1503_, lean_object* v___y_1504_){
_start:
{
lean_object* v___y_1507_; lean_object* v___y_1508_; uint8_t v___y_1509_; lean_object* v_a_1510_; lean_object* v___y_1521_; uint8_t v___y_1522_; lean_object* v___y_1523_; lean_object* v_a_1524_; uint8_t v_hasTrace_1537_; 
v_hasTrace_1537_ = lean_ctor_get_uint8(v_opts_1492_, sizeof(void*)*1);
if (v_hasTrace_1537_ == 0)
{
lean_object* v___x_1538_; 
lean_dec_ref(v___f_1491_);
lean_dec_ref(v___f_1490_);
lean_dec_ref(v___x_1489_);
lean_dec(v_cls_1487_);
lean_inc(v___y_1504_);
lean_inc_ref(v___y_1503_);
lean_inc(v___y_1502_);
lean_inc_ref(v___y_1501_);
lean_inc(v___y_1500_);
lean_inc_ref(v___y_1499_);
lean_inc(v___y_1498_);
lean_inc_ref(v___y_1497_);
lean_inc(v___y_1496_);
lean_inc(v___y_1495_);
lean_inc_ref(v___y_1494_);
v___x_1538_ = lean_apply_12(v___f_1486_, v___y_1494_, v___y_1495_, v___y_1496_, v___y_1497_, v___y_1498_, v___y_1499_, v___y_1500_, v___y_1501_, v___y_1502_, v___y_1503_, v___y_1504_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1538_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1538_);
lean_dec_ref(v___x_1538_);
return _res;
}
else
{
lean_object* v_toCold_1539_; lean_object* v_ref_1540_; uint8_t v___y_1542_; uint8_t v_a_1566_; lean_object* v_options_1570_; uint8_t v_hasTrace_1571_; 
v_toCold_1539_ = lean_ctor_get(v___y_1503_, 0);
v_ref_1540_ = lean_ctor_get(v___y_1503_, 2);
v_options_1570_ = lean_ctor_get(v_toCold_1539_, 2);
v_hasTrace_1571_ = lean_ctor_get_uint8(v_options_1570_, sizeof(void*)*1);
if (v_hasTrace_1571_ == 0)
{
v_a_1566_ = v_hasTrace_1571_;
goto v___jp_1565_;
}
else
{
lean_object* v_inheritedTraceOptions_1572_; lean_object* v___x_1573_; lean_object* v___x_1574_; uint8_t v___x_1575_; 
v_inheritedTraceOptions_1572_ = lean_ctor_get(v_toCold_1539_, 11);
v___x_1573_ = ((lean_object*)(l_Lean_Options_set___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl_spec__1___closed__1));
lean_inc(v_cls_1487_);
v___x_1574_ = l_Lean_Name_append(v___x_1573_, v_cls_1487_);
v___x_1575_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1572_, v_options_1570_, v___x_1574_);
lean_dec(v___x_1574_);
if (v___x_1575_ == 0)
{
v_a_1566_ = v___x_1575_;
goto v___jp_1565_;
}
else
{
lean_dec_ref(v___f_1486_);
v___y_1542_ = v___x_1575_;
goto v___jp_1541_;
}
}
v___jp_1541_:
{
lean_object* v___y_1543_; uint8_t v___y_1544_; lean_object* v___x_1545_; uint8_t v___x_1546_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__4___redArg(v___y_1504_);
v___y_1543_ = _res.v0;
v___y_1544_ = _res.v1;
}
v___x_1545_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1546_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__1(v_opts_1492_, v___x_1545_);
if (v___x_1546_ == 0)
{
lean_object* v___x_1547_; lean_object* v___y_1548_; uint8_t v___y_1549_; 
v___x_1547_ = lean_io_mono_nanos_now();
{
struct lean_results_1 _res = l_IO_lazyPure___redArg(v___f_1491_);
v___y_1548_ = _res.v0;
v___y_1549_ = _res.v1;
}
if (v___y_1549_ == 0)
{
lean_object* v___x_1550_; 
v___x_1550_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1550_, 0, v___y_1548_);
v___y_1521_ = v___y_1543_;
v___y_1522_ = v___y_1542_;
v___y_1523_ = v___x_1547_;
v_a_1524_ = v___x_1550_;
goto v___jp_1520_;
}
else
{
lean_object* v___x_1551_; lean_object* v___x_1552_; lean_object* v___x_1553_; lean_object* v___x_1554_; lean_object* v___x_1555_; 
v___x_1551_ = lean_io_error_to_string(v___y_1548_);
v___x_1552_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1552_, 0, v___x_1551_);
v___x_1553_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1553_, 0, v___x_1552_);
lean_inc(v_ref_1540_);
v___x_1554_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1554_, 0, v_ref_1540_);
lean_ctor_set(v___x_1554_, 1, v___x_1553_);
v___x_1555_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1555_, 0, v___x_1554_);
v___y_1521_ = v___y_1543_;
v___y_1522_ = v___y_1542_;
v___y_1523_ = v___x_1547_;
v_a_1524_ = v___x_1555_;
goto v___jp_1520_;
}
}
else
{
lean_object* v___x_1556_; lean_object* v___y_1557_; uint8_t v___y_1558_; 
v___x_1556_ = lean_io_get_num_heartbeats();
{
struct lean_results_1 _res = l_IO_lazyPure___redArg(v___f_1491_);
v___y_1557_ = _res.v0;
v___y_1558_ = _res.v1;
}
if (v___y_1558_ == 0)
{
lean_object* v___x_1559_; 
v___x_1559_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1559_, 0, v___y_1557_);
v___y_1507_ = v___y_1543_;
v___y_1508_ = v___x_1556_;
v___y_1509_ = v___y_1542_;
v_a_1510_ = v___x_1559_;
goto v___jp_1506_;
}
else
{
lean_object* v___x_1560_; lean_object* v___x_1561_; lean_object* v___x_1562_; lean_object* v___x_1563_; lean_object* v___x_1564_; 
v___x_1560_ = lean_io_error_to_string(v___y_1557_);
v___x_1561_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1561_, 0, v___x_1560_);
v___x_1562_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1562_, 0, v___x_1561_);
lean_inc(v_ref_1540_);
v___x_1563_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1563_, 0, v_ref_1540_);
lean_ctor_set(v___x_1563_, 1, v___x_1562_);
v___x_1564_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1564_, 0, v___x_1563_);
v___y_1507_ = v___y_1543_;
v___y_1508_ = v___x_1556_;
v___y_1509_ = v___y_1542_;
v_a_1510_ = v___x_1564_;
goto v___jp_1506_;
}
}
}
v___jp_1565_:
{
lean_object* v___x_1567_; uint8_t v___x_1568_; 
v___x_1567_ = l_Lean_trace_profiler;
v___x_1568_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__1(v_opts_1492_, v___x_1567_);
if (v___x_1568_ == 0)
{
lean_object* v___x_1569_; 
lean_dec_ref(v___f_1491_);
lean_dec_ref(v___f_1490_);
lean_dec_ref(v___x_1489_);
lean_dec(v_cls_1487_);
lean_inc(v___y_1504_);
lean_inc_ref(v___y_1503_);
lean_inc(v___y_1502_);
lean_inc_ref(v___y_1501_);
lean_inc(v___y_1500_);
lean_inc_ref(v___y_1499_);
lean_inc(v___y_1498_);
lean_inc_ref(v___y_1497_);
lean_inc(v___y_1496_);
lean_inc(v___y_1495_);
lean_inc_ref(v___y_1494_);
v___x_1569_ = lean_apply_12(v___f_1486_, v___y_1494_, v___y_1495_, v___y_1496_, v___y_1497_, v___y_1498_, v___y_1499_, v___y_1500_, v___y_1501_, v___y_1502_, v___y_1503_, v___y_1504_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1569_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1569_);
lean_dec_ref(v___x_1569_);
return _res;
}
else
{
lean_dec_ref(v___f_1486_);
v___y_1542_ = v_a_1566_;
goto v___jp_1541_;
}
}
}
v___jp_1506_:
{
lean_object* v___x_1511_; double v___x_1512_; double v___x_1513_; lean_object* v___x_1514_; lean_object* v___x_1515_; lean_object* v___x_1516_; lean_object* v___x_1517_; 
v___x_1511_ = lean_io_get_num_heartbeats();
v___x_1512_ = lean_float_of_nat(v___y_1508_);
lean_dec(v___y_1508_);
v___x_1513_ = lean_float_of_nat(v___x_1511_);
lean_dec(v___x_1511_);
v___x_1514_ = lean_box_float(v___x_1512_);
v___x_1515_ = lean_box_float(v___x_1513_);
v___x_1516_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1516_, 0, v___x_1514_);
lean_ctor_set(v___x_1516_, 1, v___x_1515_);
v___x_1517_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1517_, 0, v_a_1510_);
lean_ctor_set(v___x_1517_, 1, v___x_1516_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__8(v_cls_1487_, v___x_1488_, v___x_1489_, v_opts_1492_, v___y_1509_, v___y_1507_, v___f_1490_, v___x_1517_, v___y_1493_, v___y_1494_, v___y_1495_, v___y_1496_, v___y_1497_, v___y_1498_, v___y_1499_, v___y_1500_, v___y_1501_, v___y_1502_, v___y_1503_, v___y_1504_);
}
v___jp_1520_:
{
lean_object* v___x_1525_; double v___x_1526_; double v___x_1527_; double v___x_1528_; double v___x_1529_; double v___x_1530_; lean_object* v___x_1531_; lean_object* v___x_1532_; lean_object* v___x_1533_; lean_object* v___x_1534_; 
v___x_1525_ = lean_io_mono_nanos_now();
v___x_1526_ = lean_float_of_nat(v___y_1523_);
lean_dec(v___y_1523_);
v___x_1527_ = lean_float_of_bits(4741671816366391296ULL);
v___x_1528_ = lean_float_div(v___x_1526_, v___x_1527_);
v___x_1529_ = lean_float_of_nat(v___x_1525_);
lean_dec(v___x_1525_);
v___x_1530_ = lean_float_div(v___x_1529_, v___x_1527_);
v___x_1531_ = lean_box_float(v___x_1528_);
v___x_1532_ = lean_box_float(v___x_1530_);
v___x_1533_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1533_, 0, v___x_1531_);
lean_ctor_set(v___x_1533_, 1, v___x_1532_);
v___x_1534_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1534_, 0, v_a_1524_);
lean_ctor_set(v___x_1534_, 1, v___x_1533_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__8(v_cls_1487_, v___x_1488_, v___x_1489_, v_opts_1492_, v___y_1522_, v___y_1521_, v___f_1490_, v___x_1534_, v___y_1493_, v___y_1494_, v___y_1495_, v___y_1496_, v___y_1497_, v___y_1498_, v___y_1499_, v___y_1500_, v___y_1501_, v___y_1502_, v___y_1503_, v___y_1504_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__5___boxed(lean_object** _args){
lean_object* v___f_1576_ = _args[0];
lean_object* v_cls_1577_ = _args[1];
lean_object* v___x_1578_ = _args[2];
lean_object* v___x_1579_ = _args[3];
lean_object* v___f_1580_ = _args[4];
lean_object* v___f_1581_ = _args[5];
lean_object* v_opts_1582_ = _args[6];
lean_object* v___y_1583_ = _args[7];
lean_object* v___y_1584_ = _args[8];
lean_object* v___y_1585_ = _args[9];
lean_object* v___y_1586_ = _args[10];
lean_object* v___y_1587_ = _args[11];
lean_object* v___y_1588_ = _args[12];
lean_object* v___y_1589_ = _args[13];
lean_object* v___y_1590_ = _args[14];
lean_object* v___y_1591_ = _args[15];
lean_object* v___y_1592_ = _args[16];
lean_object* v___y_1593_ = _args[17];
lean_object* v___y_1594_ = _args[18];
lean_object* v___y_1595_ = _args[19];
_start:
{
uint8_t v___x_628336__boxed_1596_; lean_object* v_res_1597_; 
v___x_628336__boxed_1596_ = lean_unbox(v___x_1578_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__5(v___f_1576_, v_cls_1577_, v___x_628336__boxed_1596_, v___x_1579_, v___f_1580_, v___f_1581_, v_opts_1582_, v___y_1583_, v___y_1584_, v___y_1585_, v___y_1586_, v___y_1587_, v___y_1588_, v___y_1589_, v___y_1590_, v___y_1591_, v___y_1592_, v___y_1593_, v___y_1594_);
v_res_1597_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1597_, 0, _res.v0);
}
lean_dec(v___y_1594_);
lean_dec_ref(v___y_1593_);
lean_dec(v___y_1592_);
lean_dec_ref(v___y_1591_);
lean_dec(v___y_1590_);
lean_dec_ref(v___y_1589_);
lean_dec(v___y_1588_);
lean_dec_ref(v___y_1587_);
lean_dec(v___y_1586_);
lean_dec(v___y_1585_);
lean_dec_ref(v___y_1584_);
lean_dec(v___y_1583_);
lean_dec_ref(v_opts_1582_);
return v_res_1597_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_init___at___00Std_Internal_Sat_AIG_toCNF_State_empty___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__0_spec__0(lean_object* v_aig_1598_){
_start:
{
lean_object* v_decls_1599_; lean_object* v___x_1600_; uint8_t v___x_1601_; lean_object* v___x_1602_; lean_object* v___x_1603_; 
v_decls_1599_ = lean_ctor_get(v_aig_1598_, 0);
v___x_1600_ = lean_array_get_size(v_decls_1599_);
v___x_1601_ = 0;
v___x_1602_ = lean_box(v___x_1601_);
v___x_1603_ = lean_mk_array(v___x_1600_, v___x_1602_);
return v___x_1603_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_init___at___00Std_Internal_Sat_AIG_toCNF_State_empty___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__0_spec__0___boxed(lean_object* v_aig_1604_){
_start:
{
lean_object* v_res_1605_; 
v_res_1605_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_init___at___00Std_Internal_Sat_AIG_toCNF_State_empty___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__0_spec__0(v_aig_1604_);
lean_dec_ref(v_aig_1604_);
return v_res_1605_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toCNF_State_empty___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__0(lean_object* v_aig_1608_){
_start:
{
lean_object* v___x_1609_; lean_object* v___x_1610_; lean_object* v___x_1611_; 
v___x_1609_ = ((lean_object*)(l_Std_Internal_Sat_AIG_toCNF_State_empty___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__0___closed__0));
v___x_1610_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_init___at___00Std_Internal_Sat_AIG_toCNF_State_empty___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__0_spec__0(v_aig_1608_);
v___x_1611_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1611_, 0, v___x_1609_);
lean_ctor_set(v___x_1611_, 1, v___x_1610_);
return v___x_1611_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toCNF_State_empty___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__0___boxed(lean_object* v_aig_1612_){
_start:
{
lean_object* v_res_1613_; 
v_res_1613_ = l_Std_Internal_Sat_AIG_toCNF_State_empty___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__0(v_aig_1612_);
lean_dec_ref(v_aig_1612_);
return v_res_1613_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__6(lean_object* v_aig_1616_, lean_object* v___x_1617_, lean_object* v_entry_1618_, lean_object* v_ref_1619_, lean_object* v_x_1620_){
_start:
{
lean_object* v___x_1621_; lean_object* v___x_1622_; lean_object* v_state_1623_; lean_object* v_cnf_1624_; lean_object* v___x_1626_; uint8_t v_isShared_1627_; uint8_t v_isSharedCheck_1644_; 
v___x_1621_ = lean_alloc_closure((void*)(l_Std_Tactic_BVDecide_instDecidableEqBVBit___boxed), 2, 0);
v___x_1622_ = l_Std_Internal_Sat_AIG_toCNF_State_empty___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__0(v_aig_1616_);
v_state_1623_ = l_Std_Internal_Sat_AIG_toCNF_x27___redArg(v___x_1617_, v___x_1621_, v_entry_1618_, v___x_1622_);
lean_dec_ref(v___x_1621_);
v_cnf_1624_ = lean_ctor_get(v_state_1623_, 0);
v_isSharedCheck_1644_ = !lean_is_exclusive(v_state_1623_);
if (v_isSharedCheck_1644_ == 0)
{
lean_object* v_unused_1645_; 
v_unused_1645_ = lean_ctor_get(v_state_1623_, 1);
lean_dec(v_unused_1645_);
v___x_1626_ = v_state_1623_;
v_isShared_1627_ = v_isSharedCheck_1644_;
goto v_resetjp_1625_;
}
else
{
lean_inc(v_cnf_1624_);
lean_dec(v_state_1623_);
v___x_1626_ = lean_box(0);
v_isShared_1627_ = v_isSharedCheck_1644_;
goto v_resetjp_1625_;
}
v_resetjp_1625_:
{
lean_object* v_gate_1628_; uint8_t v_invert_1629_; lean_object* v___x_1630_; lean_object* v___x_1631_; lean_object* v___y_1633_; uint8_t v___y_1634_; 
v_gate_1628_ = lean_ctor_get(v_ref_1619_, 0);
lean_inc(v_gate_1628_);
v_invert_1629_ = lean_ctor_get_uint8(v_ref_1619_, sizeof(void*)*1);
lean_dec_ref(v_ref_1619_);
v___x_1630_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__6___closed__0));
v___x_1631_ = l_ByteArray_empty;
if (v_invert_1629_ == 0)
{
lean_object* v___x_1640_; uint8_t v___x_1641_; 
v___x_1640_ = lean_array_push(v___x_1630_, v_gate_1628_);
v___x_1641_ = 1;
v___y_1633_ = v___x_1640_;
v___y_1634_ = v___x_1641_;
goto v___jp_1632_;
}
else
{
lean_object* v___x_1642_; uint8_t v___x_1643_; 
v___x_1642_ = lean_array_push(v___x_1630_, v_gate_1628_);
v___x_1643_ = 0;
v___y_1633_ = v___x_1642_;
v___y_1634_ = v___x_1643_;
goto v___jp_1632_;
}
v___jp_1632_:
{
lean_object* v___x_1635_; lean_object* v___x_1637_; 
v___x_1635_ = lean_byte_array_push(v___x_1631_, v___y_1634_);
if (v_isShared_1627_ == 0)
{
lean_ctor_set(v___x_1626_, 1, v___x_1635_);
lean_ctor_set(v___x_1626_, 0, v___y_1633_);
v___x_1637_ = v___x_1626_;
goto v_reusejp_1636_;
}
else
{
lean_object* v_reuseFailAlloc_1639_; 
v_reuseFailAlloc_1639_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1639_, 0, v___y_1633_);
lean_ctor_set(v_reuseFailAlloc_1639_, 1, v___x_1635_);
v___x_1637_ = v_reuseFailAlloc_1639_;
goto v_reusejp_1636_;
}
v_reusejp_1636_:
{
lean_object* v___x_1638_; 
v___x_1638_ = lean_array_push(v_cnf_1624_, v___x_1637_);
return v___x_1638_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__6___boxed(lean_object* v_aig_1646_, lean_object* v___x_1647_, lean_object* v_entry_1648_, lean_object* v_ref_1649_, lean_object* v_x_1650_){
_start:
{
lean_object* v_res_1651_; 
v_res_1651_ = l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__6(v_aig_1646_, v___x_1647_, v_entry_1648_, v_ref_1649_, v_x_1650_);
lean_dec_ref(v___x_1647_);
lean_dec_ref(v_aig_1646_);
return v_res_1651_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__7(lean_object* v___f_1652_, lean_object* v___y_1653_, lean_object* v___y_1654_, lean_object* v___y_1655_, lean_object* v___y_1656_, lean_object* v___y_1657_, lean_object* v___y_1658_, lean_object* v___y_1659_, lean_object* v___y_1660_, lean_object* v___y_1661_, lean_object* v___y_1662_, lean_object* v___y_1663_){
_start:
{
lean_object* v_ref_1665_; lean_object* v___y_1666_; uint8_t v___y_1667_; 
v_ref_1665_ = lean_ctor_get(v___y_1662_, 2);
{
struct lean_results_1 _res = l_IO_lazyPure___redArg(v___f_1652_);
v___y_1666_ = _res.v0;
v___y_1667_ = _res.v1;
}
if (v___y_1667_ == 0)
{
uint8_t v_tag_1668_; 
v_tag_1668_ = 0;
struct lean_results_1 _res = {v___y_1666_, v_tag_1668_};
return _res;
}
else
{
lean_object* v___x_1669_; lean_object* v___x_1670_; lean_object* v___x_1671_; lean_object* v___x_1672_; uint8_t v_tag_1673_; 
v___x_1669_ = lean_io_error_to_string(v___y_1666_);
v___x_1670_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1670_, 0, v___x_1669_);
v___x_1671_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1671_, 0, v___x_1670_);
lean_inc(v_ref_1665_);
v___x_1672_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1672_, 0, v_ref_1665_);
lean_ctor_set(v___x_1672_, 1, v___x_1671_);
v_tag_1673_ = 1;
struct lean_results_1 _res = {v___x_1672_, v_tag_1673_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__7___boxed(lean_object* v___f_1674_, lean_object* v___y_1675_, lean_object* v___y_1676_, lean_object* v___y_1677_, lean_object* v___y_1678_, lean_object* v___y_1679_, lean_object* v___y_1680_, lean_object* v___y_1681_, lean_object* v___y_1682_, lean_object* v___y_1683_, lean_object* v___y_1684_, lean_object* v___y_1685_, lean_object* v___y_1686_){
_start:
{
lean_object* v_res_1687_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__7(v___f_1674_, v___y_1675_, v___y_1676_, v___y_1677_, v___y_1678_, v___y_1679_, v___y_1680_, v___y_1681_, v___y_1682_, v___y_1683_, v___y_1684_, v___y_1685_);
v_res_1687_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1687_, 0, _res.v0);
}
lean_dec(v___y_1685_);
lean_dec_ref(v___y_1684_);
lean_dec(v___y_1683_);
lean_dec_ref(v___y_1682_);
lean_dec(v___y_1681_);
lean_dec_ref(v___y_1680_);
lean_dec(v___y_1679_);
lean_dec_ref(v___y_1678_);
lean_dec(v___y_1677_);
lean_dec(v___y_1676_);
lean_dec_ref(v___y_1675_);
return v_res_1687_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__12(lean_object* v_x_1693_, lean_object* v___y_1694_, lean_object* v___y_1695_, lean_object* v___y_1696_, lean_object* v___y_1697_, lean_object* v___y_1698_, lean_object* v___y_1699_, lean_object* v___y_1700_, lean_object* v___y_1701_, lean_object* v___y_1702_, lean_object* v___y_1703_, lean_object* v___y_1704_, lean_object* v___y_1705_){
_start:
{
lean_object* v___x_1707_; uint8_t v_tag_1708_; 
v___x_1707_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__12___closed__2));
v_tag_1708_ = 0;
struct lean_results_1 _res = {v___x_1707_, v_tag_1708_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__12___boxed(lean_object* v_x_1709_, lean_object* v___y_1710_, lean_object* v___y_1711_, lean_object* v___y_1712_, lean_object* v___y_1713_, lean_object* v___y_1714_, lean_object* v___y_1715_, lean_object* v___y_1716_, lean_object* v___y_1717_, lean_object* v___y_1718_, lean_object* v___y_1719_, lean_object* v___y_1720_, lean_object* v___y_1721_, lean_object* v___y_1722_){
_start:
{
lean_object* v_res_1723_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__12(v_x_1709_, v___y_1710_, v___y_1711_, v___y_1712_, v___y_1713_, v___y_1714_, v___y_1715_, v___y_1716_, v___y_1717_, v___y_1718_, v___y_1719_, v___y_1720_, v___y_1721_);
v_res_1723_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1723_, 0, _res.v0);
}
lean_dec(v___y_1721_);
lean_dec_ref(v___y_1720_);
lean_dec(v___y_1719_);
lean_dec_ref(v___y_1718_);
lean_dec(v___y_1717_);
lean_dec_ref(v___y_1716_);
lean_dec(v___y_1715_);
lean_dec_ref(v___y_1714_);
lean_dec(v___y_1713_);
lean_dec(v___y_1712_);
lean_dec_ref(v___y_1711_);
lean_dec(v___y_1710_);
lean_dec_ref(v_x_1709_);
return v_res_1723_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__8(lean_object* v_aig_1724_, lean_object* v___x_1725_, lean_object* v_a_1726_, lean_object* v_ref_1727_, lean_object* v_x_1728_){
_start:
{
lean_object* v___x_1729_; lean_object* v___x_1730_; lean_object* v_state_1731_; lean_object* v_cnf_1732_; lean_object* v___x_1734_; uint8_t v_isShared_1735_; uint8_t v_isSharedCheck_1752_; 
v___x_1729_ = lean_alloc_closure((void*)(l_Std_Tactic_BVDecide_instDecidableEqBVBit___boxed), 2, 0);
v___x_1730_ = l_Std_Internal_Sat_AIG_toCNF_State_empty___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__0(v_aig_1724_);
v_state_1731_ = l_Std_Internal_Sat_AIG_toCNF_x27___redArg(v___x_1725_, v___x_1729_, v_a_1726_, v___x_1730_);
lean_dec_ref(v___x_1729_);
v_cnf_1732_ = lean_ctor_get(v_state_1731_, 0);
v_isSharedCheck_1752_ = !lean_is_exclusive(v_state_1731_);
if (v_isSharedCheck_1752_ == 0)
{
lean_object* v_unused_1753_; 
v_unused_1753_ = lean_ctor_get(v_state_1731_, 1);
lean_dec(v_unused_1753_);
v___x_1734_ = v_state_1731_;
v_isShared_1735_ = v_isSharedCheck_1752_;
goto v_resetjp_1733_;
}
else
{
lean_inc(v_cnf_1732_);
lean_dec(v_state_1731_);
v___x_1734_ = lean_box(0);
v_isShared_1735_ = v_isSharedCheck_1752_;
goto v_resetjp_1733_;
}
v_resetjp_1733_:
{
lean_object* v_gate_1736_; uint8_t v_invert_1737_; lean_object* v___x_1738_; lean_object* v___x_1739_; lean_object* v___y_1741_; uint8_t v___y_1742_; 
v_gate_1736_ = lean_ctor_get(v_ref_1727_, 0);
lean_inc(v_gate_1736_);
v_invert_1737_ = lean_ctor_get_uint8(v_ref_1727_, sizeof(void*)*1);
lean_dec_ref(v_ref_1727_);
v___x_1738_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__6___closed__0));
v___x_1739_ = l_ByteArray_empty;
if (v_invert_1737_ == 0)
{
lean_object* v___x_1748_; uint8_t v___x_1749_; 
v___x_1748_ = lean_array_push(v___x_1738_, v_gate_1736_);
v___x_1749_ = 1;
v___y_1741_ = v___x_1748_;
v___y_1742_ = v___x_1749_;
goto v___jp_1740_;
}
else
{
lean_object* v___x_1750_; uint8_t v___x_1751_; 
v___x_1750_ = lean_array_push(v___x_1738_, v_gate_1736_);
v___x_1751_ = 0;
v___y_1741_ = v___x_1750_;
v___y_1742_ = v___x_1751_;
goto v___jp_1740_;
}
v___jp_1740_:
{
lean_object* v___x_1743_; lean_object* v___x_1745_; 
v___x_1743_ = lean_byte_array_push(v___x_1739_, v___y_1742_);
if (v_isShared_1735_ == 0)
{
lean_ctor_set(v___x_1734_, 1, v___x_1743_);
lean_ctor_set(v___x_1734_, 0, v___y_1741_);
v___x_1745_ = v___x_1734_;
goto v_reusejp_1744_;
}
else
{
lean_object* v_reuseFailAlloc_1747_; 
v_reuseFailAlloc_1747_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1747_, 0, v___y_1741_);
lean_ctor_set(v_reuseFailAlloc_1747_, 1, v___x_1743_);
v___x_1745_ = v_reuseFailAlloc_1747_;
goto v_reusejp_1744_;
}
v_reusejp_1744_:
{
lean_object* v___x_1746_; 
v___x_1746_ = lean_array_push(v_cnf_1732_, v___x_1745_);
return v___x_1746_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__8___boxed(lean_object* v_aig_1754_, lean_object* v___x_1755_, lean_object* v_a_1756_, lean_object* v_ref_1757_, lean_object* v_x_1758_){
_start:
{
lean_object* v_res_1759_; 
v_res_1759_ = l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__8(v_aig_1754_, v___x_1755_, v_a_1756_, v_ref_1757_, v_x_1758_);
lean_dec_ref(v___x_1755_);
lean_dec_ref(v_aig_1754_);
return v_res_1759_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__1_spec__2(lean_object* v_as_1760_, size_t v_i_1761_, size_t v_stop_1762_, lean_object* v_b_1763_){
_start:
{
lean_object* v___y_1765_; uint8_t v___x_1769_; 
v___x_1769_ = lean_usize_dec_eq(v_i_1761_, v_stop_1762_);
if (v___x_1769_ == 0)
{
lean_object* v___x_1770_; lean_object* v_snd_1771_; lean_object* v_fst_1772_; uint8_t v___x_1773_; 
v___x_1770_ = lean_array_uget_borrowed(v_as_1760_, v_i_1761_);
v_snd_1771_ = lean_ctor_get(v___x_1770_, 1);
lean_inc(v_snd_1771_);
v_fst_1772_ = lean_ctor_get(v_snd_1771_, 0);
v___x_1773_ = lean_unbox(v_fst_1772_);
if (v___x_1773_ == 0)
{
lean_object* v_fst_1774_; lean_object* v_snd_1775_; lean_object* v___x_1777_; uint8_t v_isShared_1778_; uint8_t v_isSharedCheck_1783_; 
v_fst_1774_ = lean_ctor_get(v___x_1770_, 0);
v_snd_1775_ = lean_ctor_get(v_snd_1771_, 1);
v_isSharedCheck_1783_ = !lean_is_exclusive(v_snd_1771_);
if (v_isSharedCheck_1783_ == 0)
{
lean_object* v_unused_1784_; 
v_unused_1784_ = lean_ctor_get(v_snd_1771_, 0);
lean_dec(v_unused_1784_);
v___x_1777_ = v_snd_1771_;
v_isShared_1778_ = v_isSharedCheck_1783_;
goto v_resetjp_1776_;
}
else
{
lean_inc(v_snd_1775_);
lean_dec(v_snd_1771_);
v___x_1777_ = lean_box(0);
v_isShared_1778_ = v_isSharedCheck_1783_;
goto v_resetjp_1776_;
}
v_resetjp_1776_:
{
lean_object* v___x_1780_; 
lean_inc(v_fst_1774_);
if (v_isShared_1778_ == 0)
{
lean_ctor_set(v___x_1777_, 0, v_fst_1774_);
v___x_1780_ = v___x_1777_;
goto v_reusejp_1779_;
}
else
{
lean_object* v_reuseFailAlloc_1782_; 
v_reuseFailAlloc_1782_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1782_, 0, v_fst_1774_);
lean_ctor_set(v_reuseFailAlloc_1782_, 1, v_snd_1775_);
v___x_1780_ = v_reuseFailAlloc_1782_;
goto v_reusejp_1779_;
}
v_reusejp_1779_:
{
lean_object* v___x_1781_; 
v___x_1781_ = lean_array_push(v_b_1763_, v___x_1780_);
v___y_1765_ = v___x_1781_;
goto v___jp_1764_;
}
}
}
else
{
lean_dec(v_snd_1771_);
v___y_1765_ = v_b_1763_;
goto v___jp_1764_;
}
}
else
{
return v_b_1763_;
}
v___jp_1764_:
{
size_t v___x_1766_; size_t v___x_1767_; 
v___x_1766_ = ((size_t)1ULL);
v___x_1767_ = lean_usize_add(v_i_1761_, v___x_1766_);
v_i_1761_ = v___x_1767_;
v_b_1763_ = v___y_1765_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__1_spec__2___boxed(lean_object* v_as_1785_, lean_object* v_i_1786_, lean_object* v_stop_1787_, lean_object* v_b_1788_){
_start:
{
size_t v_i_boxed_1789_; size_t v_stop_boxed_1790_; lean_object* v_res_1791_; 
v_i_boxed_1789_ = lean_unbox_usize(v_i_1786_);
lean_dec(v_i_1786_);
v_stop_boxed_1790_ = lean_unbox_usize(v_stop_1787_);
lean_dec(v_stop_1787_);
v_res_1791_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__1_spec__2(v_as_1785_, v_i_boxed_1789_, v_stop_boxed_1790_, v_b_1788_);
lean_dec_ref(v_as_1785_);
return v_res_1791_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__1(lean_object* v_as_1794_, lean_object* v_start_1795_, lean_object* v_stop_1796_){
_start:
{
lean_object* v___x_1797_; uint8_t v___x_1798_; 
v___x_1797_ = ((lean_object*)(l_Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__1___closed__0));
v___x_1798_ = lean_nat_dec_lt(v_start_1795_, v_stop_1796_);
if (v___x_1798_ == 0)
{
return v___x_1797_;
}
else
{
lean_object* v___x_1799_; uint8_t v___x_1800_; 
v___x_1799_ = lean_array_get_size(v_as_1794_);
v___x_1800_ = lean_nat_dec_le(v_stop_1796_, v___x_1799_);
if (v___x_1800_ == 0)
{
uint8_t v___x_1801_; 
v___x_1801_ = lean_nat_dec_lt(v_start_1795_, v___x_1799_);
if (v___x_1801_ == 0)
{
return v___x_1797_;
}
else
{
size_t v___x_1802_; size_t v___x_1803_; lean_object* v___x_1804_; 
v___x_1802_ = lean_usize_of_nat(v_start_1795_);
v___x_1803_ = lean_usize_of_nat(v___x_1799_);
v___x_1804_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__1_spec__2(v_as_1794_, v___x_1802_, v___x_1803_, v___x_1797_);
return v___x_1804_;
}
}
else
{
size_t v___x_1805_; size_t v___x_1806_; lean_object* v___x_1807_; 
v___x_1805_ = lean_usize_of_nat(v_start_1795_);
v___x_1806_ = lean_usize_of_nat(v_stop_1796_);
v___x_1807_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__1_spec__2(v_as_1794_, v___x_1805_, v___x_1806_, v___x_1797_);
return v___x_1807_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__1___boxed(lean_object* v_as_1808_, lean_object* v_start_1809_, lean_object* v_stop_1810_){
_start:
{
lean_object* v_res_1811_; 
v_res_1811_ = l_Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__1(v_as_1808_, v_start_1809_, v_stop_1810_);
lean_dec(v_stop_1810_);
lean_dec(v_start_1809_);
lean_dec_ref(v_as_1808_);
return v_res_1811_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__6_spec__12(lean_object* v_e_1812_){
_start:
{
if (lean_ptr_tag(v_e_1812_) == 0)
{
uint8_t v___x_1813_; 
v___x_1813_ = 2;
return v___x_1813_;
}
else
{
uint8_t v___x_1814_; 
v___x_1814_ = 0;
return v___x_1814_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__6_spec__12___boxed(lean_object* v_e_1815_){
_start:
{
uint8_t v_res_1816_; lean_object* v_r_1817_; 
v_res_1816_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__6_spec__12(v_e_1815_);
lean_dec_ref(v_e_1815_);
v_r_1817_ = lean_box(v_res_1816_);
return v_r_1817_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__6(lean_object* v_cls_1818_, uint8_t v_collapsed_1819_, lean_object* v_tag_1820_, lean_object* v_opts_1821_, uint8_t v_clsEnabled_1822_, lean_object* v_oldTraces_1823_, lean_object* v_msg_1824_, lean_object* v_resStartStop_1825_, lean_object* v___y_1826_, lean_object* v___y_1827_, lean_object* v___y_1828_, lean_object* v___y_1829_, lean_object* v___y_1830_, lean_object* v___y_1831_, lean_object* v___y_1832_, lean_object* v___y_1833_, lean_object* v___y_1834_, lean_object* v___y_1835_, lean_object* v___y_1836_, lean_object* v___y_1837_){
_start:
{
lean_object* v_fst_1839_; lean_object* v_snd_1840_; lean_object* v___y_1842_; lean_object* v___y_1843_; lean_object* v_data_1844_; lean_object* v_fst_1850_; lean_object* v_snd_1851_; lean_object* v___x_1852_; uint8_t v___x_1853_; lean_object* v___y_1855_; lean_object* v_a_1856_; uint8_t v___y_1871_; double v___y_1904_; 
v_fst_1839_ = lean_ctor_get(v_resStartStop_1825_, 0);
lean_inc(v_fst_1839_);
v_snd_1840_ = lean_ctor_get(v_resStartStop_1825_, 1);
lean_inc(v_snd_1840_);
lean_dec_ref(v_resStartStop_1825_);
v_fst_1850_ = lean_ctor_get(v_snd_1840_, 0);
lean_inc(v_fst_1850_);
v_snd_1851_ = lean_ctor_get(v_snd_1840_, 1);
lean_inc(v_snd_1851_);
lean_dec(v_snd_1840_);
v___x_1852_ = l_Lean_trace_profiler;
v___x_1853_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__1(v_opts_1821_, v___x_1852_);
if (v___x_1853_ == 0)
{
v___y_1871_ = v___x_1853_;
goto v___jp_1870_;
}
else
{
lean_object* v___x_1909_; uint8_t v___x_1910_; 
v___x_1909_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1910_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__1(v_opts_1821_, v___x_1909_);
if (v___x_1910_ == 0)
{
lean_object* v___x_1911_; lean_object* v___x_1912_; double v___x_1913_; double v___x_1914_; double v___x_1915_; 
v___x_1911_ = l_Lean_trace_profiler_threshold;
v___x_1912_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl_spec__0(v_opts_1821_, v___x_1911_);
v___x_1913_ = lean_float_of_nat(v___x_1912_);
lean_dec(v___x_1912_);
v___x_1914_ = lean_float_of_bits(4652007308841189376ULL);
v___x_1915_ = lean_float_div(v___x_1913_, v___x_1914_);
v___y_1904_ = v___x_1915_;
goto v___jp_1903_;
}
else
{
lean_object* v___x_1916_; lean_object* v___x_1917_; double v___x_1918_; 
v___x_1916_ = l_Lean_trace_profiler_threshold;
v___x_1917_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl_spec__0(v_opts_1821_, v___x_1916_);
v___x_1918_ = lean_float_of_nat(v___x_1917_);
lean_dec(v___x_1917_);
v___y_1904_ = v___x_1918_;
goto v___jp_1903_;
}
}
v___jp_1841_:
{
lean_object* v___y_1845_; uint8_t v___y_1846_; 
lean_inc(v___y_1843_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__5_spec__8___redArg(v_oldTraces_1823_, v_data_1844_, v___y_1843_, v___y_1842_, v___y_1834_, v___y_1835_, v___y_1836_, v___y_1837_);
v___y_1845_ = _res.v0;
v___y_1846_ = _res.v1;
}
if (v___y_1846_ == 0)
{
lean_object* v___y_1847_; uint8_t v___y_1848_; 
lean_dec(v___y_1845_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__5_spec__9___redArg(v_fst_1839_);
v___y_1847_ = _res.v0;
v___y_1848_ = _res.v1;
}
lean_dec(v_fst_1839_);
struct lean_results_1 _res = {v___y_1847_, v___y_1848_};
return _res;
}
else
{
uint8_t v_tag_1849_; 
lean_dec(v_fst_1839_);
v_tag_1849_ = 1;
struct lean_results_1 _res = {v___y_1845_, v_tag_1849_};
return _res;
}
}
v___jp_1854_:
{
uint8_t v_result_1857_; lean_object* v___x_1858_; lean_object* v___x_1859_; double v___x_1860_; lean_object* v_data_1861_; 
v_result_1857_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__6_spec__12(v_fst_1839_);
v___x_1858_ = lean_box(v_result_1857_);
v___x_1859_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1859_, 0, v___x_1858_);
v___x_1860_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_1820_);
lean_inc_ref(v___x_1859_);
lean_inc(v_cls_1818_);
v_data_1861_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_1861_, 0, v_cls_1818_);
lean_ctor_set(v_data_1861_, 1, v___x_1859_);
lean_ctor_set(v_data_1861_, 2, v_tag_1820_);
lean_ctor_set_float(v_data_1861_, sizeof(void*)*3, v___x_1860_);
lean_ctor_set_float(v_data_1861_, sizeof(void*)*3 + 8, v___x_1860_);
lean_ctor_set_uint8(v_data_1861_, sizeof(void*)*3 + 16, v_collapsed_1819_);
if (v___x_1853_ == 0)
{
lean_dec_ref_known(v___x_1859_, 1);
lean_dec(v_snd_1851_);
lean_dec(v_fst_1850_);
lean_dec_ref(v_tag_1820_);
lean_dec(v_cls_1818_);
v___y_1842_ = v_a_1856_;
v___y_1843_ = v___y_1855_;
v_data_1844_ = v_data_1861_;
goto v___jp_1841_;
}
else
{
lean_object* v_data_1862_; double v___x_1863_; double v___x_1864_; 
lean_dec_ref_known(v_data_1861_, 3);
v_data_1862_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_1862_, 0, v_cls_1818_);
lean_ctor_set(v_data_1862_, 1, v___x_1859_);
lean_ctor_set(v_data_1862_, 2, v_tag_1820_);
v___x_1863_ = lean_unbox_float(v_fst_1850_);
lean_dec(v_fst_1850_);
lean_ctor_set_float(v_data_1862_, sizeof(void*)*3, v___x_1863_);
v___x_1864_ = lean_unbox_float(v_snd_1851_);
lean_dec(v_snd_1851_);
lean_ctor_set_float(v_data_1862_, sizeof(void*)*3 + 8, v___x_1864_);
lean_ctor_set_uint8(v_data_1862_, sizeof(void*)*3 + 16, v_collapsed_1819_);
v___y_1842_ = v_a_1856_;
v___y_1843_ = v___y_1855_;
v_data_1844_ = v_data_1862_;
goto v___jp_1841_;
}
}
v___jp_1865_:
{
lean_object* v_ref_1866_; lean_object* v___x_1867_; 
v_ref_1866_ = lean_ctor_get(v___y_1836_, 2);
lean_inc(v___y_1837_);
lean_inc_ref(v___y_1836_);
lean_inc(v___y_1835_);
lean_inc_ref(v___y_1834_);
lean_inc(v___y_1833_);
lean_inc_ref(v___y_1832_);
lean_inc(v___y_1831_);
lean_inc_ref(v___y_1830_);
lean_inc(v___y_1829_);
lean_inc(v___y_1828_);
lean_inc_ref(v___y_1827_);
lean_inc(v___y_1826_);
lean_inc(v_fst_1839_);
v___x_1867_ = lean_apply_14(v_msg_1824_, v_fst_1839_, v___y_1826_, v___y_1827_, v___y_1828_, v___y_1829_, v___y_1830_, v___y_1831_, v___y_1832_, v___y_1833_, v___y_1834_, v___y_1835_, v___y_1836_, v___y_1837_, lean_box(0));
if (lean_ptr_tag(v___x_1867_) == 0)
{
lean_object* v_a_1868_; 
v_a_1868_ = lean_ctor_get(v___x_1867_, 0);
lean_inc(v_a_1868_);
lean_dec_ref_known(v___x_1867_, 1);
v___y_1855_ = v_ref_1866_;
v_a_1856_ = v_a_1868_;
goto v___jp_1854_;
}
else
{
lean_object* v___x_1869_; 
lean_dec_ref_known(v___x_1867_, 1);
v___x_1869_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__4___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__4___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__4___closed__1);
v___y_1855_ = v_ref_1866_;
v_a_1856_ = v___x_1869_;
goto v___jp_1854_;
}
}
v___jp_1870_:
{
if (v_clsEnabled_1822_ == 0)
{
if (v___y_1871_ == 0)
{
lean_object* v___x_1872_; lean_object* v_traceState_1873_; lean_object* v_env_1874_; lean_object* v_nextMacroScope_1875_; lean_object* v_ngen_1876_; lean_object* v_auxDeclNGen_1877_; lean_object* v_cache_1878_; lean_object* v_recordedDeps_1879_; lean_object* v_messages_1880_; lean_object* v_infoState_1881_; lean_object* v_snapshotTasks_1882_; lean_object* v___x_1884_; uint8_t v_isShared_1885_; uint8_t v_isSharedCheck_1902_; 
lean_dec(v_snd_1851_);
lean_dec(v_fst_1850_);
lean_dec_ref(v_msg_1824_);
lean_dec_ref(v_tag_1820_);
lean_dec(v_cls_1818_);
v___x_1872_ = lean_st_ref_take(v___y_1837_);
v_traceState_1873_ = lean_ctor_get(v___x_1872_, 4);
v_env_1874_ = lean_ctor_get(v___x_1872_, 0);
v_nextMacroScope_1875_ = lean_ctor_get(v___x_1872_, 1);
v_ngen_1876_ = lean_ctor_get(v___x_1872_, 2);
v_auxDeclNGen_1877_ = lean_ctor_get(v___x_1872_, 3);
v_cache_1878_ = lean_ctor_get(v___x_1872_, 5);
v_recordedDeps_1879_ = lean_ctor_get(v___x_1872_, 6);
v_messages_1880_ = lean_ctor_get(v___x_1872_, 7);
v_infoState_1881_ = lean_ctor_get(v___x_1872_, 8);
v_snapshotTasks_1882_ = lean_ctor_get(v___x_1872_, 9);
v_isSharedCheck_1902_ = !lean_is_exclusive(v___x_1872_);
if (v_isSharedCheck_1902_ == 0)
{
v___x_1884_ = v___x_1872_;
v_isShared_1885_ = v_isSharedCheck_1902_;
goto v_resetjp_1883_;
}
else
{
lean_inc(v_snapshotTasks_1882_);
lean_inc(v_infoState_1881_);
lean_inc(v_messages_1880_);
lean_inc(v_recordedDeps_1879_);
lean_inc(v_cache_1878_);
lean_inc(v_traceState_1873_);
lean_inc(v_auxDeclNGen_1877_);
lean_inc(v_ngen_1876_);
lean_inc(v_nextMacroScope_1875_);
lean_inc(v_env_1874_);
lean_dec(v___x_1872_);
v___x_1884_ = lean_box(0);
v_isShared_1885_ = v_isSharedCheck_1902_;
goto v_resetjp_1883_;
}
v_resetjp_1883_:
{
uint64_t v_tid_1886_; lean_object* v_traces_1887_; lean_object* v___x_1889_; uint8_t v_isShared_1890_; uint8_t v_isSharedCheck_1901_; 
v_tid_1886_ = lean_ctor_get_uint64(v_traceState_1873_, sizeof(void*)*1);
v_traces_1887_ = lean_ctor_get(v_traceState_1873_, 0);
v_isSharedCheck_1901_ = !lean_is_exclusive(v_traceState_1873_);
if (v_isSharedCheck_1901_ == 0)
{
v___x_1889_ = v_traceState_1873_;
v_isShared_1890_ = v_isSharedCheck_1901_;
goto v_resetjp_1888_;
}
else
{
lean_inc(v_traces_1887_);
lean_dec(v_traceState_1873_);
v___x_1889_ = lean_box(0);
v_isShared_1890_ = v_isSharedCheck_1901_;
goto v_resetjp_1888_;
}
v_resetjp_1888_:
{
lean_object* v___x_1891_; lean_object* v___x_1893_; 
v___x_1891_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_1823_, v_traces_1887_);
lean_dec_ref(v_traces_1887_);
if (v_isShared_1890_ == 0)
{
lean_ctor_set(v___x_1889_, 0, v___x_1891_);
v___x_1893_ = v___x_1889_;
goto v_reusejp_1892_;
}
else
{
lean_object* v_reuseFailAlloc_1900_; 
v_reuseFailAlloc_1900_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1900_, 0, v___x_1891_);
lean_ctor_set_uint64(v_reuseFailAlloc_1900_, sizeof(void*)*1, v_tid_1886_);
v___x_1893_ = v_reuseFailAlloc_1900_;
goto v_reusejp_1892_;
}
v_reusejp_1892_:
{
lean_object* v___x_1895_; 
if (v_isShared_1885_ == 0)
{
lean_ctor_set(v___x_1884_, 4, v___x_1893_);
v___x_1895_ = v___x_1884_;
goto v_reusejp_1894_;
}
else
{
lean_object* v_reuseFailAlloc_1899_; 
v_reuseFailAlloc_1899_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1899_, 0, v_env_1874_);
lean_ctor_set(v_reuseFailAlloc_1899_, 1, v_nextMacroScope_1875_);
lean_ctor_set(v_reuseFailAlloc_1899_, 2, v_ngen_1876_);
lean_ctor_set(v_reuseFailAlloc_1899_, 3, v_auxDeclNGen_1877_);
lean_ctor_set(v_reuseFailAlloc_1899_, 4, v___x_1893_);
lean_ctor_set(v_reuseFailAlloc_1899_, 5, v_cache_1878_);
lean_ctor_set(v_reuseFailAlloc_1899_, 6, v_recordedDeps_1879_);
lean_ctor_set(v_reuseFailAlloc_1899_, 7, v_messages_1880_);
lean_ctor_set(v_reuseFailAlloc_1899_, 8, v_infoState_1881_);
lean_ctor_set(v_reuseFailAlloc_1899_, 9, v_snapshotTasks_1882_);
v___x_1895_ = v_reuseFailAlloc_1899_;
goto v_reusejp_1894_;
}
v_reusejp_1894_:
{
lean_object* v___x_1896_; lean_object* v___y_1897_; uint8_t v___y_1898_; 
v___x_1896_ = lean_st_ref_put(v___y_1837_, v___x_1895_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__5_spec__9___redArg(v_fst_1839_);
v___y_1897_ = _res.v0;
v___y_1898_ = _res.v1;
}
lean_dec(v_fst_1839_);
struct lean_results_1 _res = {v___y_1897_, v___y_1898_};
return _res;
}
}
}
}
}
else
{
goto v___jp_1865_;
}
}
else
{
goto v___jp_1865_;
}
}
v___jp_1903_:
{
double v___x_1905_; double v___x_1906_; double v___x_1907_; uint8_t v___x_1908_; 
v___x_1905_ = lean_unbox_float(v_snd_1851_);
v___x_1906_ = lean_unbox_float(v_fst_1850_);
v___x_1907_ = lean_float_sub(v___x_1905_, v___x_1906_);
v___x_1908_ = lean_float_decLt(v___y_1904_, v___x_1907_);
v___y_1871_ = v___x_1908_;
goto v___jp_1870_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__6___boxed(lean_object** _args){
lean_object* v_cls_1919_ = _args[0];
lean_object* v_collapsed_1920_ = _args[1];
lean_object* v_tag_1921_ = _args[2];
lean_object* v_opts_1922_ = _args[3];
lean_object* v_clsEnabled_1923_ = _args[4];
lean_object* v_oldTraces_1924_ = _args[5];
lean_object* v_msg_1925_ = _args[6];
lean_object* v_resStartStop_1926_ = _args[7];
lean_object* v___y_1927_ = _args[8];
lean_object* v___y_1928_ = _args[9];
lean_object* v___y_1929_ = _args[10];
lean_object* v___y_1930_ = _args[11];
lean_object* v___y_1931_ = _args[12];
lean_object* v___y_1932_ = _args[13];
lean_object* v___y_1933_ = _args[14];
lean_object* v___y_1934_ = _args[15];
lean_object* v___y_1935_ = _args[16];
lean_object* v___y_1936_ = _args[17];
lean_object* v___y_1937_ = _args[18];
lean_object* v___y_1938_ = _args[19];
lean_object* v___y_1939_ = _args[20];
_start:
{
uint8_t v_collapsed_boxed_1940_; uint8_t v_clsEnabled_boxed_1941_; lean_object* v_res_1942_; 
v_collapsed_boxed_1940_ = lean_unbox(v_collapsed_1920_);
v_clsEnabled_boxed_1941_ = lean_unbox(v_clsEnabled_1923_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__6(v_cls_1919_, v_collapsed_boxed_1940_, v_tag_1921_, v_opts_1922_, v_clsEnabled_boxed_1941_, v_oldTraces_1924_, v_msg_1925_, v_resStartStop_1926_, v___y_1927_, v___y_1928_, v___y_1929_, v___y_1930_, v___y_1931_, v___y_1932_, v___y_1933_, v___y_1934_, v___y_1935_, v___y_1936_, v___y_1937_, v___y_1938_);
v_res_1942_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1942_, 0, _res.v0);
}
lean_dec(v___y_1938_);
lean_dec_ref(v___y_1937_);
lean_dec(v___y_1936_);
lean_dec_ref(v___y_1935_);
lean_dec(v___y_1934_);
lean_dec_ref(v___y_1933_);
lean_dec(v___y_1932_);
lean_dec_ref(v___y_1931_);
lean_dec(v___y_1930_);
lean_dec(v___y_1929_);
lean_dec_ref(v___y_1928_);
lean_dec(v___y_1927_);
lean_dec_ref(v_opts_1922_);
return v_res_1942_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__17_spec__24___redArg(lean_object* v_a_1943_, lean_object* v_x_1944_){
_start:
{
if (!lean_is_scalar(v_x_1944_))
{
lean_object* v_key_1946_; lean_object* v_tail_1947_; uint8_t v___x_1948_; 
v_key_1946_ = lean_ctor_get(v_x_1944_, 0);
v_tail_1947_ = lean_ctor_get(v_x_1944_, 2);
v___x_1948_ = lean_nat_dec_eq(v_key_1946_, v_a_1943_);
if (v___x_1948_ == 0)
{
v_x_1944_ = v_tail_1947_;
goto _start;
}
else
{
return v___x_1948_;
}
}
else
{
uint8_t v___x_1945_; 
v___x_1945_ = 0;
return v___x_1945_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__17_spec__24___redArg___boxed(lean_object* v_a_1950_, lean_object* v_x_1951_){
_start:
{
uint8_t v_res_1952_; lean_object* v_r_1953_; 
v_res_1952_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__17_spec__24___redArg(v_a_1950_, v_x_1951_);
lean_dec(v_x_1951_);
lean_dec(v_a_1950_);
v_r_1953_ = lean_box(v_res_1952_);
return v_r_1953_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__17___redArg(lean_object* v___x_1954_, lean_object* v_m_1955_, lean_object* v_a_1956_){
_start:
{
lean_object* v_buckets_1957_; lean_object* v___x_1958_; uint64_t v___x_1959_; uint64_t v___x_1960_; uint64_t v___x_1961_; uint64_t v_fold_1962_; uint64_t v___x_1963_; uint64_t v___x_1964_; uint64_t v___x_1965_; size_t v___x_1966_; size_t v___x_1967_; size_t v___x_1968_; size_t v___x_1969_; size_t v___x_1970_; lean_object* v___x_1971_; uint8_t v___x_1972_; 
v_buckets_1957_ = lean_ctor_get(v_m_1955_, 1);
v___x_1958_ = lean_array_get_size(v_buckets_1957_);
v___x_1959_ = lean_uint64_of_nat(v_a_1956_);
v___x_1960_ = 32ULL;
v___x_1961_ = lean_uint64_shift_right(v___x_1959_, v___x_1960_);
v_fold_1962_ = lean_uint64_xor(v___x_1959_, v___x_1961_);
v___x_1963_ = 16ULL;
v___x_1964_ = lean_uint64_shift_right(v_fold_1962_, v___x_1963_);
v___x_1965_ = lean_uint64_xor(v_fold_1962_, v___x_1964_);
v___x_1966_ = lean_uint64_to_usize(v___x_1965_);
v___x_1967_ = lean_usize_of_nat(v___x_1958_);
v___x_1968_ = ((size_t)1ULL);
v___x_1969_ = lean_usize_sub(v___x_1967_, v___x_1968_);
v___x_1970_ = lean_usize_land(v___x_1966_, v___x_1969_);
v___x_1971_ = lean_array_uget_borrowed(v_buckets_1957_, v___x_1970_);
v___x_1972_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__17_spec__24___redArg(v_a_1956_, v___x_1971_);
return v___x_1972_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__17___redArg___boxed(lean_object* v___x_1973_, lean_object* v_m_1974_, lean_object* v_a_1975_){
_start:
{
uint8_t v_res_1976_; lean_object* v_r_1977_; 
v_res_1976_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__17___redArg(v___x_1973_, v_m_1974_, v_a_1975_);
lean_dec(v_a_1975_);
lean_dec_ref(v_m_1974_);
lean_dec(v___x_1973_);
v_r_1977_ = lean_box(v_res_1976_);
return v_r_1977_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__18_spec__26_spec__30_spec__31___redArg(lean_object* v_x_1978_, lean_object* v_x_1979_){
_start:
{
if (!lean_is_scalar(v_x_1979_))
{
lean_object* v_key_1980_; lean_object* v_value_1981_; lean_object* v_tail_1982_; lean_object* v___x_1984_; uint8_t v_isShared_1985_; uint8_t v_isSharedCheck_2005_; 
v_key_1980_ = lean_ctor_get(v_x_1979_, 0);
v_value_1981_ = lean_ctor_get(v_x_1979_, 1);
v_tail_1982_ = lean_ctor_get(v_x_1979_, 2);
v_isSharedCheck_2005_ = !lean_is_exclusive(v_x_1979_);
if (v_isSharedCheck_2005_ == 0)
{
v___x_1984_ = v_x_1979_;
v_isShared_1985_ = v_isSharedCheck_2005_;
goto v_resetjp_1983_;
}
else
{
lean_inc(v_tail_1982_);
lean_inc(v_value_1981_);
lean_inc(v_key_1980_);
lean_dec(v_x_1979_);
v___x_1984_ = lean_box(0);
v_isShared_1985_ = v_isSharedCheck_2005_;
goto v_resetjp_1983_;
}
v_resetjp_1983_:
{
lean_object* v___x_1986_; uint64_t v___x_1987_; uint64_t v___x_1988_; uint64_t v___x_1989_; uint64_t v_fold_1990_; uint64_t v___x_1991_; uint64_t v___x_1992_; uint64_t v___x_1993_; size_t v___x_1994_; size_t v___x_1995_; size_t v___x_1996_; size_t v___x_1997_; size_t v___x_1998_; lean_object* v___x_1999_; lean_object* v___x_2001_; 
v___x_1986_ = lean_array_get_size(v_x_1978_);
v___x_1987_ = lean_uint64_of_nat(v_key_1980_);
v___x_1988_ = 32ULL;
v___x_1989_ = lean_uint64_shift_right(v___x_1987_, v___x_1988_);
v_fold_1990_ = lean_uint64_xor(v___x_1987_, v___x_1989_);
v___x_1991_ = 16ULL;
v___x_1992_ = lean_uint64_shift_right(v_fold_1990_, v___x_1991_);
v___x_1993_ = lean_uint64_xor(v_fold_1990_, v___x_1992_);
v___x_1994_ = lean_uint64_to_usize(v___x_1993_);
v___x_1995_ = lean_usize_of_nat(v___x_1986_);
v___x_1996_ = ((size_t)1ULL);
v___x_1997_ = lean_usize_sub(v___x_1995_, v___x_1996_);
v___x_1998_ = lean_usize_land(v___x_1994_, v___x_1997_);
v___x_1999_ = lean_array_uget_borrowed(v_x_1978_, v___x_1998_);
lean_inc(v___x_1999_);
if (v_isShared_1985_ == 0)
{
lean_ctor_set(v___x_1984_, 2, v___x_1999_);
v___x_2001_ = v___x_1984_;
goto v_reusejp_2000_;
}
else
{
lean_object* v_reuseFailAlloc_2004_; 
v_reuseFailAlloc_2004_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2004_, 0, v_key_1980_);
lean_ctor_set(v_reuseFailAlloc_2004_, 1, v_value_1981_);
lean_ctor_set(v_reuseFailAlloc_2004_, 2, v___x_1999_);
v___x_2001_ = v_reuseFailAlloc_2004_;
goto v_reusejp_2000_;
}
v_reusejp_2000_:
{
lean_object* v___x_2002_; 
v___x_2002_ = lean_array_uset(v_x_1978_, v___x_1998_, v___x_2001_);
v_x_1978_ = v___x_2002_;
v_x_1979_ = v_tail_1982_;
goto _start;
}
}
}
else
{
return v_x_1978_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__18_spec__26_spec__30___redArg(lean_object* v_i_2006_, lean_object* v_source_2007_, lean_object* v_target_2008_){
_start:
{
lean_object* v___x_2009_; uint8_t v___x_2010_; 
v___x_2009_ = lean_array_get_size(v_source_2007_);
v___x_2010_ = lean_nat_dec_lt(v_i_2006_, v___x_2009_);
if (v___x_2010_ == 0)
{
lean_dec_ref(v_source_2007_);
lean_dec(v_i_2006_);
return v_target_2008_;
}
else
{
lean_object* v_xs_2011_; lean_object* v_es_2012_; lean_object* v___x_2013_; lean_object* v_source_2014_; lean_object* v_target_2015_; lean_object* v___x_2016_; lean_object* v___x_2017_; 
v_xs_2011_ = lean_ensure_exclusive_array(v_source_2007_);
v_es_2012_ = lean_array_fget_borrowed(v_xs_2011_, v_i_2006_);
v___x_2013_ = lean_box(0);
v_source_2014_ = lean_array_fset_exclusive_no_dec(v_xs_2011_, v_i_2006_, v___x_2013_);
v_target_2015_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__18_spec__26_spec__30_spec__31___redArg(v_target_2008_, v_es_2012_);
v___x_2016_ = lean_unsigned_to_nat(1u);
v___x_2017_ = lean_nat_add(v_i_2006_, v___x_2016_);
lean_dec(v_i_2006_);
v_i_2006_ = v___x_2017_;
v_source_2007_ = v_source_2014_;
v_target_2008_ = v_target_2015_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__18_spec__26___redArg(lean_object* v___x_2019_, lean_object* v_data_2020_){
_start:
{
lean_object* v___x_2021_; lean_object* v___x_2022_; lean_object* v_nbuckets_2023_; lean_object* v___x_2024_; lean_object* v___x_2025_; lean_object* v___x_2026_; lean_object* v___x_2027_; lean_object* v___x_2028_; 
v___x_2021_ = lean_array_get_size(v_data_2020_);
v___x_2022_ = lean_unsigned_to_nat(2u);
v_nbuckets_2023_ = lean_nat_mul(v___x_2021_, v___x_2022_);
v___x_2024_ = lean_unsigned_to_nat(0u);
v___x_2025_ = lean_box(0);
v___x_2026_ = lean_mk_array(v_nbuckets_2023_, v___x_2025_);
v___x_2027_ = lean_array_propagate_mark(v_data_2020_, v___x_2026_);
v___x_2028_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__18_spec__26_spec__30___redArg(v___x_2024_, v_data_2020_, v___x_2027_);
return v___x_2028_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__18_spec__26___redArg___boxed(lean_object* v___x_2029_, lean_object* v_data_2030_){
_start:
{
lean_object* v_res_2031_; 
v_res_2031_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__18_spec__26___redArg(v___x_2029_, v_data_2030_);
lean_dec(v___x_2029_);
return v_res_2031_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__18___redArg(lean_object* v___x_2032_, lean_object* v_m_2033_, lean_object* v_a_2034_, lean_object* v_b_2035_){
_start:
{
lean_object* v_size_2036_; lean_object* v_buckets_2037_; lean_object* v___x_2038_; uint64_t v___x_2039_; uint64_t v___x_2040_; uint64_t v___x_2041_; uint64_t v_fold_2042_; uint64_t v___x_2043_; uint64_t v___x_2044_; uint64_t v___x_2045_; size_t v___x_2046_; size_t v___x_2047_; size_t v___x_2048_; size_t v___x_2049_; size_t v___x_2050_; lean_object* v_bkt_2051_; uint8_t v___x_2052_; 
v_size_2036_ = lean_ctor_get(v_m_2033_, 0);
v_buckets_2037_ = lean_ctor_get(v_m_2033_, 1);
v___x_2038_ = lean_array_get_size(v_buckets_2037_);
v___x_2039_ = lean_uint64_of_nat(v_a_2034_);
v___x_2040_ = 32ULL;
v___x_2041_ = lean_uint64_shift_right(v___x_2039_, v___x_2040_);
v_fold_2042_ = lean_uint64_xor(v___x_2039_, v___x_2041_);
v___x_2043_ = 16ULL;
v___x_2044_ = lean_uint64_shift_right(v_fold_2042_, v___x_2043_);
v___x_2045_ = lean_uint64_xor(v_fold_2042_, v___x_2044_);
v___x_2046_ = lean_uint64_to_usize(v___x_2045_);
v___x_2047_ = lean_usize_of_nat(v___x_2038_);
v___x_2048_ = ((size_t)1ULL);
v___x_2049_ = lean_usize_sub(v___x_2047_, v___x_2048_);
v___x_2050_ = lean_usize_land(v___x_2046_, v___x_2049_);
v_bkt_2051_ = lean_array_uget_borrowed(v_buckets_2037_, v___x_2050_);
v___x_2052_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__17_spec__24___redArg(v_a_2034_, v_bkt_2051_);
if (v___x_2052_ == 0)
{
lean_object* v___x_2054_; uint8_t v_isShared_2055_; uint8_t v_isSharedCheck_2073_; 
lean_inc_ref(v_buckets_2037_);
lean_inc(v_size_2036_);
v_isSharedCheck_2073_ = !lean_is_exclusive(v_m_2033_);
if (v_isSharedCheck_2073_ == 0)
{
lean_object* v_unused_2074_; lean_object* v_unused_2075_; 
v_unused_2074_ = lean_ctor_get(v_m_2033_, 1);
lean_dec(v_unused_2074_);
v_unused_2075_ = lean_ctor_get(v_m_2033_, 0);
lean_dec(v_unused_2075_);
v___x_2054_ = v_m_2033_;
v_isShared_2055_ = v_isSharedCheck_2073_;
goto v_resetjp_2053_;
}
else
{
lean_dec(v_m_2033_);
v___x_2054_ = lean_box(0);
v_isShared_2055_ = v_isSharedCheck_2073_;
goto v_resetjp_2053_;
}
v_resetjp_2053_:
{
lean_object* v___x_2056_; lean_object* v_size_x27_2057_; lean_object* v___x_2058_; lean_object* v_buckets_x27_2059_; lean_object* v___x_2060_; lean_object* v___x_2061_; lean_object* v___x_2062_; lean_object* v___x_2063_; lean_object* v___x_2064_; uint8_t v___x_2065_; 
v___x_2056_ = lean_unsigned_to_nat(1u);
v_size_x27_2057_ = lean_nat_add(v_size_2036_, v___x_2056_);
lean_dec(v_size_2036_);
lean_inc(v_bkt_2051_);
v___x_2058_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2058_, 0, v_a_2034_);
lean_ctor_set(v___x_2058_, 1, v_b_2035_);
lean_ctor_set(v___x_2058_, 2, v_bkt_2051_);
v_buckets_x27_2059_ = lean_array_uset(v_buckets_2037_, v___x_2050_, v___x_2058_);
v___x_2060_ = lean_unsigned_to_nat(4u);
v___x_2061_ = lean_nat_mul(v_size_x27_2057_, v___x_2060_);
v___x_2062_ = lean_unsigned_to_nat(3u);
v___x_2063_ = lean_nat_div(v___x_2061_, v___x_2062_);
lean_dec(v___x_2061_);
v___x_2064_ = lean_array_get_size(v_buckets_x27_2059_);
v___x_2065_ = lean_nat_dec_le(v___x_2063_, v___x_2064_);
lean_dec(v___x_2063_);
if (v___x_2065_ == 0)
{
lean_object* v_val_2066_; lean_object* v___x_2068_; 
v_val_2066_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__18_spec__26___redArg(v___x_2032_, v_buckets_x27_2059_);
if (v_isShared_2055_ == 0)
{
lean_ctor_set(v___x_2054_, 1, v_val_2066_);
lean_ctor_set(v___x_2054_, 0, v_size_x27_2057_);
v___x_2068_ = v___x_2054_;
goto v_reusejp_2067_;
}
else
{
lean_object* v_reuseFailAlloc_2069_; 
v_reuseFailAlloc_2069_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2069_, 0, v_size_x27_2057_);
lean_ctor_set(v_reuseFailAlloc_2069_, 1, v_val_2066_);
v___x_2068_ = v_reuseFailAlloc_2069_;
goto v_reusejp_2067_;
}
v_reusejp_2067_:
{
return v___x_2068_;
}
}
else
{
lean_object* v___x_2071_; 
if (v_isShared_2055_ == 0)
{
lean_ctor_set(v___x_2054_, 1, v_buckets_x27_2059_);
lean_ctor_set(v___x_2054_, 0, v_size_x27_2057_);
v___x_2071_ = v___x_2054_;
goto v_reusejp_2070_;
}
else
{
lean_object* v_reuseFailAlloc_2072_; 
v_reuseFailAlloc_2072_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2072_, 0, v_size_x27_2057_);
lean_ctor_set(v_reuseFailAlloc_2072_, 1, v_buckets_x27_2059_);
v___x_2071_ = v_reuseFailAlloc_2072_;
goto v_reusejp_2070_;
}
v_reusejp_2070_:
{
return v___x_2071_;
}
}
}
}
else
{
lean_dec(v_b_2035_);
lean_dec(v_a_2034_);
return v_m_2033_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__18___redArg___boxed(lean_object* v___x_2076_, lean_object* v_m_2077_, lean_object* v_a_2078_, lean_object* v_b_2079_){
_start:
{
lean_object* v_res_2080_; 
v_res_2080_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__18___redArg(v___x_2076_, v_m_2077_, v_a_2078_, v_b_2079_);
lean_dec(v___x_2076_);
return v_res_2080_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15___redArg(lean_object* v_acc_2084_, lean_object* v_decls_2085_, lean_object* v_idx_2086_, lean_object* v_a_2087_){
_start:
{
lean_object* v___x_2088_; uint8_t v___x_2089_; 
v___x_2088_ = lean_array_get_size(v_decls_2085_);
v___x_2089_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__17___redArg(v___x_2088_, v_a_2087_, v_idx_2086_);
if (v___x_2089_ == 0)
{
lean_object* v___x_2090_; lean_object* v___x_2091_; lean_object* v___x_2092_; 
v___x_2090_ = lean_box(0);
lean_inc(v_idx_2086_);
v___x_2091_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__18___redArg(v___x_2088_, v_a_2087_, v_idx_2086_, v___x_2090_);
v___x_2092_ = lean_array_fget_borrowed(v_decls_2085_, v_idx_2086_);
if (lean_obj_tag(v___x_2092_) == 2)
{
lean_object* v_l_2093_; lean_object* v_r_2094_; lean_object* v___x_2095_; lean_object* v___x_2096_; lean_object* v___y_2098_; uint8_t v___y_2099_; uint8_t v___y_2100_; uint8_t v___y_2124_; lean_object* v___x_2130_; lean_object* v___x_2131_; uint8_t v___x_2132_; 
v_l_2093_ = lean_ctor_get(v___x_2092_, 0);
v_r_2094_ = lean_ctor_get(v___x_2092_, 1);
v___x_2095_ = lean_unsigned_to_nat(1u);
v___x_2096_ = lean_nat_shiftr(v_l_2093_, v___x_2095_);
v___x_2130_ = lean_nat_land(v___x_2095_, v_l_2093_);
v___x_2131_ = lean_unsigned_to_nat(0u);
v___x_2132_ = lean_nat_dec_eq(v___x_2130_, v___x_2131_);
lean_dec(v___x_2130_);
if (v___x_2132_ == 0)
{
uint8_t v___x_2133_; 
v___x_2133_ = 1;
v___y_2124_ = v___x_2133_;
goto v___jp_2123_;
}
else
{
v___y_2124_ = v___x_2089_;
goto v___jp_2123_;
}
v___jp_2097_:
{
lean_object* v___x_2101_; lean_object* v___x_2102_; lean_object* v___x_2103_; lean_object* v___x_2104_; lean_object* v___x_2105_; lean_object* v___x_2106_; lean_object* v___x_2107_; lean_object* v___x_2108_; lean_object* v___x_2109_; lean_object* v___x_2110_; lean_object* v___x_2111_; lean_object* v___x_2112_; lean_object* v___x_2113_; lean_object* v___x_2114_; lean_object* v___x_2115_; lean_object* v___x_2116_; lean_object* v___x_2117_; lean_object* v___x_2118_; lean_object* v___x_2119_; lean_object* v_fst_2120_; lean_object* v_snd_2121_; 
v___x_2101_ = l_Nat_reprFast(v_idx_2086_);
lean_dec(v_idx_2086_);
v___x_2102_ = ((lean_object*)(l_Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15___redArg___closed__0));
lean_inc_ref(v___x_2101_);
v___x_2103_ = lean_string_append(v___x_2101_, v___x_2102_);
v___x_2104_ = l_Nat_reprFast(v___x_2096_);
v___x_2105_ = lean_string_append(v___x_2103_, v___x_2104_);
lean_dec_ref(v___x_2104_);
v___x_2106_ = l_Std_Internal_Sat_AIG_toGraphviz_invEdgeStyle(v___y_2099_);
v___x_2107_ = lean_string_append(v___x_2105_, v___x_2106_);
lean_dec_ref(v___x_2106_);
v___x_2108_ = ((lean_object*)(l_Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15___redArg___closed__1));
v___x_2109_ = lean_string_append(v___x_2107_, v___x_2108_);
v___x_2110_ = lean_string_append(v___x_2109_, v___x_2101_);
lean_dec_ref(v___x_2101_);
v___x_2111_ = lean_string_append(v___x_2110_, v___x_2102_);
v___x_2112_ = l_Nat_reprFast(v___y_2098_);
v___x_2113_ = lean_string_append(v___x_2111_, v___x_2112_);
lean_dec_ref(v___x_2112_);
v___x_2114_ = l_Std_Internal_Sat_AIG_toGraphviz_invEdgeStyle(v___y_2100_);
v___x_2115_ = lean_string_append(v___x_2113_, v___x_2114_);
lean_dec_ref(v___x_2114_);
v___x_2116_ = ((lean_object*)(l_Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15___redArg___closed__2));
v___x_2117_ = lean_string_append(v___x_2115_, v___x_2116_);
v___x_2118_ = lean_string_append(v_acc_2084_, v___x_2117_);
lean_dec_ref(v___x_2117_);
v___x_2119_ = l_Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15___redArg(v___x_2118_, v_decls_2085_, v___x_2096_, v___x_2091_);
v_fst_2120_ = lean_ctor_get(v___x_2119_, 0);
lean_inc(v_fst_2120_);
v_snd_2121_ = lean_ctor_get(v___x_2119_, 1);
lean_inc(v_snd_2121_);
lean_dec_ref(v___x_2119_);
v_acc_2084_ = v_fst_2120_;
v_idx_2086_ = v___y_2098_;
v_a_2087_ = v_snd_2121_;
goto _start;
}
v___jp_2123_:
{
lean_object* v___x_2125_; lean_object* v___x_2126_; lean_object* v___x_2127_; uint8_t v___x_2128_; 
v___x_2125_ = lean_nat_shiftr(v_r_2094_, v___x_2095_);
v___x_2126_ = lean_nat_land(v___x_2095_, v_r_2094_);
v___x_2127_ = lean_unsigned_to_nat(0u);
v___x_2128_ = lean_nat_dec_eq(v___x_2126_, v___x_2127_);
lean_dec(v___x_2126_);
if (v___x_2128_ == 0)
{
uint8_t v___x_2129_; 
v___x_2129_ = 1;
v___y_2098_ = v___x_2125_;
v___y_2099_ = v___y_2124_;
v___y_2100_ = v___x_2129_;
goto v___jp_2097_;
}
else
{
v___y_2098_ = v___x_2125_;
v___y_2099_ = v___y_2124_;
v___y_2100_ = v___x_2089_;
goto v___jp_2097_;
}
}
}
else
{
lean_object* v___x_2134_; 
lean_dec(v_idx_2086_);
v___x_2134_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2134_, 0, v_acc_2084_);
lean_ctor_set(v___x_2134_, 1, v___x_2091_);
return v___x_2134_;
}
}
else
{
lean_object* v___x_2135_; 
lean_dec(v_idx_2086_);
v___x_2135_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2135_, 0, v_acc_2084_);
lean_ctor_set(v___x_2135_, 1, v_a_2087_);
return v___x_2135_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15___redArg___boxed(lean_object* v_acc_2136_, lean_object* v_decls_2137_, lean_object* v_idx_2138_, lean_object* v_a_2139_){
_start:
{
lean_object* v_res_2140_; 
v_res_2140_ = l_Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15___redArg(v_acc_2136_, v_decls_2137_, v_idx_2138_, v_a_2139_);
lean_dec_ref(v_decls_2137_);
return v_res_2140_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__14(lean_object* v_decls_2149_, lean_object* v_idx_2150_){
_start:
{
lean_object* v___x_2151_; 
v___x_2151_ = lean_array_fget_borrowed(v_decls_2149_, v_idx_2150_);
switch(lean_obj_tag(v___x_2151_))
{
case 0:
{
lean_object* v___x_2152_; lean_object* v___x_2153_; lean_object* v___x_2154_; lean_object* v___x_2155_; lean_object* v___x_2156_; lean_object* v___x_2157_; lean_object* v___x_2158_; 
v___x_2152_ = l_Nat_reprFast(v_idx_2150_);
v___x_2153_ = ((lean_object*)(l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__14___closed__0));
v___x_2154_ = lean_string_append(v___x_2152_, v___x_2153_);
v___x_2155_ = ((lean_object*)(l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__14___closed__1));
v___x_2156_ = lean_string_append(v___x_2154_, v___x_2155_);
v___x_2157_ = ((lean_object*)(l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__14___closed__2));
v___x_2158_ = lean_string_append(v___x_2156_, v___x_2157_);
return v___x_2158_;
}
case 1:
{
lean_object* v_idx_2159_; lean_object* v_var_2160_; lean_object* v_idx_2161_; lean_object* v___x_2162_; lean_object* v___x_2163_; lean_object* v___x_2164_; lean_object* v___x_2165_; lean_object* v___x_2166_; lean_object* v___x_2167_; lean_object* v___x_2168_; lean_object* v___x_2169_; lean_object* v___x_2170_; lean_object* v___x_2171_; lean_object* v___x_2172_; lean_object* v___x_2173_; lean_object* v___x_2174_; lean_object* v___x_2175_; lean_object* v___x_2176_; 
v_idx_2159_ = lean_ctor_get(v___x_2151_, 0);
v_var_2160_ = lean_ctor_get(v_idx_2159_, 0);
v_idx_2161_ = lean_ctor_get(v_idx_2159_, 2);
v___x_2162_ = l_Nat_reprFast(v_idx_2150_);
v___x_2163_ = ((lean_object*)(l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__14___closed__0));
v___x_2164_ = lean_string_append(v___x_2162_, v___x_2163_);
v___x_2165_ = ((lean_object*)(l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__14___closed__3));
v___x_2166_ = l_Nat_reprFast(v_var_2160_);
v___x_2167_ = lean_string_append(v___x_2165_, v___x_2166_);
lean_dec_ref(v___x_2166_);
v___x_2168_ = ((lean_object*)(l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__14___closed__4));
v___x_2169_ = lean_string_append(v___x_2167_, v___x_2168_);
v___x_2170_ = l_Nat_reprFast(v_idx_2161_);
v___x_2171_ = lean_string_append(v___x_2169_, v___x_2170_);
lean_dec_ref(v___x_2170_);
v___x_2172_ = ((lean_object*)(l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__14___closed__5));
v___x_2173_ = lean_string_append(v___x_2171_, v___x_2172_);
v___x_2174_ = lean_string_append(v___x_2164_, v___x_2173_);
lean_dec_ref(v___x_2173_);
v___x_2175_ = ((lean_object*)(l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__14___closed__6));
v___x_2176_ = lean_string_append(v___x_2174_, v___x_2175_);
return v___x_2176_;
}
case 2:
{
lean_object* v___x_2177_; lean_object* v___x_2178_; lean_object* v___x_2179_; lean_object* v___x_2180_; lean_object* v___x_2181_; lean_object* v___x_2182_; 
v___x_2177_ = l_Nat_reprFast(v_idx_2150_);
v___x_2178_ = ((lean_object*)(l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__14___closed__0));
lean_inc_ref(v___x_2177_);
v___x_2179_ = lean_string_append(v___x_2177_, v___x_2178_);
v___x_2180_ = lean_string_append(v___x_2179_, v___x_2177_);
lean_dec_ref(v___x_2177_);
v___x_2181_ = ((lean_object*)(l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__14___closed__7));
v___x_2182_ = lean_string_append(v___x_2180_, v___x_2181_);
return v___x_2182_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__14___boxed(lean_object* v_decls_2183_, lean_object* v_idx_2184_){
_start:
{
lean_object* v_res_2185_; 
v_res_2185_ = l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__14(v_decls_2183_, v_idx_2184_);
lean_dec(v_idx_2184_);
lean_dec_ref(v_decls_2183_);
return v_res_2185_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__16(lean_object* v_decls_2186_, lean_object* v_x_2187_, lean_object* v_x_2188_){
_start:
{
if (!lean_is_scalar(v_x_2188_))
{
lean_object* v_key_2189_; lean_object* v_tail_2190_; lean_object* v___x_2191_; lean_object* v___x_2192_; 
v_key_2189_ = lean_ctor_get(v_x_2188_, 0);
v_tail_2190_ = lean_ctor_get(v_x_2188_, 2);
v___x_2191_ = l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__14(v_decls_2186_, v_key_2189_);
v___x_2192_ = lean_string_append(v_x_2187_, v___x_2191_);
lean_dec_ref(v___x_2191_);
v_x_2187_ = v___x_2192_;
v_x_2188_ = v_tail_2190_;
goto _start;
}
else
{
return v_x_2187_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__16___boxed(lean_object* v_decls_2194_, lean_object* v_x_2195_, lean_object* v_x_2196_){
_start:
{
lean_object* v_res_2197_; 
v_res_2197_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__16(v_decls_2194_, v_x_2195_, v_x_2196_);
lean_dec(v_x_2196_);
lean_dec_ref(v_decls_2194_);
return v_res_2197_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__17(lean_object* v_decls_2198_, lean_object* v_as_2199_, size_t v_i_2200_, size_t v_stop_2201_, lean_object* v_b_2202_){
_start:
{
uint8_t v___x_2203_; 
v___x_2203_ = lean_usize_dec_eq(v_i_2200_, v_stop_2201_);
if (v___x_2203_ == 0)
{
lean_object* v___x_2204_; lean_object* v___x_2205_; size_t v___x_2206_; size_t v___x_2207_; 
v___x_2204_ = lean_array_uget_borrowed(v_as_2199_, v_i_2200_);
v___x_2205_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__16(v_decls_2198_, v_b_2202_, v___x_2204_);
v___x_2206_ = ((size_t)1ULL);
v___x_2207_ = lean_usize_add(v_i_2200_, v___x_2206_);
v_i_2200_ = v___x_2207_;
v_b_2202_ = v___x_2205_;
goto _start;
}
else
{
return v_b_2202_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__17___boxed(lean_object* v_decls_2209_, lean_object* v_as_2210_, lean_object* v_i_2211_, lean_object* v_stop_2212_, lean_object* v_b_2213_){
_start:
{
size_t v_i_boxed_2214_; size_t v_stop_boxed_2215_; lean_object* v_res_2216_; 
v_i_boxed_2214_ = lean_unbox_usize(v_i_2211_);
lean_dec(v_i_2211_);
v_stop_boxed_2215_ = lean_unbox_usize(v_stop_2212_);
lean_dec(v_stop_2212_);
v_res_2216_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__17(v_decls_2209_, v_as_2210_, v_i_boxed_2214_, v_stop_boxed_2215_, v_b_2213_);
lean_dec_ref(v_as_2210_);
lean_dec_ref(v_decls_2209_);
return v_res_2216_;
}
}
static lean_object* _init_l_Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7___closed__0(void){
_start:
{
lean_object* v___x_2217_; lean_object* v___x_2218_; lean_object* v___x_2219_; 
v___x_2217_ = lean_box(0);
v___x_2218_ = lean_unsigned_to_nat(16u);
v___x_2219_ = lean_mk_array(v___x_2218_, v___x_2217_);
return v___x_2219_;
}
}
static lean_object* _init_l_Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7___closed__1(void){
_start:
{
lean_object* v___x_2220_; lean_object* v___x_2221_; lean_object* v___x_2222_; 
v___x_2220_ = lean_obj_once(&l_Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7___closed__0, &l_Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7___closed__0_once, _init_l_Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7___closed__0);
v___x_2221_ = lean_unsigned_to_nat(0u);
v___x_2222_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2222_, 0, v___x_2221_);
lean_ctor_set(v___x_2222_, 1, v___x_2220_);
return v___x_2222_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7(lean_object* v_entry_2225_){
_start:
{
lean_object* v_aig_2226_; lean_object* v_ref_2227_; lean_object* v_decls_2228_; lean_object* v_gate_2229_; lean_object* v___x_2230_; lean_object* v___x_2231_; lean_object* v___x_2232_; lean_object* v___x_2233_; lean_object* v_fst_2234_; lean_object* v_snd_2235_; lean_object* v___y_2237_; lean_object* v_buckets_2243_; lean_object* v___x_2244_; uint8_t v___x_2245_; 
v_aig_2226_ = lean_ctor_get(v_entry_2225_, 0);
lean_inc_ref(v_aig_2226_);
v_ref_2227_ = lean_ctor_get(v_entry_2225_, 1);
lean_inc_ref(v_ref_2227_);
lean_dec_ref(v_entry_2225_);
v_decls_2228_ = lean_ctor_get(v_aig_2226_, 0);
lean_inc_ref(v_decls_2228_);
lean_dec_ref(v_aig_2226_);
v_gate_2229_ = lean_ctor_get(v_ref_2227_, 0);
lean_inc(v_gate_2229_);
lean_dec_ref(v_ref_2227_);
v___x_2230_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__11));
v___x_2231_ = lean_unsigned_to_nat(0u);
v___x_2232_ = lean_obj_once(&l_Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7___closed__1, &l_Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7___closed__1_once, _init_l_Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7___closed__1);
v___x_2233_ = l_Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15___redArg(v___x_2230_, v_decls_2228_, v_gate_2229_, v___x_2232_);
v_fst_2234_ = lean_ctor_get(v___x_2233_, 0);
lean_inc(v_fst_2234_);
v_snd_2235_ = lean_ctor_get(v___x_2233_, 1);
lean_inc(v_snd_2235_);
lean_dec_ref(v___x_2233_);
v_buckets_2243_ = lean_ctor_get(v_snd_2235_, 1);
lean_inc_ref(v_buckets_2243_);
lean_dec(v_snd_2235_);
v___x_2244_ = lean_array_get_size(v_buckets_2243_);
v___x_2245_ = lean_nat_dec_lt(v___x_2231_, v___x_2244_);
if (v___x_2245_ == 0)
{
lean_dec_ref(v_buckets_2243_);
lean_dec_ref(v_decls_2228_);
v___y_2237_ = v___x_2230_;
goto v___jp_2236_;
}
else
{
size_t v___x_2246_; size_t v___x_2247_; lean_object* v___x_2248_; 
v___x_2246_ = ((size_t)0ULL);
v___x_2247_ = lean_usize_of_nat(v___x_2244_);
v___x_2248_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__17(v_decls_2228_, v_buckets_2243_, v___x_2246_, v___x_2247_, v___x_2230_);
lean_dec_ref(v_buckets_2243_);
lean_dec_ref(v_decls_2228_);
v___y_2237_ = v___x_2248_;
goto v___jp_2236_;
}
v___jp_2236_:
{
lean_object* v___x_2238_; lean_object* v___x_2239_; lean_object* v___x_2240_; lean_object* v___x_2241_; lean_object* v___x_2242_; 
v___x_2238_ = ((lean_object*)(l_Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7___closed__2));
v___x_2239_ = lean_string_append(v___x_2238_, v___y_2237_);
lean_dec_ref(v___y_2237_);
v___x_2240_ = lean_string_append(v___x_2239_, v_fst_2234_);
lean_dec(v_fst_2234_);
v___x_2241_ = ((lean_object*)(l_Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7___closed__3));
v___x_2242_ = lean_string_append(v___x_2240_, v___x_2241_);
return v___x_2242_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__2___redArg(lean_object* v_cls_2251_, lean_object* v_msg_2252_, lean_object* v___y_2253_, lean_object* v___y_2254_, lean_object* v___y_2255_, lean_object* v___y_2256_){
_start:
{
lean_object* v_ref_2258_; lean_object* v___y_2259_; uint8_t v___y_2260_; lean_object* v___x_2261_; lean_object* v_traceState_2262_; lean_object* v_env_2263_; lean_object* v_nextMacroScope_2264_; lean_object* v_ngen_2265_; lean_object* v_auxDeclNGen_2266_; lean_object* v_cache_2267_; lean_object* v_recordedDeps_2268_; lean_object* v_messages_2269_; lean_object* v_infoState_2270_; lean_object* v_snapshotTasks_2271_; lean_object* v___x_2273_; uint8_t v_isShared_2274_; uint8_t v_isSharedCheck_2299_; 
v_ref_2258_ = lean_ctor_get(v___y_2255_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__3_spec__6(v_msg_2252_, v___y_2253_, v___y_2254_, v___y_2255_, v___y_2256_);
v___y_2259_ = _res.v0;
v___y_2260_ = _res.v1;
}
v___x_2261_ = lean_st_ref_take(v___y_2256_);
v_traceState_2262_ = lean_ctor_get(v___x_2261_, 4);
v_env_2263_ = lean_ctor_get(v___x_2261_, 0);
v_nextMacroScope_2264_ = lean_ctor_get(v___x_2261_, 1);
v_ngen_2265_ = lean_ctor_get(v___x_2261_, 2);
v_auxDeclNGen_2266_ = lean_ctor_get(v___x_2261_, 3);
v_cache_2267_ = lean_ctor_get(v___x_2261_, 5);
v_recordedDeps_2268_ = lean_ctor_get(v___x_2261_, 6);
v_messages_2269_ = lean_ctor_get(v___x_2261_, 7);
v_infoState_2270_ = lean_ctor_get(v___x_2261_, 8);
v_snapshotTasks_2271_ = lean_ctor_get(v___x_2261_, 9);
v_isSharedCheck_2299_ = !lean_is_exclusive(v___x_2261_);
if (v_isSharedCheck_2299_ == 0)
{
v___x_2273_ = v___x_2261_;
v_isShared_2274_ = v_isSharedCheck_2299_;
goto v_resetjp_2272_;
}
else
{
lean_inc(v_snapshotTasks_2271_);
lean_inc(v_infoState_2270_);
lean_inc(v_messages_2269_);
lean_inc(v_recordedDeps_2268_);
lean_inc(v_cache_2267_);
lean_inc(v_traceState_2262_);
lean_inc(v_auxDeclNGen_2266_);
lean_inc(v_ngen_2265_);
lean_inc(v_nextMacroScope_2264_);
lean_inc(v_env_2263_);
lean_dec(v___x_2261_);
v___x_2273_ = lean_box(0);
v_isShared_2274_ = v_isSharedCheck_2299_;
goto v_resetjp_2272_;
}
v_resetjp_2272_:
{
uint64_t v_tid_2275_; lean_object* v_traces_2276_; lean_object* v___x_2278_; uint8_t v_isShared_2279_; uint8_t v_isSharedCheck_2298_; 
v_tid_2275_ = lean_ctor_get_uint64(v_traceState_2262_, sizeof(void*)*1);
v_traces_2276_ = lean_ctor_get(v_traceState_2262_, 0);
v_isSharedCheck_2298_ = !lean_is_exclusive(v_traceState_2262_);
if (v_isSharedCheck_2298_ == 0)
{
v___x_2278_ = v_traceState_2262_;
v_isShared_2279_ = v_isSharedCheck_2298_;
goto v_resetjp_2277_;
}
else
{
lean_inc(v_traces_2276_);
lean_dec(v_traceState_2262_);
v___x_2278_ = lean_box(0);
v_isShared_2279_ = v_isSharedCheck_2298_;
goto v_resetjp_2277_;
}
v_resetjp_2277_:
{
lean_object* v___x_2280_; lean_object* v___x_2281_; double v___x_2282_; uint8_t v___x_2283_; lean_object* v___x_2284_; lean_object* v___x_2285_; lean_object* v___x_2286_; lean_object* v___x_2287_; lean_object* v___x_2288_; lean_object* v___x_2289_; lean_object* v___x_2291_; 
v___x_2280_ = lean_box(0);
v___x_2281_ = lean_box(0);
v___x_2282_ = lean_float_of_bits(0ULL);
v___x_2283_ = 0;
v___x_2284_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__11));
v___x_2285_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_2285_, 0, v_cls_2251_);
lean_ctor_set(v___x_2285_, 1, v___x_2281_);
lean_ctor_set(v___x_2285_, 2, v___x_2284_);
lean_ctor_set_float(v___x_2285_, sizeof(void*)*3, v___x_2282_);
lean_ctor_set_float(v___x_2285_, sizeof(void*)*3 + 8, v___x_2282_);
lean_ctor_set_uint8(v___x_2285_, sizeof(void*)*3 + 16, v___x_2283_);
v___x_2286_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__2___redArg___closed__0));
v___x_2287_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_2287_, 0, v___x_2285_);
lean_ctor_set(v___x_2287_, 1, v___y_2259_);
lean_ctor_set(v___x_2287_, 2, v___x_2286_);
lean_inc(v_ref_2258_);
v___x_2288_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2288_, 0, v_ref_2258_);
lean_ctor_set(v___x_2288_, 1, v___x_2287_);
v___x_2289_ = l_Lean_PersistentArray_push___redArg(v_traces_2276_, v___x_2288_);
if (v_isShared_2279_ == 0)
{
lean_ctor_set(v___x_2278_, 0, v___x_2289_);
v___x_2291_ = v___x_2278_;
goto v_reusejp_2290_;
}
else
{
lean_object* v_reuseFailAlloc_2297_; 
v_reuseFailAlloc_2297_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2297_, 0, v___x_2289_);
lean_ctor_set_uint64(v_reuseFailAlloc_2297_, sizeof(void*)*1, v_tid_2275_);
v___x_2291_ = v_reuseFailAlloc_2297_;
goto v_reusejp_2290_;
}
v_reusejp_2290_:
{
lean_object* v___x_2293_; 
if (v_isShared_2274_ == 0)
{
lean_ctor_set(v___x_2273_, 4, v___x_2291_);
v___x_2293_ = v___x_2273_;
goto v_reusejp_2292_;
}
else
{
lean_object* v_reuseFailAlloc_2296_; 
v_reuseFailAlloc_2296_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2296_, 0, v_env_2263_);
lean_ctor_set(v_reuseFailAlloc_2296_, 1, v_nextMacroScope_2264_);
lean_ctor_set(v_reuseFailAlloc_2296_, 2, v_ngen_2265_);
lean_ctor_set(v_reuseFailAlloc_2296_, 3, v_auxDeclNGen_2266_);
lean_ctor_set(v_reuseFailAlloc_2296_, 4, v___x_2291_);
lean_ctor_set(v_reuseFailAlloc_2296_, 5, v_cache_2267_);
lean_ctor_set(v_reuseFailAlloc_2296_, 6, v_recordedDeps_2268_);
lean_ctor_set(v_reuseFailAlloc_2296_, 7, v_messages_2269_);
lean_ctor_set(v_reuseFailAlloc_2296_, 8, v_infoState_2270_);
lean_ctor_set(v_reuseFailAlloc_2296_, 9, v_snapshotTasks_2271_);
v___x_2293_ = v_reuseFailAlloc_2296_;
goto v_reusejp_2292_;
}
v_reusejp_2292_:
{
lean_object* v___x_2294_; uint8_t v_tag_2295_; 
v___x_2294_ = lean_st_ref_put(v___y_2256_, v___x_2293_);
v_tag_2295_ = 0;
struct lean_results_1 _res = {v___x_2280_, v_tag_2295_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__2___redArg___boxed(lean_object* v_cls_2300_, lean_object* v_msg_2301_, lean_object* v___y_2302_, lean_object* v___y_2303_, lean_object* v___y_2304_, lean_object* v___y_2305_, lean_object* v___y_2306_){
_start:
{
lean_object* v_res_2307_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__2___redArg(v_cls_2300_, v_msg_2301_, v___y_2302_, v___y_2303_, v___y_2304_, v___y_2305_);
v_res_2307_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2307_, 0, _res.v0);
}
lean_dec(v___y_2305_);
lean_dec_ref(v___y_2304_);
lean_dec(v___y_2303_);
lean_dec_ref(v___y_2302_);
return v_res_2307_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__5_spec__10(lean_object* v_e_2308_){
_start:
{
if (lean_ptr_tag(v_e_2308_) == 0)
{
uint8_t v___x_2309_; 
v___x_2309_ = 2;
return v___x_2309_;
}
else
{
uint8_t v___x_2310_; 
v___x_2310_ = 0;
return v___x_2310_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__5_spec__10___boxed(lean_object* v_e_2311_){
_start:
{
uint8_t v_res_2312_; lean_object* v_r_2313_; 
v_res_2312_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__5_spec__10(v_e_2311_);
lean_dec_ref(v_e_2311_);
v_r_2313_ = lean_box(v_res_2312_);
return v_r_2313_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__5(lean_object* v_cls_2314_, uint8_t v_collapsed_2315_, lean_object* v_tag_2316_, lean_object* v_opts_2317_, uint8_t v_clsEnabled_2318_, lean_object* v_oldTraces_2319_, lean_object* v_msg_2320_, lean_object* v_resStartStop_2321_, lean_object* v___y_2322_, lean_object* v___y_2323_, lean_object* v___y_2324_, lean_object* v___y_2325_, lean_object* v___y_2326_, lean_object* v___y_2327_, lean_object* v___y_2328_, lean_object* v___y_2329_, lean_object* v___y_2330_, lean_object* v___y_2331_, lean_object* v___y_2332_, lean_object* v___y_2333_){
_start:
{
lean_object* v_fst_2335_; lean_object* v_snd_2336_; lean_object* v___y_2338_; lean_object* v___y_2339_; lean_object* v_data_2340_; lean_object* v_fst_2346_; lean_object* v_snd_2347_; lean_object* v___x_2348_; uint8_t v___x_2349_; lean_object* v___y_2351_; lean_object* v_a_2352_; uint8_t v___y_2367_; double v___y_2400_; 
v_fst_2335_ = lean_ctor_get(v_resStartStop_2321_, 0);
lean_inc(v_fst_2335_);
v_snd_2336_ = lean_ctor_get(v_resStartStop_2321_, 1);
lean_inc(v_snd_2336_);
lean_dec_ref(v_resStartStop_2321_);
v_fst_2346_ = lean_ctor_get(v_snd_2336_, 0);
lean_inc(v_fst_2346_);
v_snd_2347_ = lean_ctor_get(v_snd_2336_, 1);
lean_inc(v_snd_2347_);
lean_dec(v_snd_2336_);
v___x_2348_ = l_Lean_trace_profiler;
v___x_2349_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__1(v_opts_2317_, v___x_2348_);
if (v___x_2349_ == 0)
{
v___y_2367_ = v___x_2349_;
goto v___jp_2366_;
}
else
{
lean_object* v___x_2405_; uint8_t v___x_2406_; 
v___x_2405_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2406_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__1(v_opts_2317_, v___x_2405_);
if (v___x_2406_ == 0)
{
lean_object* v___x_2407_; lean_object* v___x_2408_; double v___x_2409_; double v___x_2410_; double v___x_2411_; 
v___x_2407_ = l_Lean_trace_profiler_threshold;
v___x_2408_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl_spec__0(v_opts_2317_, v___x_2407_);
v___x_2409_ = lean_float_of_nat(v___x_2408_);
lean_dec(v___x_2408_);
v___x_2410_ = lean_float_of_bits(4652007308841189376ULL);
v___x_2411_ = lean_float_div(v___x_2409_, v___x_2410_);
v___y_2400_ = v___x_2411_;
goto v___jp_2399_;
}
else
{
lean_object* v___x_2412_; lean_object* v___x_2413_; double v___x_2414_; 
v___x_2412_ = l_Lean_trace_profiler_threshold;
v___x_2413_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl_spec__0(v_opts_2317_, v___x_2412_);
v___x_2414_ = lean_float_of_nat(v___x_2413_);
lean_dec(v___x_2413_);
v___y_2400_ = v___x_2414_;
goto v___jp_2399_;
}
}
v___jp_2337_:
{
lean_object* v___y_2341_; uint8_t v___y_2342_; 
lean_inc(v___y_2338_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__5_spec__8___redArg(v_oldTraces_2319_, v_data_2340_, v___y_2338_, v___y_2339_, v___y_2330_, v___y_2331_, v___y_2332_, v___y_2333_);
v___y_2341_ = _res.v0;
v___y_2342_ = _res.v1;
}
if (v___y_2342_ == 0)
{
lean_object* v___y_2343_; uint8_t v___y_2344_; 
lean_dec(v___y_2341_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__5_spec__9___redArg(v_fst_2335_);
v___y_2343_ = _res.v0;
v___y_2344_ = _res.v1;
}
lean_dec(v_fst_2335_);
struct lean_results_1 _res = {v___y_2343_, v___y_2344_};
return _res;
}
else
{
uint8_t v_tag_2345_; 
lean_dec(v_fst_2335_);
v_tag_2345_ = 1;
struct lean_results_1 _res = {v___y_2341_, v_tag_2345_};
return _res;
}
}
v___jp_2350_:
{
uint8_t v_result_2353_; lean_object* v___x_2354_; lean_object* v___x_2355_; double v___x_2356_; lean_object* v_data_2357_; 
v_result_2353_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__5_spec__10(v_fst_2335_);
v___x_2354_ = lean_box(v_result_2353_);
v___x_2355_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2355_, 0, v___x_2354_);
v___x_2356_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_2316_);
lean_inc_ref(v___x_2355_);
lean_inc(v_cls_2314_);
v_data_2357_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_2357_, 0, v_cls_2314_);
lean_ctor_set(v_data_2357_, 1, v___x_2355_);
lean_ctor_set(v_data_2357_, 2, v_tag_2316_);
lean_ctor_set_float(v_data_2357_, sizeof(void*)*3, v___x_2356_);
lean_ctor_set_float(v_data_2357_, sizeof(void*)*3 + 8, v___x_2356_);
lean_ctor_set_uint8(v_data_2357_, sizeof(void*)*3 + 16, v_collapsed_2315_);
if (v___x_2349_ == 0)
{
lean_dec_ref_known(v___x_2355_, 1);
lean_dec(v_snd_2347_);
lean_dec(v_fst_2346_);
lean_dec_ref(v_tag_2316_);
lean_dec(v_cls_2314_);
v___y_2338_ = v___y_2351_;
v___y_2339_ = v_a_2352_;
v_data_2340_ = v_data_2357_;
goto v___jp_2337_;
}
else
{
lean_object* v_data_2358_; double v___x_2359_; double v___x_2360_; 
lean_dec_ref_known(v_data_2357_, 3);
v_data_2358_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_2358_, 0, v_cls_2314_);
lean_ctor_set(v_data_2358_, 1, v___x_2355_);
lean_ctor_set(v_data_2358_, 2, v_tag_2316_);
v___x_2359_ = lean_unbox_float(v_fst_2346_);
lean_dec(v_fst_2346_);
lean_ctor_set_float(v_data_2358_, sizeof(void*)*3, v___x_2359_);
v___x_2360_ = lean_unbox_float(v_snd_2347_);
lean_dec(v_snd_2347_);
lean_ctor_set_float(v_data_2358_, sizeof(void*)*3 + 8, v___x_2360_);
lean_ctor_set_uint8(v_data_2358_, sizeof(void*)*3 + 16, v_collapsed_2315_);
v___y_2338_ = v___y_2351_;
v___y_2339_ = v_a_2352_;
v_data_2340_ = v_data_2358_;
goto v___jp_2337_;
}
}
v___jp_2361_:
{
lean_object* v_ref_2362_; lean_object* v___x_2363_; 
v_ref_2362_ = lean_ctor_get(v___y_2332_, 2);
lean_inc(v___y_2333_);
lean_inc_ref(v___y_2332_);
lean_inc(v___y_2331_);
lean_inc_ref(v___y_2330_);
lean_inc(v___y_2329_);
lean_inc_ref(v___y_2328_);
lean_inc(v___y_2327_);
lean_inc_ref(v___y_2326_);
lean_inc(v___y_2325_);
lean_inc(v___y_2324_);
lean_inc_ref(v___y_2323_);
lean_inc(v___y_2322_);
lean_inc(v_fst_2335_);
v___x_2363_ = lean_apply_14(v_msg_2320_, v_fst_2335_, v___y_2322_, v___y_2323_, v___y_2324_, v___y_2325_, v___y_2326_, v___y_2327_, v___y_2328_, v___y_2329_, v___y_2330_, v___y_2331_, v___y_2332_, v___y_2333_, lean_box(0));
if (lean_ptr_tag(v___x_2363_) == 0)
{
lean_object* v_a_2364_; 
v_a_2364_ = lean_ctor_get(v___x_2363_, 0);
lean_inc(v_a_2364_);
lean_dec_ref_known(v___x_2363_, 1);
v___y_2351_ = v_ref_2362_;
v_a_2352_ = v_a_2364_;
goto v___jp_2350_;
}
else
{
lean_object* v___x_2365_; 
lean_dec_ref_known(v___x_2363_, 1);
v___x_2365_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__4___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__4___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__4___closed__1);
v___y_2351_ = v_ref_2362_;
v_a_2352_ = v___x_2365_;
goto v___jp_2350_;
}
}
v___jp_2366_:
{
if (v_clsEnabled_2318_ == 0)
{
if (v___y_2367_ == 0)
{
lean_object* v___x_2368_; lean_object* v_traceState_2369_; lean_object* v_env_2370_; lean_object* v_nextMacroScope_2371_; lean_object* v_ngen_2372_; lean_object* v_auxDeclNGen_2373_; lean_object* v_cache_2374_; lean_object* v_recordedDeps_2375_; lean_object* v_messages_2376_; lean_object* v_infoState_2377_; lean_object* v_snapshotTasks_2378_; lean_object* v___x_2380_; uint8_t v_isShared_2381_; uint8_t v_isSharedCheck_2398_; 
lean_dec(v_snd_2347_);
lean_dec(v_fst_2346_);
lean_dec_ref(v_msg_2320_);
lean_dec_ref(v_tag_2316_);
lean_dec(v_cls_2314_);
v___x_2368_ = lean_st_ref_take(v___y_2333_);
v_traceState_2369_ = lean_ctor_get(v___x_2368_, 4);
v_env_2370_ = lean_ctor_get(v___x_2368_, 0);
v_nextMacroScope_2371_ = lean_ctor_get(v___x_2368_, 1);
v_ngen_2372_ = lean_ctor_get(v___x_2368_, 2);
v_auxDeclNGen_2373_ = lean_ctor_get(v___x_2368_, 3);
v_cache_2374_ = lean_ctor_get(v___x_2368_, 5);
v_recordedDeps_2375_ = lean_ctor_get(v___x_2368_, 6);
v_messages_2376_ = lean_ctor_get(v___x_2368_, 7);
v_infoState_2377_ = lean_ctor_get(v___x_2368_, 8);
v_snapshotTasks_2378_ = lean_ctor_get(v___x_2368_, 9);
v_isSharedCheck_2398_ = !lean_is_exclusive(v___x_2368_);
if (v_isSharedCheck_2398_ == 0)
{
v___x_2380_ = v___x_2368_;
v_isShared_2381_ = v_isSharedCheck_2398_;
goto v_resetjp_2379_;
}
else
{
lean_inc(v_snapshotTasks_2378_);
lean_inc(v_infoState_2377_);
lean_inc(v_messages_2376_);
lean_inc(v_recordedDeps_2375_);
lean_inc(v_cache_2374_);
lean_inc(v_traceState_2369_);
lean_inc(v_auxDeclNGen_2373_);
lean_inc(v_ngen_2372_);
lean_inc(v_nextMacroScope_2371_);
lean_inc(v_env_2370_);
lean_dec(v___x_2368_);
v___x_2380_ = lean_box(0);
v_isShared_2381_ = v_isSharedCheck_2398_;
goto v_resetjp_2379_;
}
v_resetjp_2379_:
{
uint64_t v_tid_2382_; lean_object* v_traces_2383_; lean_object* v___x_2385_; uint8_t v_isShared_2386_; uint8_t v_isSharedCheck_2397_; 
v_tid_2382_ = lean_ctor_get_uint64(v_traceState_2369_, sizeof(void*)*1);
v_traces_2383_ = lean_ctor_get(v_traceState_2369_, 0);
v_isSharedCheck_2397_ = !lean_is_exclusive(v_traceState_2369_);
if (v_isSharedCheck_2397_ == 0)
{
v___x_2385_ = v_traceState_2369_;
v_isShared_2386_ = v_isSharedCheck_2397_;
goto v_resetjp_2384_;
}
else
{
lean_inc(v_traces_2383_);
lean_dec(v_traceState_2369_);
v___x_2385_ = lean_box(0);
v_isShared_2386_ = v_isSharedCheck_2397_;
goto v_resetjp_2384_;
}
v_resetjp_2384_:
{
lean_object* v___x_2387_; lean_object* v___x_2389_; 
v___x_2387_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_2319_, v_traces_2383_);
lean_dec_ref(v_traces_2383_);
if (v_isShared_2386_ == 0)
{
lean_ctor_set(v___x_2385_, 0, v___x_2387_);
v___x_2389_ = v___x_2385_;
goto v_reusejp_2388_;
}
else
{
lean_object* v_reuseFailAlloc_2396_; 
v_reuseFailAlloc_2396_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2396_, 0, v___x_2387_);
lean_ctor_set_uint64(v_reuseFailAlloc_2396_, sizeof(void*)*1, v_tid_2382_);
v___x_2389_ = v_reuseFailAlloc_2396_;
goto v_reusejp_2388_;
}
v_reusejp_2388_:
{
lean_object* v___x_2391_; 
if (v_isShared_2381_ == 0)
{
lean_ctor_set(v___x_2380_, 4, v___x_2389_);
v___x_2391_ = v___x_2380_;
goto v_reusejp_2390_;
}
else
{
lean_object* v_reuseFailAlloc_2395_; 
v_reuseFailAlloc_2395_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2395_, 0, v_env_2370_);
lean_ctor_set(v_reuseFailAlloc_2395_, 1, v_nextMacroScope_2371_);
lean_ctor_set(v_reuseFailAlloc_2395_, 2, v_ngen_2372_);
lean_ctor_set(v_reuseFailAlloc_2395_, 3, v_auxDeclNGen_2373_);
lean_ctor_set(v_reuseFailAlloc_2395_, 4, v___x_2389_);
lean_ctor_set(v_reuseFailAlloc_2395_, 5, v_cache_2374_);
lean_ctor_set(v_reuseFailAlloc_2395_, 6, v_recordedDeps_2375_);
lean_ctor_set(v_reuseFailAlloc_2395_, 7, v_messages_2376_);
lean_ctor_set(v_reuseFailAlloc_2395_, 8, v_infoState_2377_);
lean_ctor_set(v_reuseFailAlloc_2395_, 9, v_snapshotTasks_2378_);
v___x_2391_ = v_reuseFailAlloc_2395_;
goto v_reusejp_2390_;
}
v_reusejp_2390_:
{
lean_object* v___x_2392_; lean_object* v___y_2393_; uint8_t v___y_2394_; 
v___x_2392_ = lean_st_ref_put(v___y_2333_, v___x_2391_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__5_spec__9___redArg(v_fst_2335_);
v___y_2393_ = _res.v0;
v___y_2394_ = _res.v1;
}
lean_dec(v_fst_2335_);
struct lean_results_1 _res = {v___y_2393_, v___y_2394_};
return _res;
}
}
}
}
}
else
{
goto v___jp_2361_;
}
}
else
{
goto v___jp_2361_;
}
}
v___jp_2399_:
{
double v___x_2401_; double v___x_2402_; double v___x_2403_; uint8_t v___x_2404_; 
v___x_2401_ = lean_unbox_float(v_snd_2347_);
v___x_2402_ = lean_unbox_float(v_fst_2346_);
v___x_2403_ = lean_float_sub(v___x_2401_, v___x_2402_);
v___x_2404_ = lean_float_decLt(v___y_2400_, v___x_2403_);
v___y_2367_ = v___x_2404_;
goto v___jp_2366_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__5___boxed(lean_object** _args){
lean_object* v_cls_2415_ = _args[0];
lean_object* v_collapsed_2416_ = _args[1];
lean_object* v_tag_2417_ = _args[2];
lean_object* v_opts_2418_ = _args[3];
lean_object* v_clsEnabled_2419_ = _args[4];
lean_object* v_oldTraces_2420_ = _args[5];
lean_object* v_msg_2421_ = _args[6];
lean_object* v_resStartStop_2422_ = _args[7];
lean_object* v___y_2423_ = _args[8];
lean_object* v___y_2424_ = _args[9];
lean_object* v___y_2425_ = _args[10];
lean_object* v___y_2426_ = _args[11];
lean_object* v___y_2427_ = _args[12];
lean_object* v___y_2428_ = _args[13];
lean_object* v___y_2429_ = _args[14];
lean_object* v___y_2430_ = _args[15];
lean_object* v___y_2431_ = _args[16];
lean_object* v___y_2432_ = _args[17];
lean_object* v___y_2433_ = _args[18];
lean_object* v___y_2434_ = _args[19];
lean_object* v___y_2435_ = _args[20];
_start:
{
uint8_t v_collapsed_boxed_2436_; uint8_t v_clsEnabled_boxed_2437_; lean_object* v_res_2438_; 
v_collapsed_boxed_2436_ = lean_unbox(v_collapsed_2416_);
v_clsEnabled_boxed_2437_ = lean_unbox(v_clsEnabled_2419_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__5(v_cls_2415_, v_collapsed_boxed_2436_, v_tag_2417_, v_opts_2418_, v_clsEnabled_boxed_2437_, v_oldTraces_2420_, v_msg_2421_, v_resStartStop_2422_, v___y_2423_, v___y_2424_, v___y_2425_, v___y_2426_, v___y_2427_, v___y_2428_, v___y_2429_, v___y_2430_, v___y_2431_, v___y_2432_, v___y_2433_, v___y_2434_);
v_res_2438_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2438_, 0, _res.v0);
}
lean_dec(v___y_2434_);
lean_dec_ref(v___y_2433_);
lean_dec(v___y_2432_);
lean_dec_ref(v___y_2431_);
lean_dec(v___y_2430_);
lean_dec_ref(v___y_2429_);
lean_dec(v___y_2428_);
lean_dec_ref(v___y_2427_);
lean_dec(v___y_2426_);
lean_dec(v___y_2425_);
lean_dec_ref(v___y_2424_);
lean_dec(v___y_2423_);
lean_dec_ref(v_opts_2418_);
return v_res_2438_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3_spec__5_spec__7_spec__19_spec__24___redArg(lean_object* v_x_2439_, lean_object* v_x_2440_, lean_object* v_x_2441_, lean_object* v_x_2442_){
_start:
{
lean_object* v_ks_2443_; lean_object* v_vs_2444_; lean_object* v___x_2446_; uint8_t v_isShared_2447_; uint8_t v_isSharedCheck_2468_; 
v_ks_2443_ = lean_ctor_get(v_x_2439_, 0);
v_vs_2444_ = lean_ctor_get(v_x_2439_, 1);
v_isSharedCheck_2468_ = !lean_is_exclusive(v_x_2439_);
if (v_isSharedCheck_2468_ == 0)
{
v___x_2446_ = v_x_2439_;
v_isShared_2447_ = v_isSharedCheck_2468_;
goto v_resetjp_2445_;
}
else
{
lean_inc(v_vs_2444_);
lean_inc(v_ks_2443_);
lean_dec(v_x_2439_);
v___x_2446_ = lean_box(0);
v_isShared_2447_ = v_isSharedCheck_2468_;
goto v_resetjp_2445_;
}
v_resetjp_2445_:
{
lean_object* v___x_2448_; uint8_t v___x_2449_; 
v___x_2448_ = lean_array_get_size(v_ks_2443_);
v___x_2449_ = lean_nat_dec_lt(v_x_2440_, v___x_2448_);
if (v___x_2449_ == 0)
{
lean_object* v___x_2450_; lean_object* v___x_2451_; lean_object* v___x_2453_; 
lean_dec(v_x_2440_);
v___x_2450_ = lean_array_push(v_ks_2443_, v_x_2441_);
v___x_2451_ = lean_array_push(v_vs_2444_, v_x_2442_);
if (v_isShared_2447_ == 0)
{
lean_ctor_set(v___x_2446_, 1, v___x_2451_);
lean_ctor_set(v___x_2446_, 0, v___x_2450_);
v___x_2453_ = v___x_2446_;
goto v_reusejp_2452_;
}
else
{
lean_object* v_reuseFailAlloc_2454_; 
v_reuseFailAlloc_2454_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2454_, 0, v___x_2450_);
lean_ctor_set(v_reuseFailAlloc_2454_, 1, v___x_2451_);
v___x_2453_ = v_reuseFailAlloc_2454_;
goto v_reusejp_2452_;
}
v_reusejp_2452_:
{
return v___x_2453_;
}
}
else
{
lean_object* v_k_x27_2455_; uint8_t v___x_2456_; 
v_k_x27_2455_ = lean_array_fget_borrowed(v_ks_2443_, v_x_2440_);
v___x_2456_ = l_Lean_instBEqMVarId_beq(v_x_2441_, v_k_x27_2455_);
if (v___x_2456_ == 0)
{
lean_object* v___x_2458_; 
if (v_isShared_2447_ == 0)
{
v___x_2458_ = v___x_2446_;
goto v_reusejp_2457_;
}
else
{
lean_object* v_reuseFailAlloc_2462_; 
v_reuseFailAlloc_2462_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2462_, 0, v_ks_2443_);
lean_ctor_set(v_reuseFailAlloc_2462_, 1, v_vs_2444_);
v___x_2458_ = v_reuseFailAlloc_2462_;
goto v_reusejp_2457_;
}
v_reusejp_2457_:
{
lean_object* v___x_2459_; lean_object* v___x_2460_; 
v___x_2459_ = lean_unsigned_to_nat(1u);
v___x_2460_ = lean_nat_add(v_x_2440_, v___x_2459_);
lean_dec(v_x_2440_);
v_x_2439_ = v___x_2458_;
v_x_2440_ = v___x_2460_;
goto _start;
}
}
else
{
lean_object* v___x_2463_; lean_object* v___x_2464_; lean_object* v___x_2466_; 
v___x_2463_ = lean_array_fset(v_ks_2443_, v_x_2440_, v_x_2441_);
v___x_2464_ = lean_array_fset(v_vs_2444_, v_x_2440_, v_x_2442_);
lean_dec(v_x_2440_);
if (v_isShared_2447_ == 0)
{
lean_ctor_set(v___x_2446_, 1, v___x_2464_);
lean_ctor_set(v___x_2446_, 0, v___x_2463_);
v___x_2466_ = v___x_2446_;
goto v_reusejp_2465_;
}
else
{
lean_object* v_reuseFailAlloc_2467_; 
v_reuseFailAlloc_2467_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2467_, 0, v___x_2463_);
lean_ctor_set(v_reuseFailAlloc_2467_, 1, v___x_2464_);
v___x_2466_ = v_reuseFailAlloc_2467_;
goto v_reusejp_2465_;
}
v_reusejp_2465_:
{
return v___x_2466_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3_spec__5_spec__7_spec__19___redArg(lean_object* v_n_2469_, lean_object* v_k_2470_, lean_object* v_v_2471_){
_start:
{
lean_object* v___x_2472_; lean_object* v___x_2473_; 
v___x_2472_ = lean_unsigned_to_nat(0u);
v___x_2473_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3_spec__5_spec__7_spec__19_spec__24___redArg(v_n_2469_, v___x_2472_, v_k_2470_, v_v_2471_);
return v___x_2473_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3_spec__5_spec__7___redArg___closed__0(void){
_start:
{
lean_object* v___x_2474_; 
v___x_2474_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_2474_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3_spec__5_spec__7___redArg(lean_object* v_x_2475_, size_t v_x_2476_, size_t v_x_2477_, lean_object* v_x_2478_, lean_object* v_x_2479_){
_start:
{
if (lean_ptr_tag(v_x_2475_) == 0)
{
lean_object* v_es_2480_; size_t v___x_2481_; size_t v___x_2482_; lean_object* v_j_2483_; lean_object* v___x_2484_; uint8_t v___x_2485_; 
v_es_2480_ = lean_ctor_get(v_x_2475_, 0);
v___x_2481_ = ((size_t)31ULL);
v___x_2482_ = lean_usize_land(v_x_2476_, v___x_2481_);
v_j_2483_ = lean_usize_to_nat(v___x_2482_);
v___x_2484_ = lean_array_get_size(v_es_2480_);
v___x_2485_ = lean_nat_dec_lt(v_j_2483_, v___x_2484_);
if (v___x_2485_ == 0)
{
lean_dec(v_j_2483_);
lean_dec(v_x_2479_);
lean_dec(v_x_2478_);
return v_x_2475_;
}
else
{
lean_object* v___x_2487_; uint8_t v_isShared_2488_; uint8_t v_isSharedCheck_2525_; 
lean_inc_ref(v_es_2480_);
v_isSharedCheck_2525_ = !lean_is_exclusive(v_x_2475_);
if (v_isSharedCheck_2525_ == 0)
{
lean_object* v_unused_2526_; 
v_unused_2526_ = lean_ctor_get(v_x_2475_, 0);
lean_dec(v_unused_2526_);
v___x_2487_ = v_x_2475_;
v_isShared_2488_ = v_isSharedCheck_2525_;
goto v_resetjp_2486_;
}
else
{
lean_dec(v_x_2475_);
v___x_2487_ = lean_box(0);
v_isShared_2488_ = v_isSharedCheck_2525_;
goto v_resetjp_2486_;
}
v_resetjp_2486_:
{
lean_object* v_xs_2489_; lean_object* v_v_2490_; lean_object* v___x_2491_; lean_object* v_xs_x27_2492_; lean_object* v___y_2494_; 
v_xs_2489_ = lean_ensure_exclusive_array(v_es_2480_);
v_v_2490_ = lean_array_fget_borrowed(v_xs_2489_, v_j_2483_);
v___x_2491_ = lean_box(0);
v_xs_x27_2492_ = lean_array_fset_exclusive_no_dec(v_xs_2489_, v_j_2483_, v___x_2491_);
switch(lean_obj_tag(v_v_2490_))
{
case 0:
{
lean_object* v_key_2499_; lean_object* v_val_2500_; lean_object* v___x_2502_; uint8_t v_isShared_2503_; uint8_t v_isSharedCheck_2510_; 
v_key_2499_ = lean_ctor_get(v_v_2490_, 0);
v_val_2500_ = lean_ctor_get(v_v_2490_, 1);
v_isSharedCheck_2510_ = !lean_is_exclusive(v_v_2490_);
if (v_isSharedCheck_2510_ == 0)
{
v___x_2502_ = v_v_2490_;
v_isShared_2503_ = v_isSharedCheck_2510_;
goto v_resetjp_2501_;
}
else
{
lean_inc(v_val_2500_);
lean_inc(v_key_2499_);
lean_dec(v_v_2490_);
v___x_2502_ = lean_box(0);
v_isShared_2503_ = v_isSharedCheck_2510_;
goto v_resetjp_2501_;
}
v_resetjp_2501_:
{
uint8_t v___x_2504_; 
v___x_2504_ = l_Lean_instBEqMVarId_beq(v_x_2478_, v_key_2499_);
if (v___x_2504_ == 0)
{
lean_object* v___x_2505_; lean_object* v___x_2506_; 
lean_del_object(v___x_2502_);
v___x_2505_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_2499_, v_val_2500_, v_x_2478_, v_x_2479_);
v___x_2506_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2506_, 0, v___x_2505_);
v___y_2494_ = v___x_2506_;
goto v___jp_2493_;
}
else
{
lean_object* v___x_2508_; 
lean_dec(v_val_2500_);
lean_dec(v_key_2499_);
if (v_isShared_2503_ == 0)
{
lean_ctor_set(v___x_2502_, 1, v_x_2479_);
lean_ctor_set(v___x_2502_, 0, v_x_2478_);
v___x_2508_ = v___x_2502_;
goto v_reusejp_2507_;
}
else
{
lean_object* v_reuseFailAlloc_2509_; 
v_reuseFailAlloc_2509_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2509_, 0, v_x_2478_);
lean_ctor_set(v_reuseFailAlloc_2509_, 1, v_x_2479_);
v___x_2508_ = v_reuseFailAlloc_2509_;
goto v_reusejp_2507_;
}
v_reusejp_2507_:
{
v___y_2494_ = v___x_2508_;
goto v___jp_2493_;
}
}
}
}
case 1:
{
lean_object* v_node_2511_; lean_object* v___x_2513_; uint8_t v_isShared_2514_; uint8_t v_isSharedCheck_2523_; 
v_node_2511_ = lean_ctor_get(v_v_2490_, 0);
v_isSharedCheck_2523_ = !lean_is_exclusive(v_v_2490_);
if (v_isSharedCheck_2523_ == 0)
{
v___x_2513_ = v_v_2490_;
v_isShared_2514_ = v_isSharedCheck_2523_;
goto v_resetjp_2512_;
}
else
{
lean_inc(v_node_2511_);
lean_dec(v_v_2490_);
v___x_2513_ = lean_box(0);
v_isShared_2514_ = v_isSharedCheck_2523_;
goto v_resetjp_2512_;
}
v_resetjp_2512_:
{
size_t v___x_2515_; size_t v___x_2516_; size_t v___x_2517_; size_t v___x_2518_; lean_object* v___x_2519_; lean_object* v___x_2521_; 
v___x_2515_ = ((size_t)5ULL);
v___x_2516_ = lean_usize_shift_right(v_x_2476_, v___x_2515_);
v___x_2517_ = ((size_t)1ULL);
v___x_2518_ = lean_usize_add(v_x_2477_, v___x_2517_);
v___x_2519_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3_spec__5_spec__7___redArg(v_node_2511_, v___x_2516_, v___x_2518_, v_x_2478_, v_x_2479_);
if (v_isShared_2514_ == 0)
{
lean_ctor_set(v___x_2513_, 0, v___x_2519_);
v___x_2521_ = v___x_2513_;
goto v_reusejp_2520_;
}
else
{
lean_object* v_reuseFailAlloc_2522_; 
v_reuseFailAlloc_2522_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2522_, 0, v___x_2519_);
v___x_2521_ = v_reuseFailAlloc_2522_;
goto v_reusejp_2520_;
}
v_reusejp_2520_:
{
v___y_2494_ = v___x_2521_;
goto v___jp_2493_;
}
}
}
case 2:
{
lean_object* v___x_2524_; 
v___x_2524_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2524_, 0, v_x_2478_);
lean_ctor_set(v___x_2524_, 1, v_x_2479_);
v___y_2494_ = v___x_2524_;
goto v___jp_2493_;
}
default: LEAN_UNREACHABLE();
}
v___jp_2493_:
{
lean_object* v___x_2495_; lean_object* v___x_2497_; 
v___x_2495_ = lean_array_fset(v_xs_x27_2492_, v_j_2483_, v___y_2494_);
lean_dec(v_j_2483_);
if (v_isShared_2488_ == 0)
{
lean_ctor_set(v___x_2487_, 0, v___x_2495_);
v___x_2497_ = v___x_2487_;
goto v_reusejp_2496_;
}
else
{
lean_object* v_reuseFailAlloc_2498_; 
v_reuseFailAlloc_2498_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2498_, 0, v___x_2495_);
v___x_2497_ = v_reuseFailAlloc_2498_;
goto v_reusejp_2496_;
}
v_reusejp_2496_:
{
return v___x_2497_;
}
}
}
}
}
else
{
lean_object* v_ks_2527_; lean_object* v_vs_2528_; lean_object* v___x_2530_; uint8_t v_isShared_2531_; uint8_t v_isSharedCheck_2546_; 
v_ks_2527_ = lean_ctor_get(v_x_2475_, 0);
v_vs_2528_ = lean_ctor_get(v_x_2475_, 1);
v_isSharedCheck_2546_ = !lean_is_exclusive(v_x_2475_);
if (v_isSharedCheck_2546_ == 0)
{
v___x_2530_ = v_x_2475_;
v_isShared_2531_ = v_isSharedCheck_2546_;
goto v_resetjp_2529_;
}
else
{
lean_inc(v_vs_2528_);
lean_inc(v_ks_2527_);
lean_dec(v_x_2475_);
v___x_2530_ = lean_box(0);
v_isShared_2531_ = v_isSharedCheck_2546_;
goto v_resetjp_2529_;
}
v_resetjp_2529_:
{
lean_object* v___x_2533_; 
if (v_isShared_2531_ == 0)
{
v___x_2533_ = v___x_2530_;
goto v_reusejp_2532_;
}
else
{
lean_object* v_reuseFailAlloc_2545_; 
v_reuseFailAlloc_2545_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2545_, 0, v_ks_2527_);
lean_ctor_set(v_reuseFailAlloc_2545_, 1, v_vs_2528_);
v___x_2533_ = v_reuseFailAlloc_2545_;
goto v_reusejp_2532_;
}
v_reusejp_2532_:
{
lean_object* v_newNode_2534_; size_t v___x_2535_; uint8_t v___x_2536_; 
v_newNode_2534_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3_spec__5_spec__7_spec__19___redArg(v___x_2533_, v_x_2478_, v_x_2479_);
v___x_2535_ = ((size_t)7ULL);
v___x_2536_ = lean_usize_dec_le(v___x_2535_, v_x_2477_);
if (v___x_2536_ == 0)
{
lean_object* v___x_2537_; lean_object* v___x_2538_; uint8_t v___x_2539_; 
v___x_2537_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_2534_);
v___x_2538_ = lean_unsigned_to_nat(4u);
v___x_2539_ = lean_nat_dec_lt(v___x_2537_, v___x_2538_);
lean_dec(v___x_2537_);
if (v___x_2539_ == 0)
{
lean_object* v_ks_2540_; lean_object* v_vs_2541_; lean_object* v___x_2542_; lean_object* v___x_2543_; lean_object* v___x_2544_; 
v_ks_2540_ = lean_ctor_get(v_newNode_2534_, 0);
lean_inc_ref(v_ks_2540_);
v_vs_2541_ = lean_ctor_get(v_newNode_2534_, 1);
lean_inc_ref(v_vs_2541_);
lean_dec_ref(v_newNode_2534_);
v___x_2542_ = lean_unsigned_to_nat(0u);
v___x_2543_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3_spec__5_spec__7___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3_spec__5_spec__7___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3_spec__5_spec__7___redArg___closed__0);
v___x_2544_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3_spec__5_spec__7_spec__20___redArg(v_x_2477_, v_ks_2540_, v_vs_2541_, v___x_2542_, v___x_2543_);
lean_dec_ref(v_vs_2541_);
lean_dec_ref(v_ks_2540_);
return v___x_2544_;
}
else
{
return v_newNode_2534_;
}
}
else
{
return v_newNode_2534_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3_spec__5_spec__7_spec__20___redArg(size_t v_depth_2547_, lean_object* v_keys_2548_, lean_object* v_vals_2549_, lean_object* v_i_2550_, lean_object* v_entries_2551_){
_start:
{
lean_object* v___x_2552_; uint8_t v___x_2553_; 
v___x_2552_ = lean_array_get_size(v_keys_2548_);
v___x_2553_ = lean_nat_dec_lt(v_i_2550_, v___x_2552_);
if (v___x_2553_ == 0)
{
lean_dec(v_i_2550_);
return v_entries_2551_;
}
else
{
lean_object* v_k_2554_; lean_object* v_v_2555_; uint64_t v___x_2556_; size_t v_h_2557_; size_t v___x_2558_; lean_object* v___x_2559_; size_t v___x_2560_; size_t v___x_2561_; size_t v___x_2562_; size_t v_h_2563_; lean_object* v___x_2564_; lean_object* v___x_2565_; 
v_k_2554_ = lean_array_fget_borrowed(v_keys_2548_, v_i_2550_);
v_v_2555_ = lean_array_fget_borrowed(v_vals_2549_, v_i_2550_);
v___x_2556_ = l_Lean_instHashableMVarId_hash(v_k_2554_);
v_h_2557_ = lean_uint64_to_usize(v___x_2556_);
v___x_2558_ = ((size_t)5ULL);
v___x_2559_ = lean_unsigned_to_nat(1u);
v___x_2560_ = ((size_t)1ULL);
v___x_2561_ = lean_usize_sub(v_depth_2547_, v___x_2560_);
v___x_2562_ = lean_usize_mul(v___x_2558_, v___x_2561_);
v_h_2563_ = lean_usize_shift_right(v_h_2557_, v___x_2562_);
v___x_2564_ = lean_nat_add(v_i_2550_, v___x_2559_);
lean_dec(v_i_2550_);
lean_inc(v_v_2555_);
lean_inc(v_k_2554_);
v___x_2565_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3_spec__5_spec__7___redArg(v_entries_2551_, v_h_2563_, v_depth_2547_, v_k_2554_, v_v_2555_);
v_i_2550_ = v___x_2564_;
v_entries_2551_ = v___x_2565_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3_spec__5_spec__7_spec__20___redArg___boxed(lean_object* v_depth_2567_, lean_object* v_keys_2568_, lean_object* v_vals_2569_, lean_object* v_i_2570_, lean_object* v_entries_2571_){
_start:
{
size_t v_depth_boxed_2572_; lean_object* v_res_2573_; 
v_depth_boxed_2572_ = lean_unbox_usize(v_depth_2567_);
lean_dec(v_depth_2567_);
v_res_2573_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3_spec__5_spec__7_spec__20___redArg(v_depth_boxed_2572_, v_keys_2568_, v_vals_2569_, v_i_2570_, v_entries_2571_);
lean_dec_ref(v_vals_2569_);
lean_dec_ref(v_keys_2568_);
return v_res_2573_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3_spec__5_spec__7___redArg___boxed(lean_object* v_x_2574_, lean_object* v_x_2575_, lean_object* v_x_2576_, lean_object* v_x_2577_, lean_object* v_x_2578_){
_start:
{
size_t v_x_629874__boxed_2579_; size_t v_x_629875__boxed_2580_; lean_object* v_res_2581_; 
v_x_629874__boxed_2579_ = lean_unbox_usize(v_x_2575_);
lean_dec(v_x_2575_);
v_x_629875__boxed_2580_ = lean_unbox_usize(v_x_2576_);
lean_dec(v_x_2576_);
v_res_2581_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3_spec__5_spec__7___redArg(v_x_2574_, v_x_629874__boxed_2579_, v_x_629875__boxed_2580_, v_x_2577_, v_x_2578_);
return v_res_2581_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3_spec__5___redArg(lean_object* v_x_2582_, lean_object* v_x_2583_, lean_object* v_x_2584_){
_start:
{
uint64_t v___x_2585_; size_t v___x_2586_; size_t v___x_2587_; lean_object* v___x_2588_; 
v___x_2585_ = l_Lean_instHashableMVarId_hash(v_x_2583_);
v___x_2586_ = lean_uint64_to_usize(v___x_2585_);
v___x_2587_ = ((size_t)1ULL);
v___x_2588_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3_spec__5_spec__7___redArg(v_x_2582_, v___x_2586_, v___x_2587_, v_x_2583_, v_x_2584_);
return v___x_2588_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3___redArg(lean_object* v_mvarId_2589_, lean_object* v_val_2590_, lean_object* v___y_2591_){
_start:
{
lean_object* v___x_2593_; lean_object* v_mctx_2594_; lean_object* v_cache_2595_; lean_object* v_zetaDeltaFVarIds_2596_; lean_object* v_postponed_2597_; lean_object* v_diag_2598_; lean_object* v___x_2600_; uint8_t v_isShared_2601_; uint8_t v_isSharedCheck_2627_; 
v___x_2593_ = lean_st_ref_take(v___y_2591_);
v_mctx_2594_ = lean_ctor_get(v___x_2593_, 0);
v_cache_2595_ = lean_ctor_get(v___x_2593_, 1);
v_zetaDeltaFVarIds_2596_ = lean_ctor_get(v___x_2593_, 2);
v_postponed_2597_ = lean_ctor_get(v___x_2593_, 3);
v_diag_2598_ = lean_ctor_get(v___x_2593_, 4);
v_isSharedCheck_2627_ = !lean_is_exclusive(v___x_2593_);
if (v_isSharedCheck_2627_ == 0)
{
v___x_2600_ = v___x_2593_;
v_isShared_2601_ = v_isSharedCheck_2627_;
goto v_resetjp_2599_;
}
else
{
lean_inc(v_diag_2598_);
lean_inc(v_postponed_2597_);
lean_inc(v_zetaDeltaFVarIds_2596_);
lean_inc(v_cache_2595_);
lean_inc(v_mctx_2594_);
lean_dec(v___x_2593_);
v___x_2600_ = lean_box(0);
v_isShared_2601_ = v_isSharedCheck_2627_;
goto v_resetjp_2599_;
}
v_resetjp_2599_:
{
lean_object* v_depth_2602_; lean_object* v_levelAssignDepth_2603_; lean_object* v_lmvarCounter_2604_; lean_object* v_mvarCounter_2605_; lean_object* v_lDecls_2606_; lean_object* v_decls_2607_; lean_object* v_userNames_2608_; lean_object* v_lAssignment_2609_; lean_object* v_eAssignment_2610_; lean_object* v_dAssignment_2611_; lean_object* v_instanceTypedMVars_2612_; lean_object* v___x_2614_; uint8_t v_isShared_2615_; uint8_t v_isSharedCheck_2626_; 
v_depth_2602_ = lean_ctor_get(v_mctx_2594_, 0);
v_levelAssignDepth_2603_ = lean_ctor_get(v_mctx_2594_, 1);
v_lmvarCounter_2604_ = lean_ctor_get(v_mctx_2594_, 2);
v_mvarCounter_2605_ = lean_ctor_get(v_mctx_2594_, 3);
v_lDecls_2606_ = lean_ctor_get(v_mctx_2594_, 4);
v_decls_2607_ = lean_ctor_get(v_mctx_2594_, 5);
v_userNames_2608_ = lean_ctor_get(v_mctx_2594_, 6);
v_lAssignment_2609_ = lean_ctor_get(v_mctx_2594_, 7);
v_eAssignment_2610_ = lean_ctor_get(v_mctx_2594_, 8);
v_dAssignment_2611_ = lean_ctor_get(v_mctx_2594_, 9);
v_instanceTypedMVars_2612_ = lean_ctor_get(v_mctx_2594_, 10);
v_isSharedCheck_2626_ = !lean_is_exclusive(v_mctx_2594_);
if (v_isSharedCheck_2626_ == 0)
{
v___x_2614_ = v_mctx_2594_;
v_isShared_2615_ = v_isSharedCheck_2626_;
goto v_resetjp_2613_;
}
else
{
lean_inc(v_instanceTypedMVars_2612_);
lean_inc(v_dAssignment_2611_);
lean_inc(v_eAssignment_2610_);
lean_inc(v_lAssignment_2609_);
lean_inc(v_userNames_2608_);
lean_inc(v_decls_2607_);
lean_inc(v_lDecls_2606_);
lean_inc(v_mvarCounter_2605_);
lean_inc(v_lmvarCounter_2604_);
lean_inc(v_levelAssignDepth_2603_);
lean_inc(v_depth_2602_);
lean_dec(v_mctx_2594_);
v___x_2614_ = lean_box(0);
v_isShared_2615_ = v_isSharedCheck_2626_;
goto v_resetjp_2613_;
}
v_resetjp_2613_:
{
lean_object* v___x_2616_; lean_object* v___x_2617_; lean_object* v___x_2619_; 
v___x_2616_ = lean_box(0);
v___x_2617_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3_spec__5___redArg(v_eAssignment_2610_, v_mvarId_2589_, v_val_2590_);
if (v_isShared_2615_ == 0)
{
lean_ctor_set(v___x_2614_, 8, v___x_2617_);
v___x_2619_ = v___x_2614_;
goto v_reusejp_2618_;
}
else
{
lean_object* v_reuseFailAlloc_2625_; 
v_reuseFailAlloc_2625_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_2625_, 0, v_depth_2602_);
lean_ctor_set(v_reuseFailAlloc_2625_, 1, v_levelAssignDepth_2603_);
lean_ctor_set(v_reuseFailAlloc_2625_, 2, v_lmvarCounter_2604_);
lean_ctor_set(v_reuseFailAlloc_2625_, 3, v_mvarCounter_2605_);
lean_ctor_set(v_reuseFailAlloc_2625_, 4, v_lDecls_2606_);
lean_ctor_set(v_reuseFailAlloc_2625_, 5, v_decls_2607_);
lean_ctor_set(v_reuseFailAlloc_2625_, 6, v_userNames_2608_);
lean_ctor_set(v_reuseFailAlloc_2625_, 7, v_lAssignment_2609_);
lean_ctor_set(v_reuseFailAlloc_2625_, 8, v___x_2617_);
lean_ctor_set(v_reuseFailAlloc_2625_, 9, v_dAssignment_2611_);
lean_ctor_set(v_reuseFailAlloc_2625_, 10, v_instanceTypedMVars_2612_);
v___x_2619_ = v_reuseFailAlloc_2625_;
goto v_reusejp_2618_;
}
v_reusejp_2618_:
{
lean_object* v___x_2621_; 
if (v_isShared_2601_ == 0)
{
lean_ctor_set(v___x_2600_, 0, v___x_2619_);
v___x_2621_ = v___x_2600_;
goto v_reusejp_2620_;
}
else
{
lean_object* v_reuseFailAlloc_2624_; 
v_reuseFailAlloc_2624_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2624_, 0, v___x_2619_);
lean_ctor_set(v_reuseFailAlloc_2624_, 1, v_cache_2595_);
lean_ctor_set(v_reuseFailAlloc_2624_, 2, v_zetaDeltaFVarIds_2596_);
lean_ctor_set(v_reuseFailAlloc_2624_, 3, v_postponed_2597_);
lean_ctor_set(v_reuseFailAlloc_2624_, 4, v_diag_2598_);
v___x_2621_ = v_reuseFailAlloc_2624_;
goto v_reusejp_2620_;
}
v_reusejp_2620_:
{
lean_object* v___x_2622_; uint8_t v_tag_2623_; 
v___x_2622_ = lean_st_ref_put(v___y_2591_, v___x_2621_);
v_tag_2623_ = 0;
struct lean_results_1 _res = {v___x_2616_, v_tag_2623_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3___redArg___boxed(lean_object* v_mvarId_2628_, lean_object* v_val_2629_, lean_object* v___y_2630_, lean_object* v___y_2631_){
_start:
{
lean_object* v_res_2632_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3___redArg(v_mvarId_2628_, v_val_2629_, v___y_2630_);
v_res_2632_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2632_, 0, _res.v0);
}
lean_dec(v___y_2630_);
return v_res_2632_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10___closed__2(void){
_start:
{
lean_object* v___x_2636_; lean_object* v___x_2637_; 
v___x_2636_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10___closed__1));
v___x_2637_ = l_Lean_stringToMessageData(v___x_2636_);
return v___x_2637_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10___closed__4(void){
_start:
{
lean_object* v___x_2639_; lean_object* v___x_2640_; 
v___x_2639_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10___closed__3));
v___x_2640_ = l_Lean_stringToMessageData(v___x_2639_);
return v___x_2640_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10___closed__7(void){
_start:
{
lean_object* v___x_2643_; lean_object* v___x_2644_; lean_object* v___x_2645_; 
v___x_2643_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10___closed__6));
v___x_2644_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10___closed__5));
v___x_2645_ = l_System_FilePath_join(v___x_2644_, v___x_2643_);
return v___x_2645_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10(lean_object* v_ctx_2646_, lean_object* v_aig_2647_, lean_object* v_goal_2648_, lean_object* v_unusedHypotheses_2649_, lean_object* v_reflectionResult_2650_, lean_object* v_satExpr_2651_, uint8_t v___x_2652_, lean_object* v___x_2653_, lean_object* v___f_2654_, lean_object* v___x_2655_, lean_object* v___f_2656_, lean_object* v___f_2657_, lean_object* v___x_2658_, lean_object* v___x_2659_, lean_object* v___f_2660_, lean_object* v_a_2661_, lean_object* v_____r_2662_, lean_object* v___y_2663_, lean_object* v___y_2664_, lean_object* v___y_2665_, lean_object* v___y_2666_, lean_object* v___y_2667_, lean_object* v___y_2668_, lean_object* v___y_2669_, lean_object* v___y_2670_, lean_object* v___y_2671_, lean_object* v___y_2672_, lean_object* v___y_2673_, lean_object* v___y_2674_){
_start:
{
lean_object* v___y_2677_; lean_object* v___y_2678_; lean_object* v___y_2679_; lean_object* v___y_2680_; lean_object* v___y_2681_; lean_object* v___y_2682_; lean_object* v___y_2683_; lean_object* v___y_2684_; lean_object* v___y_2685_; lean_object* v___y_2686_; lean_object* v___y_2687_; lean_object* v___y_2688_; lean_object* v___y_2700_; lean_object* v___y_2701_; lean_object* v___y_2714_; lean_object* v___y_2715_; lean_object* v___y_2716_; lean_object* v___y_2717_; lean_object* v___y_2718_; lean_object* v___y_2719_; lean_object* v___y_2720_; lean_object* v___y_2721_; lean_object* v___y_2722_; lean_object* v___y_2723_; lean_object* v___y_2724_; lean_object* v___y_2725_; lean_object* v___y_2726_; lean_object* v___y_2757_; lean_object* v___y_2758_; lean_object* v___y_2759_; lean_object* v___y_2760_; uint8_t v___y_2761_; lean_object* v___y_2762_; lean_object* v___y_2763_; lean_object* v___y_2764_; lean_object* v___y_2765_; lean_object* v___y_2766_; lean_object* v___y_2767_; lean_object* v___y_2768_; lean_object* v___y_2769_; lean_object* v___y_2770_; lean_object* v___y_2771_; lean_object* v___y_2772_; lean_object* v___y_2773_; lean_object* v_a_2774_; lean_object* v___y_2784_; lean_object* v___y_2785_; lean_object* v___y_2786_; uint8_t v___y_2787_; lean_object* v___y_2788_; lean_object* v___y_2789_; lean_object* v___y_2790_; lean_object* v___y_2791_; lean_object* v___y_2792_; lean_object* v___y_2793_; lean_object* v___y_2794_; lean_object* v___y_2795_; lean_object* v___y_2796_; lean_object* v___y_2797_; lean_object* v___y_2798_; lean_object* v___y_2799_; lean_object* v___y_2800_; lean_object* v_a_2801_; lean_object* v___y_2814_; lean_object* v___y_2815_; uint8_t v___y_2816_; uint8_t v___y_2817_; lean_object* v___y_2818_; lean_object* v___y_2819_; lean_object* v___y_2820_; lean_object* v___y_2821_; lean_object* v___y_2822_; lean_object* v___y_2823_; lean_object* v___y_2824_; lean_object* v___y_2825_; lean_object* v___y_2826_; uint8_t v___y_2827_; lean_object* v___y_2828_; lean_object* v___y_2829_; lean_object* v___y_2830_; uint8_t v___y_2831_; lean_object* v___y_2832_; lean_object* v___y_2833_; lean_object* v___y_2834_; lean_object* v___y_2835_; lean_object* v_config_2849_; lean_object* v_solver_2850_; lean_object* v_lratPath_2851_; lean_object* v_timeout_2852_; uint8_t v_trimProofs_2853_; uint8_t v_binaryProofs_2854_; uint8_t v_graphviz_2855_; uint8_t v_solverMode_2856_; lean_object* v___y_2858_; lean_object* v___y_2859_; lean_object* v___y_2860_; lean_object* v___y_2861_; lean_object* v___y_2862_; lean_object* v___y_2863_; lean_object* v___y_2864_; lean_object* v___y_2865_; lean_object* v___y_2866_; lean_object* v___y_2867_; lean_object* v___y_2868_; lean_object* v___y_2869_; lean_object* v___y_2870_; lean_object* v___y_2871_; lean_object* v___y_2888_; lean_object* v___y_2889_; lean_object* v___y_2890_; lean_object* v___y_2891_; lean_object* v___y_2892_; lean_object* v___y_2893_; lean_object* v___y_2894_; lean_object* v___y_2895_; lean_object* v___y_2896_; uint8_t v___y_2897_; lean_object* v___y_2898_; lean_object* v___y_2899_; lean_object* v___y_2900_; lean_object* v___y_2901_; lean_object* v___y_2902_; lean_object* v___y_2903_; lean_object* v___y_2904_; lean_object* v_a_2905_; lean_object* v___y_2918_; lean_object* v___y_2919_; lean_object* v___y_2920_; lean_object* v___y_2921_; lean_object* v___y_2922_; lean_object* v___y_2923_; lean_object* v___y_2924_; lean_object* v___y_2925_; lean_object* v___y_2926_; uint8_t v___y_2927_; lean_object* v___y_2928_; lean_object* v___y_2929_; lean_object* v___y_2930_; lean_object* v___y_2931_; lean_object* v___y_2932_; lean_object* v___y_2933_; lean_object* v___y_2934_; lean_object* v_a_2935_; lean_object* v___y_2945_; lean_object* v___y_2946_; lean_object* v___y_2947_; lean_object* v___y_2948_; lean_object* v___y_2949_; lean_object* v___y_2950_; lean_object* v___y_2951_; lean_object* v___y_2952_; uint8_t v___y_2953_; lean_object* v___y_2954_; lean_object* v___y_2955_; lean_object* v___y_2956_; lean_object* v___y_2957_; lean_object* v___y_2958_; lean_object* v___y_2959_; lean_object* v___y_2960_; lean_object* v___y_2983_; lean_object* v___y_2984_; lean_object* v___y_2985_; lean_object* v___y_2986_; lean_object* v___y_2987_; lean_object* v___y_2988_; lean_object* v___y_2989_; lean_object* v___y_2990_; lean_object* v___y_2991_; lean_object* v___y_2992_; lean_object* v___y_2993_; lean_object* v_toCold_2994_; lean_object* v_ref_2995_; lean_object* v___y_2996_; 
v_config_2849_ = lean_ctor_get(v_ctx_2646_, 5);
v_solver_2850_ = lean_ctor_get(v_ctx_2646_, 3);
v_lratPath_2851_ = lean_ctor_get(v_ctx_2646_, 4);
v_timeout_2852_ = lean_ctor_get(v_config_2849_, 0);
v_trimProofs_2853_ = lean_ctor_get_uint8(v_config_2849_, sizeof(void*)*3);
v_binaryProofs_2854_ = lean_ctor_get_uint8(v_config_2849_, sizeof(void*)*3 + 1);
v_graphviz_2855_ = lean_ctor_get_uint8(v_config_2849_, sizeof(void*)*3 + 8);
v_solverMode_2856_ = lean_ctor_get_uint8(v_config_2849_, sizeof(void*)*3 + 10);
if (v_graphviz_2855_ == 0)
{
lean_object* v_toCold_3009_; lean_object* v_ref_3010_; 
lean_dec_ref(v_a_2661_);
v_toCold_3009_ = lean_ctor_get(v___y_2673_, 0);
v_ref_3010_ = lean_ctor_get(v___y_2673_, 2);
v___y_2983_ = v___y_2663_;
v___y_2984_ = v___y_2664_;
v___y_2985_ = v___y_2665_;
v___y_2986_ = v___y_2666_;
v___y_2987_ = v___y_2667_;
v___y_2988_ = v___y_2668_;
v___y_2989_ = v___y_2669_;
v___y_2990_ = v___y_2670_;
v___y_2991_ = v___y_2671_;
v___y_2992_ = v___y_2672_;
v___y_2993_ = v___y_2673_;
v_toCold_2994_ = v_toCold_3009_;
v_ref_2995_ = v_ref_3010_;
v___y_2996_ = v___y_2674_;
goto v___jp_2982_;
}
else
{
lean_object* v_toCold_3011_; lean_object* v_ref_3012_; lean_object* v___x_3013_; lean_object* v___x_3014_; lean_object* v___y_3015_; uint8_t v___y_3016_; 
v_toCold_3011_ = lean_ctor_get(v___y_2673_, 0);
v_ref_3012_ = lean_ctor_get(v___y_2673_, 2);
v___x_3013_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10___closed__7, &l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10___closed__7_once, _init_l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10___closed__7);
v___x_3014_ = l_Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7(v_a_2661_);
{
struct lean_results_1 _res = l_IO_FS_writeFile(v___x_3013_, v___x_3014_);
v___y_3015_ = _res.v0;
v___y_3016_ = _res.v1;
}
lean_dec_ref(v___x_3014_);
if (v___y_3016_ == 0)
{
lean_dec(v___y_3015_);
v___y_2983_ = v___y_2663_;
v___y_2984_ = v___y_2664_;
v___y_2985_ = v___y_2665_;
v___y_2986_ = v___y_2666_;
v___y_2987_ = v___y_2667_;
v___y_2988_ = v___y_2668_;
v___y_2989_ = v___y_2669_;
v___y_2990_ = v___y_2670_;
v___y_2991_ = v___y_2671_;
v___y_2992_ = v___y_2672_;
v___y_2993_ = v___y_2673_;
v_toCold_2994_ = v_toCold_3011_;
v_ref_2995_ = v_ref_3012_;
v___y_2996_ = v___y_2674_;
goto v___jp_2982_;
}
else
{
lean_object* v___x_3017_; lean_object* v___x_3018_; lean_object* v___x_3019_; lean_object* v___x_3020_; uint8_t v_tag_3021_; 
lean_dec_ref(v___f_2660_);
lean_dec_ref(v___x_2659_);
lean_dec_ref(v___x_2658_);
lean_dec_ref(v___f_2657_);
lean_dec_ref(v___f_2656_);
lean_dec_ref(v___f_2654_);
lean_dec_ref(v___x_2653_);
lean_dec_ref(v_satExpr_2651_);
lean_dec_ref(v_reflectionResult_2650_);
lean_dec_ref(v_unusedHypotheses_2649_);
lean_dec(v_goal_2648_);
lean_dec_ref(v_aig_2647_);
lean_dec_ref(v_ctx_2646_);
v___x_3017_ = lean_io_error_to_string(v___y_3015_);
v___x_3018_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3018_, 0, v___x_3017_);
v___x_3019_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3019_, 0, v___x_3018_);
lean_inc(v_ref_3012_);
v___x_3020_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3020_, 0, v_ref_3012_);
lean_ctor_set(v___x_3020_, 1, v___x_3019_);
v_tag_3021_ = 1;
struct lean_results_1 _res = {v___x_3020_, v_tag_3021_};
return _res;
}
}
v___jp_2676_:
{
lean_object* v___y_2689_; uint8_t v___y_2690_; 
lean_inc_ref(v___y_2677_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof(v___y_2677_, v_ctx_2646_, v_reflectionResult_2650_, v___y_2685_, v___y_2686_, v___y_2687_, v___y_2688_);
v___y_2689_ = _res.v0;
v___y_2690_ = _res.v1;
}
if (v___y_2690_ == 0)
{
lean_object* v___y_2691_; uint8_t v___y_2692_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_SatAtBVLogical_proveFalse(v_satExpr_2651_, v___y_2689_, v___y_2678_, v___y_2679_, v___y_2680_, v___y_2681_, v___y_2682_, v___y_2683_, v___y_2684_, v___y_2685_, v___y_2686_, v___y_2687_, v___y_2688_);
v___y_2691_ = _res.v0;
v___y_2692_ = _res.v1;
}
if (v___y_2692_ == 0)
{
lean_object* v___y_2693_; uint8_t v___y_2694_; lean_object* v___x_2695_; uint8_t v_tag_2696_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3___redArg(v_goal_2648_, v___y_2691_, v___y_2686_);
v___y_2693_ = _res.v0;
v___y_2694_ = _res.v1;
}
lean_dec(v___y_2693_);
v___x_2695_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2695_, 0, v___y_2677_);
v_tag_2696_ = 0;
struct lean_results_1 _res = {v___x_2695_, v_tag_2696_};
return _res;
}
else
{
uint8_t v_tag_2697_; 
lean_dec_ref(v___y_2677_);
lean_dec(v_goal_2648_);
v_tag_2697_ = 1;
struct lean_results_1 _res = {v___y_2691_, v_tag_2697_};
return _res;
}
}
else
{
uint8_t v_tag_2698_; 
lean_dec_ref(v___y_2677_);
lean_dec_ref(v_satExpr_2651_);
lean_dec(v_goal_2648_);
v_tag_2698_ = 1;
struct lean_results_1 _res = {v___y_2689_, v_tag_2698_};
return _res;
}
}
v___jp_2699_:
{
lean_object* v___y_2702_; uint8_t v___y_2703_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_ReifyM_atomsAssignmentMap___redArg(v___y_2701_);
v___y_2702_ = _res.v0;
v___y_2703_ = _res.v1;
}
if (v___y_2703_ == 0)
{
lean_object* v___x_2704_; lean_object* v___x_2705_; lean_object* v___x_2706_; lean_object* v___x_2707_; lean_object* v___x_2708_; lean_object* v___x_2709_; lean_object* v___x_2710_; uint8_t v_tag_2711_; 
v___x_2704_ = l_Lean_Meta_Tactic_BVDecide_reconstructCounterExample(v_aig_2647_, v___y_2700_, v___y_2702_);
lean_dec(v___y_2702_);
lean_dec_ref(v___y_2700_);
v___x_2705_ = lean_unsigned_to_nat(0u);
v___x_2706_ = lean_array_get_size(v___x_2704_);
v___x_2707_ = l_Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__1(v___x_2704_, v___x_2705_, v___x_2706_);
lean_dec_ref(v___x_2704_);
v___x_2708_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10___closed__0));
v___x_2709_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2709_, 0, v_goal_2648_);
lean_ctor_set(v___x_2709_, 1, v_unusedHypotheses_2649_);
lean_ctor_set(v___x_2709_, 2, v___x_2707_);
lean_ctor_set(v___x_2709_, 3, v___x_2708_);
v___x_2710_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2710_, 0, v___x_2709_);
v_tag_2711_ = 0;
struct lean_results_1 _res = {v___x_2710_, v_tag_2711_};
return _res;
}
else
{
uint8_t v_tag_2712_; 
lean_dec_ref(v___y_2700_);
lean_dec_ref(v_unusedHypotheses_2649_);
lean_dec(v_goal_2648_);
lean_dec_ref(v_aig_2647_);
v_tag_2712_ = 1;
struct lean_results_1 _res = {v___y_2702_, v_tag_2712_};
return _res;
}
}
v___jp_2713_:
{
if (lean_ptr_tag(v___y_2726_) == 0)
{
lean_object* v_a_2727_; 
v_a_2727_ = lean_ctor_get(v___y_2726_, 0);
lean_inc(v_a_2727_);
lean_dec_ref_known(v___y_2726_, 1);
if (lean_obj_tag(v_a_2727_) == 0)
{
lean_object* v_toCold_2728_; lean_object* v_options_2729_; uint8_t v_hasTrace_2730_; 
lean_dec_ref(v_satExpr_2651_);
lean_dec_ref(v_reflectionResult_2650_);
lean_dec_ref(v_ctx_2646_);
v_toCold_2728_ = lean_ctor_get(v___y_2724_, 0);
v_options_2729_ = lean_ctor_get(v_toCold_2728_, 2);
v_hasTrace_2730_ = lean_ctor_get_uint8(v_options_2729_, sizeof(void*)*1);
if (v_hasTrace_2730_ == 0)
{
lean_object* v_a_2731_; 
lean_dec(v___y_2725_);
v_a_2731_ = lean_ctor_get(v_a_2727_, 0);
lean_inc(v_a_2731_);
lean_dec_ref_known(v_a_2727_, 1);
v___y_2700_ = v_a_2731_;
v___y_2701_ = v___y_2720_;
goto v___jp_2699_;
}
else
{
lean_object* v_a_2732_; lean_object* v_inheritedTraceOptions_2733_; lean_object* v___x_2734_; lean_object* v___x_2735_; uint8_t v___x_2736_; 
v_a_2732_ = lean_ctor_get(v_a_2727_, 0);
lean_inc(v_a_2732_);
lean_dec_ref_known(v_a_2727_, 1);
v_inheritedTraceOptions_2733_ = lean_ctor_get(v_toCold_2728_, 11);
v___x_2734_ = ((lean_object*)(l_Lean_Options_set___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl_spec__1___closed__1));
lean_inc(v___y_2725_);
v___x_2735_ = l_Lean_Name_append(v___x_2734_, v___y_2725_);
v___x_2736_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2733_, v_options_2729_, v___x_2735_);
lean_dec(v___x_2735_);
if (v___x_2736_ == 0)
{
lean_dec(v___y_2725_);
v___y_2700_ = v_a_2732_;
v___y_2701_ = v___y_2720_;
goto v___jp_2699_;
}
else
{
lean_object* v___x_2737_; lean_object* v___y_2738_; uint8_t v___y_2739_; 
v___x_2737_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10___closed__2, &l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10___closed__2);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__2___redArg(v___y_2725_, v___x_2737_, v___y_2715_, v___y_2718_, v___y_2724_, v___y_2723_);
v___y_2738_ = _res.v0;
v___y_2739_ = _res.v1;
}
if (v___y_2739_ == 0)
{
lean_dec(v___y_2738_);
v___y_2700_ = v_a_2732_;
v___y_2701_ = v___y_2720_;
goto v___jp_2699_;
}
else
{
uint8_t v_tag_2740_; 
lean_dec(v_a_2732_);
lean_dec_ref(v_unusedHypotheses_2649_);
lean_dec(v_goal_2648_);
lean_dec_ref(v_aig_2647_);
v_tag_2740_ = 1;
struct lean_results_1 _res = {v___y_2738_, v_tag_2740_};
return _res;
}
}
}
}
else
{
lean_object* v_toCold_2741_; lean_object* v_options_2742_; uint8_t v_hasTrace_2743_; 
lean_dec_ref(v_unusedHypotheses_2649_);
lean_dec_ref(v_aig_2647_);
v_toCold_2741_ = lean_ctor_get(v___y_2724_, 0);
v_options_2742_ = lean_ctor_get(v_toCold_2741_, 2);
v_hasTrace_2743_ = lean_ctor_get_uint8(v_options_2742_, sizeof(void*)*1);
if (v_hasTrace_2743_ == 0)
{
lean_object* v_a_2744_; 
lean_dec(v___y_2725_);
v_a_2744_ = lean_ctor_get(v_a_2727_, 0);
lean_inc(v_a_2744_);
lean_dec_ref_known(v_a_2727_, 1);
v___y_2677_ = v_a_2744_;
v___y_2678_ = v___y_2717_;
v___y_2679_ = v___y_2720_;
v___y_2680_ = v___y_2714_;
v___y_2681_ = v___y_2719_;
v___y_2682_ = v___y_2716_;
v___y_2683_ = v___y_2722_;
v___y_2684_ = v___y_2721_;
v___y_2685_ = v___y_2715_;
v___y_2686_ = v___y_2718_;
v___y_2687_ = v___y_2724_;
v___y_2688_ = v___y_2723_;
goto v___jp_2676_;
}
else
{
lean_object* v_a_2745_; lean_object* v_inheritedTraceOptions_2746_; lean_object* v___x_2747_; lean_object* v___x_2748_; uint8_t v___x_2749_; 
v_a_2745_ = lean_ctor_get(v_a_2727_, 0);
lean_inc(v_a_2745_);
lean_dec_ref_known(v_a_2727_, 1);
v_inheritedTraceOptions_2746_ = lean_ctor_get(v_toCold_2741_, 11);
v___x_2747_ = ((lean_object*)(l_Lean_Options_set___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl_spec__1___closed__1));
lean_inc(v___y_2725_);
v___x_2748_ = l_Lean_Name_append(v___x_2747_, v___y_2725_);
v___x_2749_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2746_, v_options_2742_, v___x_2748_);
lean_dec(v___x_2748_);
if (v___x_2749_ == 0)
{
lean_dec(v___y_2725_);
v___y_2677_ = v_a_2745_;
v___y_2678_ = v___y_2717_;
v___y_2679_ = v___y_2720_;
v___y_2680_ = v___y_2714_;
v___y_2681_ = v___y_2719_;
v___y_2682_ = v___y_2716_;
v___y_2683_ = v___y_2722_;
v___y_2684_ = v___y_2721_;
v___y_2685_ = v___y_2715_;
v___y_2686_ = v___y_2718_;
v___y_2687_ = v___y_2724_;
v___y_2688_ = v___y_2723_;
goto v___jp_2676_;
}
else
{
lean_object* v___x_2750_; lean_object* v___y_2751_; uint8_t v___y_2752_; 
v___x_2750_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10___closed__4, &l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10___closed__4_once, _init_l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10___closed__4);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__2___redArg(v___y_2725_, v___x_2750_, v___y_2715_, v___y_2718_, v___y_2724_, v___y_2723_);
v___y_2751_ = _res.v0;
v___y_2752_ = _res.v1;
}
if (v___y_2752_ == 0)
{
lean_dec(v___y_2751_);
v___y_2677_ = v_a_2745_;
v___y_2678_ = v___y_2717_;
v___y_2679_ = v___y_2720_;
v___y_2680_ = v___y_2714_;
v___y_2681_ = v___y_2719_;
v___y_2682_ = v___y_2716_;
v___y_2683_ = v___y_2722_;
v___y_2684_ = v___y_2721_;
v___y_2685_ = v___y_2715_;
v___y_2686_ = v___y_2718_;
v___y_2687_ = v___y_2724_;
v___y_2688_ = v___y_2723_;
goto v___jp_2676_;
}
else
{
uint8_t v_tag_2753_; 
lean_dec(v_a_2745_);
lean_dec_ref(v_satExpr_2651_);
lean_dec_ref(v_reflectionResult_2650_);
lean_dec(v_goal_2648_);
lean_dec_ref(v_ctx_2646_);
v_tag_2753_ = 1;
struct lean_results_1 _res = {v___y_2751_, v_tag_2753_};
return _res;
}
}
}
}
}
else
{
lean_object* v_a_2754_; uint8_t v_tag_2755_; 
lean_dec(v___y_2725_);
lean_dec_ref(v_satExpr_2651_);
lean_dec_ref(v_reflectionResult_2650_);
lean_dec_ref(v_unusedHypotheses_2649_);
lean_dec(v_goal_2648_);
lean_dec_ref(v_aig_2647_);
lean_dec_ref(v_ctx_2646_);
v_a_2754_ = lean_ctor_get(v___y_2726_, 0);
lean_inc(v_a_2754_);
lean_dec_ref_known(v___y_2726_, 1);
v_tag_2755_ = 1;
struct lean_results_1 _res = {v_a_2754_, v_tag_2755_};
return _res;
}
}
v___jp_2756_:
{
lean_object* v___x_2775_; double v___x_2776_; double v___x_2777_; lean_object* v___x_2778_; lean_object* v___x_2779_; lean_object* v___x_2780_; lean_object* v___x_2781_; lean_object* v___x_2782_; 
v___x_2775_ = lean_io_get_num_heartbeats();
v___x_2776_ = lean_float_of_nat(v___y_2760_);
lean_dec(v___y_2760_);
v___x_2777_ = lean_float_of_nat(v___x_2775_);
lean_dec(v___x_2775_);
v___x_2778_ = lean_box_float(v___x_2776_);
v___x_2779_ = lean_box_float(v___x_2777_);
v___x_2780_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2780_, 0, v___x_2778_);
lean_ctor_set(v___x_2780_, 1, v___x_2779_);
v___x_2781_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2781_, 0, v_a_2774_);
lean_ctor_set(v___x_2781_, 1, v___x_2780_);
lean_inc(v___y_2773_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__5(v___y_2773_, v___x_2652_, v___x_2653_, v___y_2766_, v___y_2761_, v___y_2759_, v___f_2654_, v___x_2781_, v___y_2762_, v___y_2764_, v___y_2768_, v___y_2758_, v___y_2767_, v___y_2763_, v___y_2770_, v___y_2769_, v___y_2757_, v___y_2765_, v___y_2772_, v___y_2771_);
v___x_2782_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2782_, 0, _res.v0);
}
v___y_2714_ = v___y_2758_;
v___y_2715_ = v___y_2757_;
v___y_2716_ = v___y_2763_;
v___y_2717_ = v___y_2764_;
v___y_2718_ = v___y_2765_;
v___y_2719_ = v___y_2767_;
v___y_2720_ = v___y_2768_;
v___y_2721_ = v___y_2769_;
v___y_2722_ = v___y_2770_;
v___y_2723_ = v___y_2771_;
v___y_2724_ = v___y_2772_;
v___y_2725_ = v___y_2773_;
v___y_2726_ = v___x_2782_;
goto v___jp_2713_;
}
v___jp_2783_:
{
lean_object* v___x_2802_; double v___x_2803_; double v___x_2804_; double v___x_2805_; double v___x_2806_; double v___x_2807_; lean_object* v___x_2808_; lean_object* v___x_2809_; lean_object* v___x_2810_; lean_object* v___x_2811_; lean_object* v___x_2812_; 
v___x_2802_ = lean_io_mono_nanos_now();
v___x_2803_ = lean_float_of_nat(v___y_2793_);
lean_dec(v___y_2793_);
v___x_2804_ = lean_float_of_bits(4741671816366391296ULL);
v___x_2805_ = lean_float_div(v___x_2803_, v___x_2804_);
v___x_2806_ = lean_float_of_nat(v___x_2802_);
lean_dec(v___x_2802_);
v___x_2807_ = lean_float_div(v___x_2806_, v___x_2804_);
v___x_2808_ = lean_box_float(v___x_2805_);
v___x_2809_ = lean_box_float(v___x_2807_);
v___x_2810_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2810_, 0, v___x_2808_);
lean_ctor_set(v___x_2810_, 1, v___x_2809_);
v___x_2811_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2811_, 0, v_a_2801_);
lean_ctor_set(v___x_2811_, 1, v___x_2810_);
lean_inc(v___y_2800_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__5(v___y_2800_, v___x_2652_, v___x_2653_, v___y_2792_, v___y_2787_, v___y_2786_, v___f_2654_, v___x_2811_, v___y_2788_, v___y_2790_, v___y_2795_, v___y_2785_, v___y_2794_, v___y_2789_, v___y_2797_, v___y_2796_, v___y_2784_, v___y_2791_, v___y_2799_, v___y_2798_);
v___x_2812_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2812_, 0, _res.v0);
}
v___y_2714_ = v___y_2785_;
v___y_2715_ = v___y_2784_;
v___y_2716_ = v___y_2789_;
v___y_2717_ = v___y_2790_;
v___y_2718_ = v___y_2791_;
v___y_2719_ = v___y_2794_;
v___y_2720_ = v___y_2795_;
v___y_2721_ = v___y_2796_;
v___y_2722_ = v___y_2797_;
v___y_2723_ = v___y_2798_;
v___y_2724_ = v___y_2799_;
v___y_2725_ = v___y_2800_;
v___y_2726_ = v___x_2812_;
goto v___jp_2713_;
}
v___jp_2813_:
{
lean_object* v___y_2836_; uint8_t v___y_2837_; uint8_t v___x_2838_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__4___redArg(v___y_2833_);
v___y_2836_ = _res.v0;
v___y_2837_ = _res.v1;
}
v___x_2838_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__1(v___y_2823_, v___x_2655_);
if (v___x_2838_ == 0)
{
lean_object* v___x_2839_; lean_object* v___y_2840_; uint8_t v___y_2841_; 
v___x_2839_ = lean_io_mono_nanos_now();
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_runExternal(v___y_2828_, v___y_2825_, v___y_2821_, v___y_2817_, v___y_2820_, v___y_2831_, v___y_2827_, v___y_2834_, v___y_2833_);
v___y_2840_ = _res.v0;
v___y_2841_ = _res.v1;
}
if (v___y_2841_ == 0)
{
lean_object* v___x_2842_; 
v___x_2842_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2842_, 0, v___y_2840_);
v___y_2784_ = v___y_2815_;
v___y_2785_ = v___y_2814_;
v___y_2786_ = v___y_2836_;
v___y_2787_ = v___y_2816_;
v___y_2788_ = v___y_2818_;
v___y_2789_ = v___y_2819_;
v___y_2790_ = v___y_2822_;
v___y_2791_ = v___y_2824_;
v___y_2792_ = v___y_2823_;
v___y_2793_ = v___x_2839_;
v___y_2794_ = v___y_2826_;
v___y_2795_ = v___y_2829_;
v___y_2796_ = v___y_2830_;
v___y_2797_ = v___y_2832_;
v___y_2798_ = v___y_2833_;
v___y_2799_ = v___y_2834_;
v___y_2800_ = v___y_2835_;
v_a_2801_ = v___x_2842_;
goto v___jp_2783_;
}
else
{
lean_object* v___x_2843_; 
v___x_2843_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2843_, 0, v___y_2840_);
v___y_2784_ = v___y_2815_;
v___y_2785_ = v___y_2814_;
v___y_2786_ = v___y_2836_;
v___y_2787_ = v___y_2816_;
v___y_2788_ = v___y_2818_;
v___y_2789_ = v___y_2819_;
v___y_2790_ = v___y_2822_;
v___y_2791_ = v___y_2824_;
v___y_2792_ = v___y_2823_;
v___y_2793_ = v___x_2839_;
v___y_2794_ = v___y_2826_;
v___y_2795_ = v___y_2829_;
v___y_2796_ = v___y_2830_;
v___y_2797_ = v___y_2832_;
v___y_2798_ = v___y_2833_;
v___y_2799_ = v___y_2834_;
v___y_2800_ = v___y_2835_;
v_a_2801_ = v___x_2843_;
goto v___jp_2783_;
}
}
else
{
lean_object* v___x_2844_; lean_object* v___y_2845_; uint8_t v___y_2846_; 
v___x_2844_ = lean_io_get_num_heartbeats();
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_runExternal(v___y_2828_, v___y_2825_, v___y_2821_, v___y_2817_, v___y_2820_, v___y_2831_, v___y_2827_, v___y_2834_, v___y_2833_);
v___y_2845_ = _res.v0;
v___y_2846_ = _res.v1;
}
if (v___y_2846_ == 0)
{
lean_object* v___x_2847_; 
v___x_2847_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2847_, 0, v___y_2845_);
v___y_2757_ = v___y_2815_;
v___y_2758_ = v___y_2814_;
v___y_2759_ = v___y_2836_;
v___y_2760_ = v___x_2844_;
v___y_2761_ = v___y_2816_;
v___y_2762_ = v___y_2818_;
v___y_2763_ = v___y_2819_;
v___y_2764_ = v___y_2822_;
v___y_2765_ = v___y_2824_;
v___y_2766_ = v___y_2823_;
v___y_2767_ = v___y_2826_;
v___y_2768_ = v___y_2829_;
v___y_2769_ = v___y_2830_;
v___y_2770_ = v___y_2832_;
v___y_2771_ = v___y_2833_;
v___y_2772_ = v___y_2834_;
v___y_2773_ = v___y_2835_;
v_a_2774_ = v___x_2847_;
goto v___jp_2756_;
}
else
{
lean_object* v___x_2848_; 
v___x_2848_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2848_, 0, v___y_2845_);
v___y_2757_ = v___y_2815_;
v___y_2758_ = v___y_2814_;
v___y_2759_ = v___y_2836_;
v___y_2760_ = v___x_2844_;
v___y_2761_ = v___y_2816_;
v___y_2762_ = v___y_2818_;
v___y_2763_ = v___y_2819_;
v___y_2764_ = v___y_2822_;
v___y_2765_ = v___y_2824_;
v___y_2766_ = v___y_2823_;
v___y_2767_ = v___y_2826_;
v___y_2768_ = v___y_2829_;
v___y_2769_ = v___y_2830_;
v___y_2770_ = v___y_2832_;
v___y_2771_ = v___y_2833_;
v___y_2772_ = v___y_2834_;
v___y_2773_ = v___y_2835_;
v_a_2774_ = v___x_2848_;
goto v___jp_2756_;
}
}
}
v___jp_2857_:
{
if (lean_ptr_tag(v___y_2871_) == 0)
{
lean_object* v_toCold_2872_; lean_object* v_options_2873_; uint8_t v_hasTrace_2874_; 
v_toCold_2872_ = lean_ctor_get(v___y_2869_, 0);
v_options_2873_ = lean_ctor_get(v_toCold_2872_, 2);
v_hasTrace_2874_ = lean_ctor_get_uint8(v_options_2873_, sizeof(void*)*1);
if (v_hasTrace_2874_ == 0)
{
lean_object* v_a_2875_; lean_object* v___x_2876_; 
lean_dec_ref(v___f_2654_);
lean_dec_ref(v___x_2653_);
v_a_2875_ = lean_ctor_get(v___y_2871_, 0);
lean_inc(v_a_2875_);
lean_dec_ref_known(v___y_2871_, 1);
lean_inc(v_timeout_2852_);
lean_inc_ref(v_lratPath_2851_);
lean_inc_ref(v_solver_2850_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_runExternal(v_a_2875_, v_solver_2850_, v_lratPath_2851_, v_trimProofs_2853_, v_timeout_2852_, v_binaryProofs_2854_, v_solverMode_2856_, v___y_2869_, v___y_2868_);
v___x_2876_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2876_, 0, _res.v0);
}
v___y_2714_ = v___y_2858_;
v___y_2715_ = v___y_2859_;
v___y_2716_ = v___y_2861_;
v___y_2717_ = v___y_2862_;
v___y_2718_ = v___y_2863_;
v___y_2719_ = v___y_2864_;
v___y_2720_ = v___y_2865_;
v___y_2721_ = v___y_2866_;
v___y_2722_ = v___y_2867_;
v___y_2723_ = v___y_2868_;
v___y_2724_ = v___y_2869_;
v___y_2725_ = v___y_2870_;
v___y_2726_ = v___x_2876_;
goto v___jp_2713_;
}
else
{
lean_object* v_a_2877_; lean_object* v_inheritedTraceOptions_2878_; lean_object* v___x_2879_; lean_object* v___x_2880_; uint8_t v___x_2881_; 
v_a_2877_ = lean_ctor_get(v___y_2871_, 0);
lean_inc(v_a_2877_);
lean_dec_ref_known(v___y_2871_, 1);
v_inheritedTraceOptions_2878_ = lean_ctor_get(v_toCold_2872_, 11);
v___x_2879_ = ((lean_object*)(l_Lean_Options_set___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl_spec__1___closed__1));
lean_inc(v___y_2870_);
v___x_2880_ = l_Lean_Name_append(v___x_2879_, v___y_2870_);
v___x_2881_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2878_, v_options_2873_, v___x_2880_);
lean_dec(v___x_2880_);
if (v___x_2881_ == 0)
{
lean_object* v___x_2882_; uint8_t v___x_2883_; 
v___x_2882_ = l_Lean_trace_profiler;
v___x_2883_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__1(v_options_2873_, v___x_2882_);
if (v___x_2883_ == 0)
{
lean_object* v___x_2884_; 
lean_dec_ref(v___f_2654_);
lean_dec_ref(v___x_2653_);
lean_inc(v_timeout_2852_);
lean_inc_ref(v_lratPath_2851_);
lean_inc_ref(v_solver_2850_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_runExternal(v_a_2877_, v_solver_2850_, v_lratPath_2851_, v_trimProofs_2853_, v_timeout_2852_, v_binaryProofs_2854_, v_solverMode_2856_, v___y_2869_, v___y_2868_);
v___x_2884_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2884_, 0, _res.v0);
}
v___y_2714_ = v___y_2858_;
v___y_2715_ = v___y_2859_;
v___y_2716_ = v___y_2861_;
v___y_2717_ = v___y_2862_;
v___y_2718_ = v___y_2863_;
v___y_2719_ = v___y_2864_;
v___y_2720_ = v___y_2865_;
v___y_2721_ = v___y_2866_;
v___y_2722_ = v___y_2867_;
v___y_2723_ = v___y_2868_;
v___y_2724_ = v___y_2869_;
v___y_2725_ = v___y_2870_;
v___y_2726_ = v___x_2884_;
goto v___jp_2713_;
}
else
{
lean_inc_ref(v_solver_2850_);
lean_inc_ref(v_lratPath_2851_);
lean_inc(v_timeout_2852_);
v___y_2814_ = v___y_2858_;
v___y_2815_ = v___y_2859_;
v___y_2816_ = v___x_2881_;
v___y_2817_ = v_trimProofs_2853_;
v___y_2818_ = v___y_2860_;
v___y_2819_ = v___y_2861_;
v___y_2820_ = v_timeout_2852_;
v___y_2821_ = v_lratPath_2851_;
v___y_2822_ = v___y_2862_;
v___y_2823_ = v_options_2873_;
v___y_2824_ = v___y_2863_;
v___y_2825_ = v_solver_2850_;
v___y_2826_ = v___y_2864_;
v___y_2827_ = v_solverMode_2856_;
v___y_2828_ = v_a_2877_;
v___y_2829_ = v___y_2865_;
v___y_2830_ = v___y_2866_;
v___y_2831_ = v_binaryProofs_2854_;
v___y_2832_ = v___y_2867_;
v___y_2833_ = v___y_2868_;
v___y_2834_ = v___y_2869_;
v___y_2835_ = v___y_2870_;
goto v___jp_2813_;
}
}
else
{
lean_inc_ref(v_solver_2850_);
lean_inc_ref(v_lratPath_2851_);
lean_inc(v_timeout_2852_);
v___y_2814_ = v___y_2858_;
v___y_2815_ = v___y_2859_;
v___y_2816_ = v___x_2881_;
v___y_2817_ = v_trimProofs_2853_;
v___y_2818_ = v___y_2860_;
v___y_2819_ = v___y_2861_;
v___y_2820_ = v_timeout_2852_;
v___y_2821_ = v_lratPath_2851_;
v___y_2822_ = v___y_2862_;
v___y_2823_ = v_options_2873_;
v___y_2824_ = v___y_2863_;
v___y_2825_ = v_solver_2850_;
v___y_2826_ = v___y_2864_;
v___y_2827_ = v_solverMode_2856_;
v___y_2828_ = v_a_2877_;
v___y_2829_ = v___y_2865_;
v___y_2830_ = v___y_2866_;
v___y_2831_ = v_binaryProofs_2854_;
v___y_2832_ = v___y_2867_;
v___y_2833_ = v___y_2868_;
v___y_2834_ = v___y_2869_;
v___y_2835_ = v___y_2870_;
goto v___jp_2813_;
}
}
}
else
{
lean_object* v_a_2885_; uint8_t v_tag_2886_; 
lean_dec(v___y_2870_);
lean_dec_ref(v___f_2654_);
lean_dec_ref(v___x_2653_);
lean_dec_ref(v_satExpr_2651_);
lean_dec_ref(v_reflectionResult_2650_);
lean_dec_ref(v_unusedHypotheses_2649_);
lean_dec(v_goal_2648_);
lean_dec_ref(v_aig_2647_);
lean_dec_ref(v_ctx_2646_);
v_a_2885_ = lean_ctor_get(v___y_2871_, 0);
lean_inc(v_a_2885_);
lean_dec_ref_known(v___y_2871_, 1);
v_tag_2886_ = 1;
struct lean_results_1 _res = {v_a_2885_, v_tag_2886_};
return _res;
}
}
v___jp_2887_:
{
lean_object* v___x_2906_; double v___x_2907_; double v___x_2908_; double v___x_2909_; double v___x_2910_; double v___x_2911_; lean_object* v___x_2912_; lean_object* v___x_2913_; lean_object* v___x_2914_; lean_object* v___x_2915_; lean_object* v___x_2916_; 
v___x_2906_ = lean_io_mono_nanos_now();
v___x_2907_ = lean_float_of_nat(v___y_2904_);
lean_dec(v___y_2904_);
v___x_2908_ = lean_float_of_bits(4741671816366391296ULL);
v___x_2909_ = lean_float_div(v___x_2907_, v___x_2908_);
v___x_2910_ = lean_float_of_nat(v___x_2906_);
lean_dec(v___x_2906_);
v___x_2911_ = lean_float_div(v___x_2910_, v___x_2908_);
v___x_2912_ = lean_box_float(v___x_2909_);
v___x_2913_ = lean_box_float(v___x_2911_);
v___x_2914_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2914_, 0, v___x_2912_);
lean_ctor_set(v___x_2914_, 1, v___x_2913_);
v___x_2915_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2915_, 0, v_a_2905_);
lean_ctor_set(v___x_2915_, 1, v___x_2914_);
lean_inc_ref(v___x_2653_);
lean_inc(v___y_2903_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__6(v___y_2903_, v___x_2652_, v___x_2653_, v___y_2891_, v___y_2897_, v___y_2890_, v___f_2656_, v___x_2915_, v___y_2892_, v___y_2894_, v___y_2898_, v___y_2889_, v___y_2896_, v___y_2893_, v___y_2900_, v___y_2899_, v___y_2888_, v___y_2895_, v___y_2902_, v___y_2901_);
v___x_2916_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2916_, 0, _res.v0);
}
v___y_2858_ = v___y_2889_;
v___y_2859_ = v___y_2888_;
v___y_2860_ = v___y_2892_;
v___y_2861_ = v___y_2893_;
v___y_2862_ = v___y_2894_;
v___y_2863_ = v___y_2895_;
v___y_2864_ = v___y_2896_;
v___y_2865_ = v___y_2898_;
v___y_2866_ = v___y_2899_;
v___y_2867_ = v___y_2900_;
v___y_2868_ = v___y_2901_;
v___y_2869_ = v___y_2902_;
v___y_2870_ = v___y_2903_;
v___y_2871_ = v___x_2916_;
goto v___jp_2857_;
}
v___jp_2917_:
{
lean_object* v___x_2936_; double v___x_2937_; double v___x_2938_; lean_object* v___x_2939_; lean_object* v___x_2940_; lean_object* v___x_2941_; lean_object* v___x_2942_; lean_object* v___x_2943_; 
v___x_2936_ = lean_io_get_num_heartbeats();
v___x_2937_ = lean_float_of_nat(v___y_2934_);
lean_dec(v___y_2934_);
v___x_2938_ = lean_float_of_nat(v___x_2936_);
lean_dec(v___x_2936_);
v___x_2939_ = lean_box_float(v___x_2937_);
v___x_2940_ = lean_box_float(v___x_2938_);
v___x_2941_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2941_, 0, v___x_2939_);
lean_ctor_set(v___x_2941_, 1, v___x_2940_);
v___x_2942_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2942_, 0, v_a_2935_);
lean_ctor_set(v___x_2942_, 1, v___x_2941_);
lean_inc_ref(v___x_2653_);
lean_inc(v___y_2933_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__6(v___y_2933_, v___x_2652_, v___x_2653_, v___y_2921_, v___y_2927_, v___y_2920_, v___f_2656_, v___x_2942_, v___y_2922_, v___y_2924_, v___y_2928_, v___y_2919_, v___y_2926_, v___y_2923_, v___y_2930_, v___y_2929_, v___y_2918_, v___y_2925_, v___y_2932_, v___y_2931_);
v___x_2943_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2943_, 0, _res.v0);
}
v___y_2858_ = v___y_2919_;
v___y_2859_ = v___y_2918_;
v___y_2860_ = v___y_2922_;
v___y_2861_ = v___y_2923_;
v___y_2862_ = v___y_2924_;
v___y_2863_ = v___y_2925_;
v___y_2864_ = v___y_2926_;
v___y_2865_ = v___y_2928_;
v___y_2866_ = v___y_2929_;
v___y_2867_ = v___y_2930_;
v___y_2868_ = v___y_2931_;
v___y_2869_ = v___y_2932_;
v___y_2870_ = v___y_2933_;
v___y_2871_ = v___x_2943_;
goto v___jp_2857_;
}
v___jp_2944_:
{
lean_object* v___y_2961_; uint8_t v___y_2962_; uint8_t v___x_2963_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__4___redArg(v___y_2957_);
v___y_2961_ = _res.v0;
v___y_2962_ = _res.v1;
}
v___x_2963_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__1(v___y_2947_, v___x_2655_);
if (v___x_2963_ == 0)
{
lean_object* v___x_2964_; lean_object* v___y_2965_; uint8_t v___y_2966_; 
v___x_2964_ = lean_io_mono_nanos_now();
{
struct lean_results_1 _res = l_IO_lazyPure___redArg(v___f_2657_);
v___y_2965_ = _res.v0;
v___y_2966_ = _res.v1;
}
if (v___y_2966_ == 0)
{
lean_object* v___x_2967_; 
v___x_2967_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2967_, 0, v___y_2965_);
v___y_2888_ = v___y_2946_;
v___y_2889_ = v___y_2945_;
v___y_2890_ = v___y_2961_;
v___y_2891_ = v___y_2947_;
v___y_2892_ = v___y_2948_;
v___y_2893_ = v___y_2949_;
v___y_2894_ = v___y_2950_;
v___y_2895_ = v___y_2951_;
v___y_2896_ = v___y_2952_;
v___y_2897_ = v___y_2953_;
v___y_2898_ = v___y_2954_;
v___y_2899_ = v___y_2955_;
v___y_2900_ = v___y_2956_;
v___y_2901_ = v___y_2957_;
v___y_2902_ = v___y_2958_;
v___y_2903_ = v___y_2960_;
v___y_2904_ = v___x_2964_;
v_a_2905_ = v___x_2967_;
goto v___jp_2887_;
}
else
{
lean_object* v___x_2968_; lean_object* v___x_2969_; lean_object* v___x_2970_; lean_object* v___x_2971_; lean_object* v___x_2972_; 
v___x_2968_ = lean_io_error_to_string(v___y_2965_);
v___x_2969_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2969_, 0, v___x_2968_);
v___x_2970_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2970_, 0, v___x_2969_);
lean_inc(v___y_2959_);
v___x_2971_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2971_, 0, v___y_2959_);
lean_ctor_set(v___x_2971_, 1, v___x_2970_);
v___x_2972_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2972_, 0, v___x_2971_);
v___y_2888_ = v___y_2946_;
v___y_2889_ = v___y_2945_;
v___y_2890_ = v___y_2961_;
v___y_2891_ = v___y_2947_;
v___y_2892_ = v___y_2948_;
v___y_2893_ = v___y_2949_;
v___y_2894_ = v___y_2950_;
v___y_2895_ = v___y_2951_;
v___y_2896_ = v___y_2952_;
v___y_2897_ = v___y_2953_;
v___y_2898_ = v___y_2954_;
v___y_2899_ = v___y_2955_;
v___y_2900_ = v___y_2956_;
v___y_2901_ = v___y_2957_;
v___y_2902_ = v___y_2958_;
v___y_2903_ = v___y_2960_;
v___y_2904_ = v___x_2964_;
v_a_2905_ = v___x_2972_;
goto v___jp_2887_;
}
}
else
{
lean_object* v___x_2973_; lean_object* v___y_2974_; uint8_t v___y_2975_; 
v___x_2973_ = lean_io_get_num_heartbeats();
{
struct lean_results_1 _res = l_IO_lazyPure___redArg(v___f_2657_);
v___y_2974_ = _res.v0;
v___y_2975_ = _res.v1;
}
if (v___y_2975_ == 0)
{
lean_object* v___x_2976_; 
v___x_2976_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2976_, 0, v___y_2974_);
v___y_2918_ = v___y_2946_;
v___y_2919_ = v___y_2945_;
v___y_2920_ = v___y_2961_;
v___y_2921_ = v___y_2947_;
v___y_2922_ = v___y_2948_;
v___y_2923_ = v___y_2949_;
v___y_2924_ = v___y_2950_;
v___y_2925_ = v___y_2951_;
v___y_2926_ = v___y_2952_;
v___y_2927_ = v___y_2953_;
v___y_2928_ = v___y_2954_;
v___y_2929_ = v___y_2955_;
v___y_2930_ = v___y_2956_;
v___y_2931_ = v___y_2957_;
v___y_2932_ = v___y_2958_;
v___y_2933_ = v___y_2960_;
v___y_2934_ = v___x_2973_;
v_a_2935_ = v___x_2976_;
goto v___jp_2917_;
}
else
{
lean_object* v___x_2977_; lean_object* v___x_2978_; lean_object* v___x_2979_; lean_object* v___x_2980_; lean_object* v___x_2981_; 
v___x_2977_ = lean_io_error_to_string(v___y_2974_);
v___x_2978_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2978_, 0, v___x_2977_);
v___x_2979_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2979_, 0, v___x_2978_);
lean_inc(v___y_2959_);
v___x_2980_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2980_, 0, v___y_2959_);
lean_ctor_set(v___x_2980_, 1, v___x_2979_);
v___x_2981_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2981_, 0, v___x_2980_);
v___y_2918_ = v___y_2946_;
v___y_2919_ = v___y_2945_;
v___y_2920_ = v___y_2961_;
v___y_2921_ = v___y_2947_;
v___y_2922_ = v___y_2948_;
v___y_2923_ = v___y_2949_;
v___y_2924_ = v___y_2950_;
v___y_2925_ = v___y_2951_;
v___y_2926_ = v___y_2952_;
v___y_2927_ = v___y_2953_;
v___y_2928_ = v___y_2954_;
v___y_2929_ = v___y_2955_;
v___y_2930_ = v___y_2956_;
v___y_2931_ = v___y_2957_;
v___y_2932_ = v___y_2958_;
v___y_2933_ = v___y_2960_;
v___y_2934_ = v___x_2973_;
v_a_2935_ = v___x_2981_;
goto v___jp_2917_;
}
}
}
v___jp_2982_:
{
lean_object* v_options_2997_; lean_object* v_inheritedTraceOptions_2998_; uint8_t v_hasTrace_2999_; lean_object* v___x_3000_; lean_object* v___x_3001_; 
v_options_2997_ = lean_ctor_get(v_toCold_2994_, 2);
v_inheritedTraceOptions_2998_ = lean_ctor_get(v_toCold_2994_, 11);
v_hasTrace_2999_ = lean_ctor_get_uint8(v_options_2997_, sizeof(void*)*1);
v___x_3000_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__2));
v___x_3001_ = l_Lean_Name_mkStr3(v___x_2658_, v___x_2659_, v___x_3000_);
if (v_hasTrace_2999_ == 0)
{
lean_object* v___x_3002_; 
lean_dec_ref(v___f_2657_);
lean_dec_ref(v___f_2656_);
lean_inc(v___y_2996_);
lean_inc_ref(v___y_2993_);
lean_inc(v___y_2992_);
lean_inc_ref(v___y_2991_);
lean_inc(v___y_2990_);
lean_inc_ref(v___y_2989_);
lean_inc(v___y_2988_);
lean_inc_ref(v___y_2987_);
lean_inc(v___y_2986_);
lean_inc(v___y_2985_);
lean_inc_ref(v___y_2984_);
v___x_3002_ = lean_apply_12(v___f_2660_, v___y_2984_, v___y_2985_, v___y_2986_, v___y_2987_, v___y_2988_, v___y_2989_, v___y_2990_, v___y_2991_, v___y_2992_, v___y_2993_, v___y_2996_, lean_box(0));
v___y_2858_ = v___y_2986_;
v___y_2859_ = v___y_2991_;
v___y_2860_ = v___y_2983_;
v___y_2861_ = v___y_2988_;
v___y_2862_ = v___y_2984_;
v___y_2863_ = v___y_2992_;
v___y_2864_ = v___y_2987_;
v___y_2865_ = v___y_2985_;
v___y_2866_ = v___y_2990_;
v___y_2867_ = v___y_2989_;
v___y_2868_ = v___y_2996_;
v___y_2869_ = v___y_2993_;
v___y_2870_ = v___x_3001_;
v___y_2871_ = v___x_3002_;
goto v___jp_2857_;
}
else
{
lean_object* v___x_3003_; lean_object* v___x_3004_; uint8_t v___x_3005_; 
v___x_3003_ = ((lean_object*)(l_Lean_Options_set___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl_spec__1___closed__1));
lean_inc(v___x_3001_);
v___x_3004_ = l_Lean_Name_append(v___x_3003_, v___x_3001_);
v___x_3005_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2998_, v_options_2997_, v___x_3004_);
lean_dec(v___x_3004_);
if (v___x_3005_ == 0)
{
lean_object* v___x_3006_; uint8_t v___x_3007_; 
v___x_3006_ = l_Lean_trace_profiler;
v___x_3007_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__1(v_options_2997_, v___x_3006_);
if (v___x_3007_ == 0)
{
lean_object* v___x_3008_; 
lean_dec_ref(v___f_2657_);
lean_dec_ref(v___f_2656_);
lean_inc(v___y_2996_);
lean_inc_ref(v___y_2993_);
lean_inc(v___y_2992_);
lean_inc_ref(v___y_2991_);
lean_inc(v___y_2990_);
lean_inc_ref(v___y_2989_);
lean_inc(v___y_2988_);
lean_inc_ref(v___y_2987_);
lean_inc(v___y_2986_);
lean_inc(v___y_2985_);
lean_inc_ref(v___y_2984_);
v___x_3008_ = lean_apply_12(v___f_2660_, v___y_2984_, v___y_2985_, v___y_2986_, v___y_2987_, v___y_2988_, v___y_2989_, v___y_2990_, v___y_2991_, v___y_2992_, v___y_2993_, v___y_2996_, lean_box(0));
v___y_2858_ = v___y_2986_;
v___y_2859_ = v___y_2991_;
v___y_2860_ = v___y_2983_;
v___y_2861_ = v___y_2988_;
v___y_2862_ = v___y_2984_;
v___y_2863_ = v___y_2992_;
v___y_2864_ = v___y_2987_;
v___y_2865_ = v___y_2985_;
v___y_2866_ = v___y_2990_;
v___y_2867_ = v___y_2989_;
v___y_2868_ = v___y_2996_;
v___y_2869_ = v___y_2993_;
v___y_2870_ = v___x_3001_;
v___y_2871_ = v___x_3008_;
goto v___jp_2857_;
}
else
{
lean_dec_ref(v___f_2660_);
v___y_2945_ = v___y_2986_;
v___y_2946_ = v___y_2991_;
v___y_2947_ = v_options_2997_;
v___y_2948_ = v___y_2983_;
v___y_2949_ = v___y_2988_;
v___y_2950_ = v___y_2984_;
v___y_2951_ = v___y_2992_;
v___y_2952_ = v___y_2987_;
v___y_2953_ = v___x_3005_;
v___y_2954_ = v___y_2985_;
v___y_2955_ = v___y_2990_;
v___y_2956_ = v___y_2989_;
v___y_2957_ = v___y_2996_;
v___y_2958_ = v___y_2993_;
v___y_2959_ = v_ref_2995_;
v___y_2960_ = v___x_3001_;
goto v___jp_2944_;
}
}
else
{
lean_dec_ref(v___f_2660_);
v___y_2945_ = v___y_2986_;
v___y_2946_ = v___y_2991_;
v___y_2947_ = v_options_2997_;
v___y_2948_ = v___y_2983_;
v___y_2949_ = v___y_2988_;
v___y_2950_ = v___y_2984_;
v___y_2951_ = v___y_2992_;
v___y_2952_ = v___y_2987_;
v___y_2953_ = v___x_3005_;
v___y_2954_ = v___y_2985_;
v___y_2955_ = v___y_2990_;
v___y_2956_ = v___y_2989_;
v___y_2957_ = v___y_2996_;
v___y_2958_ = v___y_2993_;
v___y_2959_ = v_ref_2995_;
v___y_2960_ = v___x_3001_;
goto v___jp_2944_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10___boxed(lean_object** _args){
lean_object* v_ctx_3022_ = _args[0];
lean_object* v_aig_3023_ = _args[1];
lean_object* v_goal_3024_ = _args[2];
lean_object* v_unusedHypotheses_3025_ = _args[3];
lean_object* v_reflectionResult_3026_ = _args[4];
lean_object* v_satExpr_3027_ = _args[5];
lean_object* v___x_3028_ = _args[6];
lean_object* v___x_3029_ = _args[7];
lean_object* v___f_3030_ = _args[8];
lean_object* v___x_3031_ = _args[9];
lean_object* v___f_3032_ = _args[10];
lean_object* v___f_3033_ = _args[11];
lean_object* v___x_3034_ = _args[12];
lean_object* v___x_3035_ = _args[13];
lean_object* v___f_3036_ = _args[14];
lean_object* v_a_3037_ = _args[15];
lean_object* v_____r_3038_ = _args[16];
lean_object* v___y_3039_ = _args[17];
lean_object* v___y_3040_ = _args[18];
lean_object* v___y_3041_ = _args[19];
lean_object* v___y_3042_ = _args[20];
lean_object* v___y_3043_ = _args[21];
lean_object* v___y_3044_ = _args[22];
lean_object* v___y_3045_ = _args[23];
lean_object* v___y_3046_ = _args[24];
lean_object* v___y_3047_ = _args[25];
lean_object* v___y_3048_ = _args[26];
lean_object* v___y_3049_ = _args[27];
lean_object* v___y_3050_ = _args[28];
lean_object* v___y_3051_ = _args[29];
_start:
{
uint8_t v___x_630161__boxed_3052_; lean_object* v_res_3053_; 
v___x_630161__boxed_3052_ = lean_unbox(v___x_3028_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10(v_ctx_3022_, v_aig_3023_, v_goal_3024_, v_unusedHypotheses_3025_, v_reflectionResult_3026_, v_satExpr_3027_, v___x_630161__boxed_3052_, v___x_3029_, v___f_3030_, v___x_3031_, v___f_3032_, v___f_3033_, v___x_3034_, v___x_3035_, v___f_3036_, v_a_3037_, v_____r_3038_, v___y_3039_, v___y_3040_, v___y_3041_, v___y_3042_, v___y_3043_, v___y_3044_, v___y_3045_, v___y_3046_, v___y_3047_, v___y_3048_, v___y_3049_, v___y_3050_);
v_res_3053_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3053_, 0, _res.v0);
}
lean_dec(v___y_3050_);
lean_dec_ref(v___y_3049_);
lean_dec(v___y_3048_);
lean_dec_ref(v___y_3047_);
lean_dec(v___y_3046_);
lean_dec_ref(v___y_3045_);
lean_dec(v___y_3044_);
lean_dec_ref(v___y_3043_);
lean_dec(v___y_3042_);
lean_dec(v___y_3041_);
lean_dec_ref(v___y_3040_);
lean_dec(v___y_3039_);
lean_dec_ref(v___x_3031_);
return v_res_3053_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__13(lean_object* v_ctx_3054_, lean_object* v_aig_3055_, lean_object* v_goal_3056_, lean_object* v_unusedHypotheses_3057_, lean_object* v_reflectionResult_3058_, lean_object* v_satExpr_3059_, uint8_t v___x_3060_, lean_object* v___x_3061_, lean_object* v___f_3062_, lean_object* v___x_3063_, lean_object* v___f_3064_, lean_object* v___f_3065_, lean_object* v___x_3066_, lean_object* v___x_3067_, lean_object* v___f_3068_, lean_object* v_a_3069_, lean_object* v_____r_3070_, lean_object* v___y_3071_, lean_object* v___y_3072_, lean_object* v___y_3073_, lean_object* v___y_3074_, lean_object* v___y_3075_, lean_object* v___y_3076_, lean_object* v___y_3077_, lean_object* v___y_3078_, lean_object* v___y_3079_, lean_object* v___y_3080_, lean_object* v___y_3081_, lean_object* v___y_3082_){
_start:
{
lean_object* v___y_3085_; lean_object* v___y_3086_; lean_object* v___y_3087_; lean_object* v___y_3088_; lean_object* v___y_3089_; lean_object* v___y_3090_; lean_object* v___y_3091_; lean_object* v___y_3092_; lean_object* v___y_3093_; lean_object* v___y_3094_; lean_object* v___y_3095_; lean_object* v___y_3096_; lean_object* v___y_3108_; lean_object* v___y_3109_; lean_object* v___y_3122_; lean_object* v___y_3123_; lean_object* v___y_3124_; lean_object* v___y_3125_; lean_object* v___y_3126_; lean_object* v___y_3127_; lean_object* v___y_3128_; lean_object* v___y_3129_; lean_object* v___y_3130_; lean_object* v___y_3131_; lean_object* v___y_3132_; lean_object* v___y_3133_; lean_object* v___y_3134_; lean_object* v___y_3165_; lean_object* v___y_3166_; lean_object* v___y_3167_; uint8_t v___y_3168_; lean_object* v___y_3169_; lean_object* v___y_3170_; lean_object* v___y_3171_; lean_object* v___y_3172_; lean_object* v___y_3173_; lean_object* v___y_3174_; lean_object* v___y_3175_; lean_object* v___y_3176_; lean_object* v___y_3177_; lean_object* v___y_3178_; lean_object* v___y_3179_; lean_object* v___y_3180_; lean_object* v___y_3181_; lean_object* v_a_3182_; lean_object* v___y_3192_; lean_object* v___y_3193_; lean_object* v___y_3194_; uint8_t v___y_3195_; lean_object* v___y_3196_; lean_object* v___y_3197_; lean_object* v___y_3198_; lean_object* v___y_3199_; lean_object* v___y_3200_; lean_object* v___y_3201_; lean_object* v___y_3202_; lean_object* v___y_3203_; lean_object* v___y_3204_; lean_object* v___y_3205_; lean_object* v___y_3206_; lean_object* v___y_3207_; lean_object* v___y_3208_; lean_object* v_a_3209_; lean_object* v___y_3222_; lean_object* v___y_3223_; lean_object* v___y_3224_; uint8_t v___y_3225_; uint8_t v___y_3226_; lean_object* v___y_3227_; lean_object* v___y_3228_; lean_object* v___y_3229_; lean_object* v___y_3230_; lean_object* v___y_3231_; uint8_t v___y_3232_; lean_object* v___y_3233_; lean_object* v___y_3234_; lean_object* v___y_3235_; lean_object* v___y_3236_; lean_object* v___y_3237_; lean_object* v___y_3238_; lean_object* v___y_3239_; lean_object* v___y_3240_; lean_object* v___y_3241_; uint8_t v___y_3242_; lean_object* v___y_3243_; lean_object* v_config_3257_; lean_object* v_solver_3258_; lean_object* v_lratPath_3259_; lean_object* v_timeout_3260_; uint8_t v_trimProofs_3261_; uint8_t v_binaryProofs_3262_; uint8_t v_graphviz_3263_; uint8_t v_solverMode_3264_; lean_object* v___y_3266_; lean_object* v___y_3267_; lean_object* v___y_3268_; lean_object* v___y_3269_; lean_object* v___y_3270_; lean_object* v___y_3271_; lean_object* v___y_3272_; lean_object* v___y_3273_; lean_object* v___y_3274_; lean_object* v___y_3275_; lean_object* v___y_3276_; lean_object* v___y_3277_; lean_object* v___y_3278_; lean_object* v___y_3279_; lean_object* v___y_3296_; uint8_t v___y_3297_; lean_object* v___y_3298_; lean_object* v___y_3299_; lean_object* v___y_3300_; lean_object* v___y_3301_; lean_object* v___y_3302_; lean_object* v___y_3303_; lean_object* v___y_3304_; lean_object* v___y_3305_; lean_object* v___y_3306_; lean_object* v___y_3307_; lean_object* v___y_3308_; lean_object* v___y_3309_; lean_object* v___y_3310_; lean_object* v___y_3311_; lean_object* v___y_3312_; lean_object* v_a_3313_; uint8_t v___y_3326_; lean_object* v___y_3327_; lean_object* v___y_3328_; lean_object* v___y_3329_; lean_object* v___y_3330_; lean_object* v___y_3331_; lean_object* v___y_3332_; lean_object* v___y_3333_; lean_object* v___y_3334_; lean_object* v___y_3335_; lean_object* v___y_3336_; lean_object* v___y_3337_; lean_object* v___y_3338_; lean_object* v___y_3339_; lean_object* v___y_3340_; lean_object* v___y_3341_; lean_object* v___y_3342_; lean_object* v_a_3343_; lean_object* v___y_3353_; uint8_t v___y_3354_; lean_object* v___y_3355_; lean_object* v___y_3356_; lean_object* v___y_3357_; lean_object* v___y_3358_; lean_object* v___y_3359_; lean_object* v___y_3360_; lean_object* v___y_3361_; lean_object* v___y_3362_; lean_object* v___y_3363_; lean_object* v___y_3364_; lean_object* v___y_3365_; lean_object* v___y_3366_; lean_object* v___y_3367_; lean_object* v___y_3368_; lean_object* v___y_3391_; lean_object* v___y_3392_; lean_object* v___y_3393_; lean_object* v___y_3394_; lean_object* v___y_3395_; lean_object* v___y_3396_; lean_object* v___y_3397_; lean_object* v___y_3398_; lean_object* v___y_3399_; lean_object* v___y_3400_; lean_object* v___y_3401_; lean_object* v_toCold_3402_; lean_object* v_ref_3403_; lean_object* v___y_3404_; 
v_config_3257_ = lean_ctor_get(v_ctx_3054_, 5);
v_solver_3258_ = lean_ctor_get(v_ctx_3054_, 3);
v_lratPath_3259_ = lean_ctor_get(v_ctx_3054_, 4);
v_timeout_3260_ = lean_ctor_get(v_config_3257_, 0);
v_trimProofs_3261_ = lean_ctor_get_uint8(v_config_3257_, sizeof(void*)*3);
v_binaryProofs_3262_ = lean_ctor_get_uint8(v_config_3257_, sizeof(void*)*3 + 1);
v_graphviz_3263_ = lean_ctor_get_uint8(v_config_3257_, sizeof(void*)*3 + 8);
v_solverMode_3264_ = lean_ctor_get_uint8(v_config_3257_, sizeof(void*)*3 + 10);
if (v_graphviz_3263_ == 0)
{
lean_object* v_toCold_3417_; lean_object* v_ref_3418_; 
lean_dec_ref(v_a_3069_);
v_toCold_3417_ = lean_ctor_get(v___y_3081_, 0);
v_ref_3418_ = lean_ctor_get(v___y_3081_, 2);
v___y_3391_ = v___y_3071_;
v___y_3392_ = v___y_3072_;
v___y_3393_ = v___y_3073_;
v___y_3394_ = v___y_3074_;
v___y_3395_ = v___y_3075_;
v___y_3396_ = v___y_3076_;
v___y_3397_ = v___y_3077_;
v___y_3398_ = v___y_3078_;
v___y_3399_ = v___y_3079_;
v___y_3400_ = v___y_3080_;
v___y_3401_ = v___y_3081_;
v_toCold_3402_ = v_toCold_3417_;
v_ref_3403_ = v_ref_3418_;
v___y_3404_ = v___y_3082_;
goto v___jp_3390_;
}
else
{
lean_object* v_toCold_3419_; lean_object* v_ref_3420_; lean_object* v___x_3421_; lean_object* v___x_3422_; lean_object* v___y_3423_; uint8_t v___y_3424_; 
v_toCold_3419_ = lean_ctor_get(v___y_3081_, 0);
v_ref_3420_ = lean_ctor_get(v___y_3081_, 2);
v___x_3421_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10___closed__7, &l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10___closed__7_once, _init_l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10___closed__7);
v___x_3422_ = l_Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7(v_a_3069_);
{
struct lean_results_1 _res = l_IO_FS_writeFile(v___x_3421_, v___x_3422_);
v___y_3423_ = _res.v0;
v___y_3424_ = _res.v1;
}
lean_dec_ref(v___x_3422_);
if (v___y_3424_ == 0)
{
lean_dec(v___y_3423_);
v___y_3391_ = v___y_3071_;
v___y_3392_ = v___y_3072_;
v___y_3393_ = v___y_3073_;
v___y_3394_ = v___y_3074_;
v___y_3395_ = v___y_3075_;
v___y_3396_ = v___y_3076_;
v___y_3397_ = v___y_3077_;
v___y_3398_ = v___y_3078_;
v___y_3399_ = v___y_3079_;
v___y_3400_ = v___y_3080_;
v___y_3401_ = v___y_3081_;
v_toCold_3402_ = v_toCold_3419_;
v_ref_3403_ = v_ref_3420_;
v___y_3404_ = v___y_3082_;
goto v___jp_3390_;
}
else
{
lean_object* v___x_3425_; lean_object* v___x_3426_; lean_object* v___x_3427_; lean_object* v___x_3428_; uint8_t v_tag_3429_; 
lean_dec_ref(v___f_3068_);
lean_dec_ref(v___x_3067_);
lean_dec_ref(v___x_3066_);
lean_dec_ref(v___f_3065_);
lean_dec_ref(v___f_3064_);
lean_dec_ref(v___f_3062_);
lean_dec_ref(v___x_3061_);
lean_dec_ref(v_satExpr_3059_);
lean_dec_ref(v_reflectionResult_3058_);
lean_dec_ref(v_unusedHypotheses_3057_);
lean_dec(v_goal_3056_);
lean_dec_ref(v_aig_3055_);
lean_dec_ref(v_ctx_3054_);
v___x_3425_ = lean_io_error_to_string(v___y_3423_);
v___x_3426_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3426_, 0, v___x_3425_);
v___x_3427_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3427_, 0, v___x_3426_);
lean_inc(v_ref_3420_);
v___x_3428_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3428_, 0, v_ref_3420_);
lean_ctor_set(v___x_3428_, 1, v___x_3427_);
v_tag_3429_ = 1;
struct lean_results_1 _res = {v___x_3428_, v_tag_3429_};
return _res;
}
}
v___jp_3084_:
{
lean_object* v___y_3097_; uint8_t v___y_3098_; 
lean_inc_ref(v___y_3085_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof(v___y_3085_, v_ctx_3054_, v_reflectionResult_3058_, v___y_3093_, v___y_3094_, v___y_3095_, v___y_3096_);
v___y_3097_ = _res.v0;
v___y_3098_ = _res.v1;
}
if (v___y_3098_ == 0)
{
lean_object* v___y_3099_; uint8_t v___y_3100_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_SatAtBVLogical_proveFalse(v_satExpr_3059_, v___y_3097_, v___y_3086_, v___y_3087_, v___y_3088_, v___y_3089_, v___y_3090_, v___y_3091_, v___y_3092_, v___y_3093_, v___y_3094_, v___y_3095_, v___y_3096_);
v___y_3099_ = _res.v0;
v___y_3100_ = _res.v1;
}
if (v___y_3100_ == 0)
{
lean_object* v___y_3101_; uint8_t v___y_3102_; lean_object* v___x_3103_; uint8_t v_tag_3104_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3___redArg(v_goal_3056_, v___y_3099_, v___y_3094_);
v___y_3101_ = _res.v0;
v___y_3102_ = _res.v1;
}
lean_dec(v___y_3101_);
v___x_3103_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3103_, 0, v___y_3085_);
v_tag_3104_ = 0;
struct lean_results_1 _res = {v___x_3103_, v_tag_3104_};
return _res;
}
else
{
uint8_t v_tag_3105_; 
lean_dec_ref(v___y_3085_);
lean_dec(v_goal_3056_);
v_tag_3105_ = 1;
struct lean_results_1 _res = {v___y_3099_, v_tag_3105_};
return _res;
}
}
else
{
uint8_t v_tag_3106_; 
lean_dec_ref(v___y_3085_);
lean_dec_ref(v_satExpr_3059_);
lean_dec(v_goal_3056_);
v_tag_3106_ = 1;
struct lean_results_1 _res = {v___y_3097_, v_tag_3106_};
return _res;
}
}
v___jp_3107_:
{
lean_object* v___y_3110_; uint8_t v___y_3111_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_ReifyM_atomsAssignmentMap___redArg(v___y_3109_);
v___y_3110_ = _res.v0;
v___y_3111_ = _res.v1;
}
if (v___y_3111_ == 0)
{
lean_object* v___x_3112_; lean_object* v___x_3113_; lean_object* v___x_3114_; lean_object* v___x_3115_; lean_object* v___x_3116_; lean_object* v___x_3117_; lean_object* v___x_3118_; uint8_t v_tag_3119_; 
v___x_3112_ = l_Lean_Meta_Tactic_BVDecide_reconstructCounterExample(v_aig_3055_, v___y_3108_, v___y_3110_);
lean_dec(v___y_3110_);
lean_dec_ref(v___y_3108_);
v___x_3113_ = lean_unsigned_to_nat(0u);
v___x_3114_ = lean_array_get_size(v___x_3112_);
v___x_3115_ = l_Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__1(v___x_3112_, v___x_3113_, v___x_3114_);
lean_dec_ref(v___x_3112_);
v___x_3116_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10___closed__0));
v___x_3117_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3117_, 0, v_goal_3056_);
lean_ctor_set(v___x_3117_, 1, v_unusedHypotheses_3057_);
lean_ctor_set(v___x_3117_, 2, v___x_3115_);
lean_ctor_set(v___x_3117_, 3, v___x_3116_);
v___x_3118_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3118_, 0, v___x_3117_);
v_tag_3119_ = 0;
struct lean_results_1 _res = {v___x_3118_, v_tag_3119_};
return _res;
}
else
{
uint8_t v_tag_3120_; 
lean_dec_ref(v___y_3108_);
lean_dec_ref(v_unusedHypotheses_3057_);
lean_dec(v_goal_3056_);
lean_dec_ref(v_aig_3055_);
v_tag_3120_ = 1;
struct lean_results_1 _res = {v___y_3110_, v_tag_3120_};
return _res;
}
}
v___jp_3121_:
{
if (lean_ptr_tag(v___y_3134_) == 0)
{
lean_object* v_a_3135_; 
v_a_3135_ = lean_ctor_get(v___y_3134_, 0);
lean_inc(v_a_3135_);
lean_dec_ref_known(v___y_3134_, 1);
if (lean_obj_tag(v_a_3135_) == 0)
{
lean_object* v_toCold_3136_; lean_object* v_options_3137_; uint8_t v_hasTrace_3138_; 
lean_dec_ref(v_satExpr_3059_);
lean_dec_ref(v_reflectionResult_3058_);
lean_dec_ref(v_ctx_3054_);
v_toCold_3136_ = lean_ctor_get(v___y_3129_, 0);
v_options_3137_ = lean_ctor_get(v_toCold_3136_, 2);
v_hasTrace_3138_ = lean_ctor_get_uint8(v_options_3137_, sizeof(void*)*1);
if (v_hasTrace_3138_ == 0)
{
lean_object* v_a_3139_; 
lean_dec(v___y_3127_);
v_a_3139_ = lean_ctor_get(v_a_3135_, 0);
lean_inc(v_a_3139_);
lean_dec_ref_known(v_a_3135_, 1);
v___y_3108_ = v_a_3139_;
v___y_3109_ = v___y_3128_;
goto v___jp_3107_;
}
else
{
lean_object* v_a_3140_; lean_object* v_inheritedTraceOptions_3141_; lean_object* v___x_3142_; lean_object* v___x_3143_; uint8_t v___x_3144_; 
v_a_3140_ = lean_ctor_get(v_a_3135_, 0);
lean_inc(v_a_3140_);
lean_dec_ref_known(v_a_3135_, 1);
v_inheritedTraceOptions_3141_ = lean_ctor_get(v_toCold_3136_, 11);
v___x_3142_ = ((lean_object*)(l_Lean_Options_set___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl_spec__1___closed__1));
lean_inc(v___y_3127_);
v___x_3143_ = l_Lean_Name_append(v___x_3142_, v___y_3127_);
v___x_3144_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3141_, v_options_3137_, v___x_3143_);
lean_dec(v___x_3143_);
if (v___x_3144_ == 0)
{
lean_dec(v___y_3127_);
v___y_3108_ = v_a_3140_;
v___y_3109_ = v___y_3128_;
goto v___jp_3107_;
}
else
{
lean_object* v___x_3145_; lean_object* v___y_3146_; uint8_t v___y_3147_; 
v___x_3145_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10___closed__2, &l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10___closed__2);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__2___redArg(v___y_3127_, v___x_3145_, v___y_3130_, v___y_3131_, v___y_3129_, v___y_3125_);
v___y_3146_ = _res.v0;
v___y_3147_ = _res.v1;
}
if (v___y_3147_ == 0)
{
lean_dec(v___y_3146_);
v___y_3108_ = v_a_3140_;
v___y_3109_ = v___y_3128_;
goto v___jp_3107_;
}
else
{
uint8_t v_tag_3148_; 
lean_dec(v_a_3140_);
lean_dec_ref(v_unusedHypotheses_3057_);
lean_dec(v_goal_3056_);
lean_dec_ref(v_aig_3055_);
v_tag_3148_ = 1;
struct lean_results_1 _res = {v___y_3146_, v_tag_3148_};
return _res;
}
}
}
}
else
{
lean_object* v_toCold_3149_; lean_object* v_options_3150_; uint8_t v_hasTrace_3151_; 
lean_dec_ref(v_unusedHypotheses_3057_);
lean_dec_ref(v_aig_3055_);
v_toCold_3149_ = lean_ctor_get(v___y_3129_, 0);
v_options_3150_ = lean_ctor_get(v_toCold_3149_, 2);
v_hasTrace_3151_ = lean_ctor_get_uint8(v_options_3150_, sizeof(void*)*1);
if (v_hasTrace_3151_ == 0)
{
lean_object* v_a_3152_; 
lean_dec(v___y_3127_);
v_a_3152_ = lean_ctor_get(v_a_3135_, 0);
lean_inc(v_a_3152_);
lean_dec_ref_known(v_a_3135_, 1);
v___y_3085_ = v_a_3152_;
v___y_3086_ = v___y_3133_;
v___y_3087_ = v___y_3128_;
v___y_3088_ = v___y_3124_;
v___y_3089_ = v___y_3126_;
v___y_3090_ = v___y_3122_;
v___y_3091_ = v___y_3123_;
v___y_3092_ = v___y_3132_;
v___y_3093_ = v___y_3130_;
v___y_3094_ = v___y_3131_;
v___y_3095_ = v___y_3129_;
v___y_3096_ = v___y_3125_;
goto v___jp_3084_;
}
else
{
lean_object* v_a_3153_; lean_object* v_inheritedTraceOptions_3154_; lean_object* v___x_3155_; lean_object* v___x_3156_; uint8_t v___x_3157_; 
v_a_3153_ = lean_ctor_get(v_a_3135_, 0);
lean_inc(v_a_3153_);
lean_dec_ref_known(v_a_3135_, 1);
v_inheritedTraceOptions_3154_ = lean_ctor_get(v_toCold_3149_, 11);
v___x_3155_ = ((lean_object*)(l_Lean_Options_set___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl_spec__1___closed__1));
lean_inc(v___y_3127_);
v___x_3156_ = l_Lean_Name_append(v___x_3155_, v___y_3127_);
v___x_3157_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3154_, v_options_3150_, v___x_3156_);
lean_dec(v___x_3156_);
if (v___x_3157_ == 0)
{
lean_dec(v___y_3127_);
v___y_3085_ = v_a_3153_;
v___y_3086_ = v___y_3133_;
v___y_3087_ = v___y_3128_;
v___y_3088_ = v___y_3124_;
v___y_3089_ = v___y_3126_;
v___y_3090_ = v___y_3122_;
v___y_3091_ = v___y_3123_;
v___y_3092_ = v___y_3132_;
v___y_3093_ = v___y_3130_;
v___y_3094_ = v___y_3131_;
v___y_3095_ = v___y_3129_;
v___y_3096_ = v___y_3125_;
goto v___jp_3084_;
}
else
{
lean_object* v___x_3158_; lean_object* v___y_3159_; uint8_t v___y_3160_; 
v___x_3158_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10___closed__4, &l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10___closed__4_once, _init_l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10___closed__4);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__2___redArg(v___y_3127_, v___x_3158_, v___y_3130_, v___y_3131_, v___y_3129_, v___y_3125_);
v___y_3159_ = _res.v0;
v___y_3160_ = _res.v1;
}
if (v___y_3160_ == 0)
{
lean_dec(v___y_3159_);
v___y_3085_ = v_a_3153_;
v___y_3086_ = v___y_3133_;
v___y_3087_ = v___y_3128_;
v___y_3088_ = v___y_3124_;
v___y_3089_ = v___y_3126_;
v___y_3090_ = v___y_3122_;
v___y_3091_ = v___y_3123_;
v___y_3092_ = v___y_3132_;
v___y_3093_ = v___y_3130_;
v___y_3094_ = v___y_3131_;
v___y_3095_ = v___y_3129_;
v___y_3096_ = v___y_3125_;
goto v___jp_3084_;
}
else
{
uint8_t v_tag_3161_; 
lean_dec(v_a_3153_);
lean_dec_ref(v_satExpr_3059_);
lean_dec_ref(v_reflectionResult_3058_);
lean_dec(v_goal_3056_);
lean_dec_ref(v_ctx_3054_);
v_tag_3161_ = 1;
struct lean_results_1 _res = {v___y_3159_, v_tag_3161_};
return _res;
}
}
}
}
}
else
{
lean_object* v_a_3162_; uint8_t v_tag_3163_; 
lean_dec(v___y_3127_);
lean_dec_ref(v_satExpr_3059_);
lean_dec_ref(v_reflectionResult_3058_);
lean_dec_ref(v_unusedHypotheses_3057_);
lean_dec(v_goal_3056_);
lean_dec_ref(v_aig_3055_);
lean_dec_ref(v_ctx_3054_);
v_a_3162_ = lean_ctor_get(v___y_3134_, 0);
lean_inc(v_a_3162_);
lean_dec_ref_known(v___y_3134_, 1);
v_tag_3163_ = 1;
struct lean_results_1 _res = {v_a_3162_, v_tag_3163_};
return _res;
}
}
v___jp_3164_:
{
lean_object* v___x_3183_; double v___x_3184_; double v___x_3185_; lean_object* v___x_3186_; lean_object* v___x_3187_; lean_object* v___x_3188_; lean_object* v___x_3189_; lean_object* v___x_3190_; 
v___x_3183_ = lean_io_get_num_heartbeats();
v___x_3184_ = lean_float_of_nat(v___y_3169_);
lean_dec(v___y_3169_);
v___x_3185_ = lean_float_of_nat(v___x_3183_);
lean_dec(v___x_3183_);
v___x_3186_ = lean_box_float(v___x_3184_);
v___x_3187_ = lean_box_float(v___x_3185_);
v___x_3188_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3188_, 0, v___x_3186_);
lean_ctor_set(v___x_3188_, 1, v___x_3187_);
v___x_3189_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3189_, 0, v_a_3182_);
lean_ctor_set(v___x_3189_, 1, v___x_3188_);
lean_inc(v___y_3175_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__5(v___y_3175_, v___x_3060_, v___x_3061_, v___y_3171_, v___y_3168_, v___y_3166_, v___f_3062_, v___x_3189_, v___y_3170_, v___y_3181_, v___y_3176_, v___y_3173_, v___y_3174_, v___y_3165_, v___y_3167_, v___y_3180_, v___y_3179_, v___y_3178_, v___y_3177_, v___y_3172_);
v___x_3190_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3190_, 0, _res.v0);
}
v___y_3122_ = v___y_3165_;
v___y_3123_ = v___y_3167_;
v___y_3124_ = v___y_3173_;
v___y_3125_ = v___y_3172_;
v___y_3126_ = v___y_3174_;
v___y_3127_ = v___y_3175_;
v___y_3128_ = v___y_3176_;
v___y_3129_ = v___y_3177_;
v___y_3130_ = v___y_3179_;
v___y_3131_ = v___y_3178_;
v___y_3132_ = v___y_3180_;
v___y_3133_ = v___y_3181_;
v___y_3134_ = v___x_3190_;
goto v___jp_3121_;
}
v___jp_3191_:
{
lean_object* v___x_3210_; double v___x_3211_; double v___x_3212_; double v___x_3213_; double v___x_3214_; double v___x_3215_; lean_object* v___x_3216_; lean_object* v___x_3217_; lean_object* v___x_3218_; lean_object* v___x_3219_; lean_object* v___x_3220_; 
v___x_3210_ = lean_io_mono_nanos_now();
v___x_3211_ = lean_float_of_nat(v___y_3206_);
lean_dec(v___y_3206_);
v___x_3212_ = lean_float_of_bits(4741671816366391296ULL);
v___x_3213_ = lean_float_div(v___x_3211_, v___x_3212_);
v___x_3214_ = lean_float_of_nat(v___x_3210_);
lean_dec(v___x_3210_);
v___x_3215_ = lean_float_div(v___x_3214_, v___x_3212_);
v___x_3216_ = lean_box_float(v___x_3213_);
v___x_3217_ = lean_box_float(v___x_3215_);
v___x_3218_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3218_, 0, v___x_3216_);
lean_ctor_set(v___x_3218_, 1, v___x_3217_);
v___x_3219_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3219_, 0, v_a_3209_);
lean_ctor_set(v___x_3219_, 1, v___x_3218_);
lean_inc(v___y_3201_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__5(v___y_3201_, v___x_3060_, v___x_3061_, v___y_3197_, v___y_3195_, v___y_3193_, v___f_3062_, v___x_3219_, v___y_3196_, v___y_3208_, v___y_3202_, v___y_3199_, v___y_3200_, v___y_3192_, v___y_3194_, v___y_3207_, v___y_3205_, v___y_3204_, v___y_3203_, v___y_3198_);
v___x_3220_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3220_, 0, _res.v0);
}
v___y_3122_ = v___y_3192_;
v___y_3123_ = v___y_3194_;
v___y_3124_ = v___y_3199_;
v___y_3125_ = v___y_3198_;
v___y_3126_ = v___y_3200_;
v___y_3127_ = v___y_3201_;
v___y_3128_ = v___y_3202_;
v___y_3129_ = v___y_3203_;
v___y_3130_ = v___y_3205_;
v___y_3131_ = v___y_3204_;
v___y_3132_ = v___y_3207_;
v___y_3133_ = v___y_3208_;
v___y_3134_ = v___x_3220_;
goto v___jp_3121_;
}
v___jp_3221_:
{
lean_object* v___y_3244_; uint8_t v___y_3245_; uint8_t v___x_3246_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__4___redArg(v___y_3231_);
v___y_3244_ = _res.v0;
v___y_3245_ = _res.v1;
}
v___x_3246_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__1(v___y_3228_, v___x_3063_);
if (v___x_3246_ == 0)
{
lean_object* v___x_3247_; lean_object* v___y_3248_; uint8_t v___y_3249_; 
v___x_3247_ = lean_io_mono_nanos_now();
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_runExternal(v___y_3237_, v___y_3222_, v___y_3233_, v___y_3226_, v___y_3229_, v___y_3242_, v___y_3232_, v___y_3240_, v___y_3231_);
v___y_3248_ = _res.v0;
v___y_3249_ = _res.v1;
}
if (v___y_3249_ == 0)
{
lean_object* v___x_3250_; 
v___x_3250_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3250_, 0, v___y_3248_);
v___y_3192_ = v___y_3223_;
v___y_3193_ = v___y_3244_;
v___y_3194_ = v___y_3224_;
v___y_3195_ = v___y_3225_;
v___y_3196_ = v___y_3227_;
v___y_3197_ = v___y_3228_;
v___y_3198_ = v___y_3231_;
v___y_3199_ = v___y_3230_;
v___y_3200_ = v___y_3234_;
v___y_3201_ = v___y_3235_;
v___y_3202_ = v___y_3236_;
v___y_3203_ = v___y_3240_;
v___y_3204_ = v___y_3239_;
v___y_3205_ = v___y_3238_;
v___y_3206_ = v___x_3247_;
v___y_3207_ = v___y_3241_;
v___y_3208_ = v___y_3243_;
v_a_3209_ = v___x_3250_;
goto v___jp_3191_;
}
else
{
lean_object* v___x_3251_; 
v___x_3251_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3251_, 0, v___y_3248_);
v___y_3192_ = v___y_3223_;
v___y_3193_ = v___y_3244_;
v___y_3194_ = v___y_3224_;
v___y_3195_ = v___y_3225_;
v___y_3196_ = v___y_3227_;
v___y_3197_ = v___y_3228_;
v___y_3198_ = v___y_3231_;
v___y_3199_ = v___y_3230_;
v___y_3200_ = v___y_3234_;
v___y_3201_ = v___y_3235_;
v___y_3202_ = v___y_3236_;
v___y_3203_ = v___y_3240_;
v___y_3204_ = v___y_3239_;
v___y_3205_ = v___y_3238_;
v___y_3206_ = v___x_3247_;
v___y_3207_ = v___y_3241_;
v___y_3208_ = v___y_3243_;
v_a_3209_ = v___x_3251_;
goto v___jp_3191_;
}
}
else
{
lean_object* v___x_3252_; lean_object* v___y_3253_; uint8_t v___y_3254_; 
v___x_3252_ = lean_io_get_num_heartbeats();
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_runExternal(v___y_3237_, v___y_3222_, v___y_3233_, v___y_3226_, v___y_3229_, v___y_3242_, v___y_3232_, v___y_3240_, v___y_3231_);
v___y_3253_ = _res.v0;
v___y_3254_ = _res.v1;
}
if (v___y_3254_ == 0)
{
lean_object* v___x_3255_; 
v___x_3255_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3255_, 0, v___y_3253_);
v___y_3165_ = v___y_3223_;
v___y_3166_ = v___y_3244_;
v___y_3167_ = v___y_3224_;
v___y_3168_ = v___y_3225_;
v___y_3169_ = v___x_3252_;
v___y_3170_ = v___y_3227_;
v___y_3171_ = v___y_3228_;
v___y_3172_ = v___y_3231_;
v___y_3173_ = v___y_3230_;
v___y_3174_ = v___y_3234_;
v___y_3175_ = v___y_3235_;
v___y_3176_ = v___y_3236_;
v___y_3177_ = v___y_3240_;
v___y_3178_ = v___y_3239_;
v___y_3179_ = v___y_3238_;
v___y_3180_ = v___y_3241_;
v___y_3181_ = v___y_3243_;
v_a_3182_ = v___x_3255_;
goto v___jp_3164_;
}
else
{
lean_object* v___x_3256_; 
v___x_3256_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3256_, 0, v___y_3253_);
v___y_3165_ = v___y_3223_;
v___y_3166_ = v___y_3244_;
v___y_3167_ = v___y_3224_;
v___y_3168_ = v___y_3225_;
v___y_3169_ = v___x_3252_;
v___y_3170_ = v___y_3227_;
v___y_3171_ = v___y_3228_;
v___y_3172_ = v___y_3231_;
v___y_3173_ = v___y_3230_;
v___y_3174_ = v___y_3234_;
v___y_3175_ = v___y_3235_;
v___y_3176_ = v___y_3236_;
v___y_3177_ = v___y_3240_;
v___y_3178_ = v___y_3239_;
v___y_3179_ = v___y_3238_;
v___y_3180_ = v___y_3241_;
v___y_3181_ = v___y_3243_;
v_a_3182_ = v___x_3256_;
goto v___jp_3164_;
}
}
}
v___jp_3265_:
{
if (lean_ptr_tag(v___y_3279_) == 0)
{
lean_object* v_toCold_3280_; lean_object* v_options_3281_; uint8_t v_hasTrace_3282_; 
v_toCold_3280_ = lean_ctor_get(v___y_3274_, 0);
v_options_3281_ = lean_ctor_get(v_toCold_3280_, 2);
v_hasTrace_3282_ = lean_ctor_get_uint8(v_options_3281_, sizeof(void*)*1);
if (v_hasTrace_3282_ == 0)
{
lean_object* v_a_3283_; lean_object* v___x_3284_; 
lean_dec_ref(v___f_3062_);
lean_dec_ref(v___x_3061_);
v_a_3283_ = lean_ctor_get(v___y_3279_, 0);
lean_inc(v_a_3283_);
lean_dec_ref_known(v___y_3279_, 1);
lean_inc(v_timeout_3260_);
lean_inc_ref(v_lratPath_3259_);
lean_inc_ref(v_solver_3258_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_runExternal(v_a_3283_, v_solver_3258_, v_lratPath_3259_, v_trimProofs_3261_, v_timeout_3260_, v_binaryProofs_3262_, v_solverMode_3264_, v___y_3274_, v___y_3269_);
v___x_3284_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3284_, 0, _res.v0);
}
v___y_3122_ = v___y_3266_;
v___y_3123_ = v___y_3267_;
v___y_3124_ = v___y_3270_;
v___y_3125_ = v___y_3269_;
v___y_3126_ = v___y_3271_;
v___y_3127_ = v___y_3272_;
v___y_3128_ = v___y_3273_;
v___y_3129_ = v___y_3274_;
v___y_3130_ = v___y_3275_;
v___y_3131_ = v___y_3276_;
v___y_3132_ = v___y_3277_;
v___y_3133_ = v___y_3278_;
v___y_3134_ = v___x_3284_;
goto v___jp_3121_;
}
else
{
lean_object* v_a_3285_; lean_object* v_inheritedTraceOptions_3286_; lean_object* v___x_3287_; lean_object* v___x_3288_; uint8_t v___x_3289_; 
v_a_3285_ = lean_ctor_get(v___y_3279_, 0);
lean_inc(v_a_3285_);
lean_dec_ref_known(v___y_3279_, 1);
v_inheritedTraceOptions_3286_ = lean_ctor_get(v_toCold_3280_, 11);
v___x_3287_ = ((lean_object*)(l_Lean_Options_set___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl_spec__1___closed__1));
lean_inc(v___y_3272_);
v___x_3288_ = l_Lean_Name_append(v___x_3287_, v___y_3272_);
v___x_3289_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3286_, v_options_3281_, v___x_3288_);
lean_dec(v___x_3288_);
if (v___x_3289_ == 0)
{
lean_object* v___x_3290_; uint8_t v___x_3291_; 
v___x_3290_ = l_Lean_trace_profiler;
v___x_3291_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__1(v_options_3281_, v___x_3290_);
if (v___x_3291_ == 0)
{
lean_object* v___x_3292_; 
lean_dec_ref(v___f_3062_);
lean_dec_ref(v___x_3061_);
lean_inc(v_timeout_3260_);
lean_inc_ref(v_lratPath_3259_);
lean_inc_ref(v_solver_3258_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_runExternal(v_a_3285_, v_solver_3258_, v_lratPath_3259_, v_trimProofs_3261_, v_timeout_3260_, v_binaryProofs_3262_, v_solverMode_3264_, v___y_3274_, v___y_3269_);
v___x_3292_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3292_, 0, _res.v0);
}
v___y_3122_ = v___y_3266_;
v___y_3123_ = v___y_3267_;
v___y_3124_ = v___y_3270_;
v___y_3125_ = v___y_3269_;
v___y_3126_ = v___y_3271_;
v___y_3127_ = v___y_3272_;
v___y_3128_ = v___y_3273_;
v___y_3129_ = v___y_3274_;
v___y_3130_ = v___y_3275_;
v___y_3131_ = v___y_3276_;
v___y_3132_ = v___y_3277_;
v___y_3133_ = v___y_3278_;
v___y_3134_ = v___x_3292_;
goto v___jp_3121_;
}
else
{
lean_inc_ref(v_lratPath_3259_);
lean_inc(v_timeout_3260_);
lean_inc_ref(v_solver_3258_);
v___y_3222_ = v_solver_3258_;
v___y_3223_ = v___y_3266_;
v___y_3224_ = v___y_3267_;
v___y_3225_ = v___x_3289_;
v___y_3226_ = v_trimProofs_3261_;
v___y_3227_ = v___y_3268_;
v___y_3228_ = v_options_3281_;
v___y_3229_ = v_timeout_3260_;
v___y_3230_ = v___y_3270_;
v___y_3231_ = v___y_3269_;
v___y_3232_ = v_solverMode_3264_;
v___y_3233_ = v_lratPath_3259_;
v___y_3234_ = v___y_3271_;
v___y_3235_ = v___y_3272_;
v___y_3236_ = v___y_3273_;
v___y_3237_ = v_a_3285_;
v___y_3238_ = v___y_3275_;
v___y_3239_ = v___y_3276_;
v___y_3240_ = v___y_3274_;
v___y_3241_ = v___y_3277_;
v___y_3242_ = v_binaryProofs_3262_;
v___y_3243_ = v___y_3278_;
goto v___jp_3221_;
}
}
else
{
lean_inc_ref(v_lratPath_3259_);
lean_inc(v_timeout_3260_);
lean_inc_ref(v_solver_3258_);
v___y_3222_ = v_solver_3258_;
v___y_3223_ = v___y_3266_;
v___y_3224_ = v___y_3267_;
v___y_3225_ = v___x_3289_;
v___y_3226_ = v_trimProofs_3261_;
v___y_3227_ = v___y_3268_;
v___y_3228_ = v_options_3281_;
v___y_3229_ = v_timeout_3260_;
v___y_3230_ = v___y_3270_;
v___y_3231_ = v___y_3269_;
v___y_3232_ = v_solverMode_3264_;
v___y_3233_ = v_lratPath_3259_;
v___y_3234_ = v___y_3271_;
v___y_3235_ = v___y_3272_;
v___y_3236_ = v___y_3273_;
v___y_3237_ = v_a_3285_;
v___y_3238_ = v___y_3275_;
v___y_3239_ = v___y_3276_;
v___y_3240_ = v___y_3274_;
v___y_3241_ = v___y_3277_;
v___y_3242_ = v_binaryProofs_3262_;
v___y_3243_ = v___y_3278_;
goto v___jp_3221_;
}
}
}
else
{
lean_object* v_a_3293_; uint8_t v_tag_3294_; 
lean_dec(v___y_3272_);
lean_dec_ref(v___f_3062_);
lean_dec_ref(v___x_3061_);
lean_dec_ref(v_satExpr_3059_);
lean_dec_ref(v_reflectionResult_3058_);
lean_dec_ref(v_unusedHypotheses_3057_);
lean_dec(v_goal_3056_);
lean_dec_ref(v_aig_3055_);
lean_dec_ref(v_ctx_3054_);
v_a_3293_ = lean_ctor_get(v___y_3279_, 0);
lean_inc(v_a_3293_);
lean_dec_ref_known(v___y_3279_, 1);
v_tag_3294_ = 1;
struct lean_results_1 _res = {v_a_3293_, v_tag_3294_};
return _res;
}
}
v___jp_3295_:
{
lean_object* v___x_3314_; double v___x_3315_; double v___x_3316_; double v___x_3317_; double v___x_3318_; double v___x_3319_; lean_object* v___x_3320_; lean_object* v___x_3321_; lean_object* v___x_3322_; lean_object* v___x_3323_; lean_object* v___x_3324_; 
v___x_3314_ = lean_io_mono_nanos_now();
v___x_3315_ = lean_float_of_nat(v___y_3296_);
lean_dec(v___y_3296_);
v___x_3316_ = lean_float_of_bits(4741671816366391296ULL);
v___x_3317_ = lean_float_div(v___x_3315_, v___x_3316_);
v___x_3318_ = lean_float_of_nat(v___x_3314_);
lean_dec(v___x_3314_);
v___x_3319_ = lean_float_div(v___x_3318_, v___x_3316_);
v___x_3320_ = lean_box_float(v___x_3317_);
v___x_3321_ = lean_box_float(v___x_3319_);
v___x_3322_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3322_, 0, v___x_3320_);
lean_ctor_set(v___x_3322_, 1, v___x_3321_);
v___x_3323_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3323_, 0, v_a_3313_);
lean_ctor_set(v___x_3323_, 1, v___x_3322_);
lean_inc_ref(v___x_3061_);
lean_inc(v___y_3305_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__6(v___y_3305_, v___x_3060_, v___x_3061_, v___y_3303_, v___y_3297_, v___y_3311_, v___f_3064_, v___x_3323_, v___y_3300_, v___y_3312_, v___y_3306_, v___y_3302_, v___y_3304_, v___y_3298_, v___y_3299_, v___y_3310_, v___y_3309_, v___y_3308_, v___y_3307_, v___y_3301_);
v___x_3324_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3324_, 0, _res.v0);
}
v___y_3266_ = v___y_3298_;
v___y_3267_ = v___y_3299_;
v___y_3268_ = v___y_3300_;
v___y_3269_ = v___y_3301_;
v___y_3270_ = v___y_3302_;
v___y_3271_ = v___y_3304_;
v___y_3272_ = v___y_3305_;
v___y_3273_ = v___y_3306_;
v___y_3274_ = v___y_3307_;
v___y_3275_ = v___y_3309_;
v___y_3276_ = v___y_3308_;
v___y_3277_ = v___y_3310_;
v___y_3278_ = v___y_3312_;
v___y_3279_ = v___x_3324_;
goto v___jp_3265_;
}
v___jp_3325_:
{
lean_object* v___x_3344_; double v___x_3345_; double v___x_3346_; lean_object* v___x_3347_; lean_object* v___x_3348_; lean_object* v___x_3349_; lean_object* v___x_3350_; lean_object* v___x_3351_; 
v___x_3344_ = lean_io_get_num_heartbeats();
v___x_3345_ = lean_float_of_nat(v___y_3330_);
lean_dec(v___y_3330_);
v___x_3346_ = lean_float_of_nat(v___x_3344_);
lean_dec(v___x_3344_);
v___x_3347_ = lean_box_float(v___x_3345_);
v___x_3348_ = lean_box_float(v___x_3346_);
v___x_3349_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3349_, 0, v___x_3347_);
lean_ctor_set(v___x_3349_, 1, v___x_3348_);
v___x_3350_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3350_, 0, v_a_3343_);
lean_ctor_set(v___x_3350_, 1, v___x_3349_);
lean_inc_ref(v___x_3061_);
lean_inc(v___y_3335_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__6(v___y_3335_, v___x_3060_, v___x_3061_, v___y_3333_, v___y_3326_, v___y_3341_, v___f_3064_, v___x_3350_, v___y_3329_, v___y_3342_, v___y_3336_, v___y_3332_, v___y_3334_, v___y_3327_, v___y_3328_, v___y_3340_, v___y_3339_, v___y_3338_, v___y_3337_, v___y_3331_);
v___x_3351_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3351_, 0, _res.v0);
}
v___y_3266_ = v___y_3327_;
v___y_3267_ = v___y_3328_;
v___y_3268_ = v___y_3329_;
v___y_3269_ = v___y_3331_;
v___y_3270_ = v___y_3332_;
v___y_3271_ = v___y_3334_;
v___y_3272_ = v___y_3335_;
v___y_3273_ = v___y_3336_;
v___y_3274_ = v___y_3337_;
v___y_3275_ = v___y_3339_;
v___y_3276_ = v___y_3338_;
v___y_3277_ = v___y_3340_;
v___y_3278_ = v___y_3342_;
v___y_3279_ = v___x_3351_;
goto v___jp_3265_;
}
v___jp_3352_:
{
lean_object* v___y_3369_; uint8_t v___y_3370_; uint8_t v___x_3371_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__4___redArg(v___y_3359_);
v___y_3369_ = _res.v0;
v___y_3370_ = _res.v1;
}
v___x_3371_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__1(v___y_3360_, v___x_3063_);
if (v___x_3371_ == 0)
{
lean_object* v___x_3372_; lean_object* v___y_3373_; uint8_t v___y_3374_; 
v___x_3372_ = lean_io_mono_nanos_now();
{
struct lean_results_1 _res = l_IO_lazyPure___redArg(v___f_3065_);
v___y_3373_ = _res.v0;
v___y_3374_ = _res.v1;
}
if (v___y_3374_ == 0)
{
lean_object* v___x_3375_; 
v___x_3375_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3375_, 0, v___y_3373_);
v___y_3296_ = v___x_3372_;
v___y_3297_ = v___y_3354_;
v___y_3298_ = v___y_3355_;
v___y_3299_ = v___y_3356_;
v___y_3300_ = v___y_3357_;
v___y_3301_ = v___y_3359_;
v___y_3302_ = v___y_3358_;
v___y_3303_ = v___y_3360_;
v___y_3304_ = v___y_3361_;
v___y_3305_ = v___y_3362_;
v___y_3306_ = v___y_3363_;
v___y_3307_ = v___y_3366_;
v___y_3308_ = v___y_3365_;
v___y_3309_ = v___y_3364_;
v___y_3310_ = v___y_3367_;
v___y_3311_ = v___y_3369_;
v___y_3312_ = v___y_3368_;
v_a_3313_ = v___x_3375_;
goto v___jp_3295_;
}
else
{
lean_object* v___x_3376_; lean_object* v___x_3377_; lean_object* v___x_3378_; lean_object* v___x_3379_; lean_object* v___x_3380_; 
v___x_3376_ = lean_io_error_to_string(v___y_3373_);
v___x_3377_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3377_, 0, v___x_3376_);
v___x_3378_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3378_, 0, v___x_3377_);
lean_inc(v___y_3353_);
v___x_3379_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3379_, 0, v___y_3353_);
lean_ctor_set(v___x_3379_, 1, v___x_3378_);
v___x_3380_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3380_, 0, v___x_3379_);
v___y_3296_ = v___x_3372_;
v___y_3297_ = v___y_3354_;
v___y_3298_ = v___y_3355_;
v___y_3299_ = v___y_3356_;
v___y_3300_ = v___y_3357_;
v___y_3301_ = v___y_3359_;
v___y_3302_ = v___y_3358_;
v___y_3303_ = v___y_3360_;
v___y_3304_ = v___y_3361_;
v___y_3305_ = v___y_3362_;
v___y_3306_ = v___y_3363_;
v___y_3307_ = v___y_3366_;
v___y_3308_ = v___y_3365_;
v___y_3309_ = v___y_3364_;
v___y_3310_ = v___y_3367_;
v___y_3311_ = v___y_3369_;
v___y_3312_ = v___y_3368_;
v_a_3313_ = v___x_3380_;
goto v___jp_3295_;
}
}
else
{
lean_object* v___x_3381_; lean_object* v___y_3382_; uint8_t v___y_3383_; 
v___x_3381_ = lean_io_get_num_heartbeats();
{
struct lean_results_1 _res = l_IO_lazyPure___redArg(v___f_3065_);
v___y_3382_ = _res.v0;
v___y_3383_ = _res.v1;
}
if (v___y_3383_ == 0)
{
lean_object* v___x_3384_; 
v___x_3384_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3384_, 0, v___y_3382_);
v___y_3326_ = v___y_3354_;
v___y_3327_ = v___y_3355_;
v___y_3328_ = v___y_3356_;
v___y_3329_ = v___y_3357_;
v___y_3330_ = v___x_3381_;
v___y_3331_ = v___y_3359_;
v___y_3332_ = v___y_3358_;
v___y_3333_ = v___y_3360_;
v___y_3334_ = v___y_3361_;
v___y_3335_ = v___y_3362_;
v___y_3336_ = v___y_3363_;
v___y_3337_ = v___y_3366_;
v___y_3338_ = v___y_3365_;
v___y_3339_ = v___y_3364_;
v___y_3340_ = v___y_3367_;
v___y_3341_ = v___y_3369_;
v___y_3342_ = v___y_3368_;
v_a_3343_ = v___x_3384_;
goto v___jp_3325_;
}
else
{
lean_object* v___x_3385_; lean_object* v___x_3386_; lean_object* v___x_3387_; lean_object* v___x_3388_; lean_object* v___x_3389_; 
v___x_3385_ = lean_io_error_to_string(v___y_3382_);
v___x_3386_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3386_, 0, v___x_3385_);
v___x_3387_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3387_, 0, v___x_3386_);
lean_inc(v___y_3353_);
v___x_3388_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3388_, 0, v___y_3353_);
lean_ctor_set(v___x_3388_, 1, v___x_3387_);
v___x_3389_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3389_, 0, v___x_3388_);
v___y_3326_ = v___y_3354_;
v___y_3327_ = v___y_3355_;
v___y_3328_ = v___y_3356_;
v___y_3329_ = v___y_3357_;
v___y_3330_ = v___x_3381_;
v___y_3331_ = v___y_3359_;
v___y_3332_ = v___y_3358_;
v___y_3333_ = v___y_3360_;
v___y_3334_ = v___y_3361_;
v___y_3335_ = v___y_3362_;
v___y_3336_ = v___y_3363_;
v___y_3337_ = v___y_3366_;
v___y_3338_ = v___y_3365_;
v___y_3339_ = v___y_3364_;
v___y_3340_ = v___y_3367_;
v___y_3341_ = v___y_3369_;
v___y_3342_ = v___y_3368_;
v_a_3343_ = v___x_3389_;
goto v___jp_3325_;
}
}
}
v___jp_3390_:
{
lean_object* v_options_3405_; lean_object* v_inheritedTraceOptions_3406_; uint8_t v_hasTrace_3407_; lean_object* v___x_3408_; lean_object* v___x_3409_; 
v_options_3405_ = lean_ctor_get(v_toCold_3402_, 2);
v_inheritedTraceOptions_3406_ = lean_ctor_get(v_toCold_3402_, 11);
v_hasTrace_3407_ = lean_ctor_get_uint8(v_options_3405_, sizeof(void*)*1);
v___x_3408_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__2));
v___x_3409_ = l_Lean_Name_mkStr3(v___x_3066_, v___x_3067_, v___x_3408_);
if (v_hasTrace_3407_ == 0)
{
lean_object* v___x_3410_; 
lean_dec_ref(v___f_3065_);
lean_dec_ref(v___f_3064_);
lean_inc(v___y_3404_);
lean_inc_ref(v___y_3401_);
lean_inc(v___y_3400_);
lean_inc_ref(v___y_3399_);
lean_inc(v___y_3398_);
lean_inc_ref(v___y_3397_);
lean_inc(v___y_3396_);
lean_inc_ref(v___y_3395_);
lean_inc(v___y_3394_);
lean_inc(v___y_3393_);
lean_inc_ref(v___y_3392_);
v___x_3410_ = lean_apply_12(v___f_3068_, v___y_3392_, v___y_3393_, v___y_3394_, v___y_3395_, v___y_3396_, v___y_3397_, v___y_3398_, v___y_3399_, v___y_3400_, v___y_3401_, v___y_3404_, lean_box(0));
v___y_3266_ = v___y_3396_;
v___y_3267_ = v___y_3397_;
v___y_3268_ = v___y_3391_;
v___y_3269_ = v___y_3404_;
v___y_3270_ = v___y_3394_;
v___y_3271_ = v___y_3395_;
v___y_3272_ = v___x_3409_;
v___y_3273_ = v___y_3393_;
v___y_3274_ = v___y_3401_;
v___y_3275_ = v___y_3399_;
v___y_3276_ = v___y_3400_;
v___y_3277_ = v___y_3398_;
v___y_3278_ = v___y_3392_;
v___y_3279_ = v___x_3410_;
goto v___jp_3265_;
}
else
{
lean_object* v___x_3411_; lean_object* v___x_3412_; uint8_t v___x_3413_; 
v___x_3411_ = ((lean_object*)(l_Lean_Options_set___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl_spec__1___closed__1));
lean_inc(v___x_3409_);
v___x_3412_ = l_Lean_Name_append(v___x_3411_, v___x_3409_);
v___x_3413_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3406_, v_options_3405_, v___x_3412_);
lean_dec(v___x_3412_);
if (v___x_3413_ == 0)
{
lean_object* v___x_3414_; uint8_t v___x_3415_; 
v___x_3414_ = l_Lean_trace_profiler;
v___x_3415_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__1(v_options_3405_, v___x_3414_);
if (v___x_3415_ == 0)
{
lean_object* v___x_3416_; 
lean_dec_ref(v___f_3065_);
lean_dec_ref(v___f_3064_);
lean_inc(v___y_3404_);
lean_inc_ref(v___y_3401_);
lean_inc(v___y_3400_);
lean_inc_ref(v___y_3399_);
lean_inc(v___y_3398_);
lean_inc_ref(v___y_3397_);
lean_inc(v___y_3396_);
lean_inc_ref(v___y_3395_);
lean_inc(v___y_3394_);
lean_inc(v___y_3393_);
lean_inc_ref(v___y_3392_);
v___x_3416_ = lean_apply_12(v___f_3068_, v___y_3392_, v___y_3393_, v___y_3394_, v___y_3395_, v___y_3396_, v___y_3397_, v___y_3398_, v___y_3399_, v___y_3400_, v___y_3401_, v___y_3404_, lean_box(0));
v___y_3266_ = v___y_3396_;
v___y_3267_ = v___y_3397_;
v___y_3268_ = v___y_3391_;
v___y_3269_ = v___y_3404_;
v___y_3270_ = v___y_3394_;
v___y_3271_ = v___y_3395_;
v___y_3272_ = v___x_3409_;
v___y_3273_ = v___y_3393_;
v___y_3274_ = v___y_3401_;
v___y_3275_ = v___y_3399_;
v___y_3276_ = v___y_3400_;
v___y_3277_ = v___y_3398_;
v___y_3278_ = v___y_3392_;
v___y_3279_ = v___x_3416_;
goto v___jp_3265_;
}
else
{
lean_dec_ref(v___f_3068_);
v___y_3353_ = v_ref_3403_;
v___y_3354_ = v___x_3413_;
v___y_3355_ = v___y_3396_;
v___y_3356_ = v___y_3397_;
v___y_3357_ = v___y_3391_;
v___y_3358_ = v___y_3394_;
v___y_3359_ = v___y_3404_;
v___y_3360_ = v_options_3405_;
v___y_3361_ = v___y_3395_;
v___y_3362_ = v___x_3409_;
v___y_3363_ = v___y_3393_;
v___y_3364_ = v___y_3399_;
v___y_3365_ = v___y_3400_;
v___y_3366_ = v___y_3401_;
v___y_3367_ = v___y_3398_;
v___y_3368_ = v___y_3392_;
goto v___jp_3352_;
}
}
else
{
lean_dec_ref(v___f_3068_);
v___y_3353_ = v_ref_3403_;
v___y_3354_ = v___x_3413_;
v___y_3355_ = v___y_3396_;
v___y_3356_ = v___y_3397_;
v___y_3357_ = v___y_3391_;
v___y_3358_ = v___y_3394_;
v___y_3359_ = v___y_3404_;
v___y_3360_ = v_options_3405_;
v___y_3361_ = v___y_3395_;
v___y_3362_ = v___x_3409_;
v___y_3363_ = v___y_3393_;
v___y_3364_ = v___y_3399_;
v___y_3365_ = v___y_3400_;
v___y_3366_ = v___y_3401_;
v___y_3367_ = v___y_3398_;
v___y_3368_ = v___y_3392_;
goto v___jp_3352_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__13___boxed(lean_object** _args){
lean_object* v_ctx_3430_ = _args[0];
lean_object* v_aig_3431_ = _args[1];
lean_object* v_goal_3432_ = _args[2];
lean_object* v_unusedHypotheses_3433_ = _args[3];
lean_object* v_reflectionResult_3434_ = _args[4];
lean_object* v_satExpr_3435_ = _args[5];
lean_object* v___x_3436_ = _args[6];
lean_object* v___x_3437_ = _args[7];
lean_object* v___f_3438_ = _args[8];
lean_object* v___x_3439_ = _args[9];
lean_object* v___f_3440_ = _args[10];
lean_object* v___f_3441_ = _args[11];
lean_object* v___x_3442_ = _args[12];
lean_object* v___x_3443_ = _args[13];
lean_object* v___f_3444_ = _args[14];
lean_object* v_a_3445_ = _args[15];
lean_object* v_____r_3446_ = _args[16];
lean_object* v___y_3447_ = _args[17];
lean_object* v___y_3448_ = _args[18];
lean_object* v___y_3449_ = _args[19];
lean_object* v___y_3450_ = _args[20];
lean_object* v___y_3451_ = _args[21];
lean_object* v___y_3452_ = _args[22];
lean_object* v___y_3453_ = _args[23];
lean_object* v___y_3454_ = _args[24];
lean_object* v___y_3455_ = _args[25];
lean_object* v___y_3456_ = _args[26];
lean_object* v___y_3457_ = _args[27];
lean_object* v___y_3458_ = _args[28];
lean_object* v___y_3459_ = _args[29];
_start:
{
uint8_t v___x_630942__boxed_3460_; lean_object* v_res_3461_; 
v___x_630942__boxed_3460_ = lean_unbox(v___x_3436_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__13(v_ctx_3430_, v_aig_3431_, v_goal_3432_, v_unusedHypotheses_3433_, v_reflectionResult_3434_, v_satExpr_3435_, v___x_630942__boxed_3460_, v___x_3437_, v___f_3438_, v___x_3439_, v___f_3440_, v___f_3441_, v___x_3442_, v___x_3443_, v___f_3444_, v_a_3445_, v_____r_3446_, v___y_3447_, v___y_3448_, v___y_3449_, v___y_3450_, v___y_3451_, v___y_3452_, v___y_3453_, v___y_3454_, v___y_3455_, v___y_3456_, v___y_3457_, v___y_3458_);
v_res_3461_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3461_, 0, _res.v0);
}
lean_dec(v___y_3458_);
lean_dec_ref(v___y_3457_);
lean_dec(v___y_3456_);
lean_dec_ref(v___y_3455_);
lean_dec(v___y_3454_);
lean_dec_ref(v___y_3453_);
lean_dec(v___y_3452_);
lean_dec_ref(v___y_3451_);
lean_dec(v___y_3450_);
lean_dec(v___y_3449_);
lean_dec_ref(v___y_3448_);
lean_dec(v___y_3447_);
lean_dec_ref(v___x_3439_);
return v_res_3461_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__9_spec__21(lean_object* v_e_3462_){
_start:
{
if (lean_ptr_tag(v_e_3462_) == 0)
{
uint8_t v___x_3463_; 
v___x_3463_ = 2;
return v___x_3463_;
}
else
{
uint8_t v___x_3464_; 
v___x_3464_ = 0;
return v___x_3464_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__9_spec__21___boxed(lean_object* v_e_3465_){
_start:
{
uint8_t v_res_3466_; lean_object* v_r_3467_; 
v_res_3466_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__9_spec__21(v_e_3465_);
lean_dec_ref(v_e_3465_);
v_r_3467_ = lean_box(v_res_3466_);
return v_r_3467_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__9(lean_object* v_cls_3468_, uint8_t v_collapsed_3469_, lean_object* v_tag_3470_, lean_object* v_opts_3471_, uint8_t v_clsEnabled_3472_, lean_object* v_oldTraces_3473_, lean_object* v_msg_3474_, lean_object* v_resStartStop_3475_, lean_object* v___y_3476_, lean_object* v___y_3477_, lean_object* v___y_3478_, lean_object* v___y_3479_, lean_object* v___y_3480_, lean_object* v___y_3481_, lean_object* v___y_3482_, lean_object* v___y_3483_, lean_object* v___y_3484_, lean_object* v___y_3485_, lean_object* v___y_3486_, lean_object* v___y_3487_){
_start:
{
lean_object* v_fst_3489_; lean_object* v_snd_3490_; lean_object* v___y_3492_; lean_object* v___y_3493_; lean_object* v_data_3494_; lean_object* v_fst_3500_; lean_object* v_snd_3501_; lean_object* v___x_3502_; uint8_t v___x_3503_; lean_object* v___y_3505_; lean_object* v_a_3506_; uint8_t v___y_3521_; double v___y_3554_; 
v_fst_3489_ = lean_ctor_get(v_resStartStop_3475_, 0);
lean_inc(v_fst_3489_);
v_snd_3490_ = lean_ctor_get(v_resStartStop_3475_, 1);
lean_inc(v_snd_3490_);
lean_dec_ref(v_resStartStop_3475_);
v_fst_3500_ = lean_ctor_get(v_snd_3490_, 0);
lean_inc(v_fst_3500_);
v_snd_3501_ = lean_ctor_get(v_snd_3490_, 1);
lean_inc(v_snd_3501_);
lean_dec(v_snd_3490_);
v___x_3502_ = l_Lean_trace_profiler;
v___x_3503_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__1(v_opts_3471_, v___x_3502_);
if (v___x_3503_ == 0)
{
v___y_3521_ = v___x_3503_;
goto v___jp_3520_;
}
else
{
lean_object* v___x_3559_; uint8_t v___x_3560_; 
v___x_3559_ = l_Lean_trace_profiler_useHeartbeats;
v___x_3560_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__1(v_opts_3471_, v___x_3559_);
if (v___x_3560_ == 0)
{
lean_object* v___x_3561_; lean_object* v___x_3562_; double v___x_3563_; double v___x_3564_; double v___x_3565_; 
v___x_3561_ = l_Lean_trace_profiler_threshold;
v___x_3562_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl_spec__0(v_opts_3471_, v___x_3561_);
v___x_3563_ = lean_float_of_nat(v___x_3562_);
lean_dec(v___x_3562_);
v___x_3564_ = lean_float_of_bits(4652007308841189376ULL);
v___x_3565_ = lean_float_div(v___x_3563_, v___x_3564_);
v___y_3554_ = v___x_3565_;
goto v___jp_3553_;
}
else
{
lean_object* v___x_3566_; lean_object* v___x_3567_; double v___x_3568_; 
v___x_3566_ = l_Lean_trace_profiler_threshold;
v___x_3567_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl_spec__0(v_opts_3471_, v___x_3566_);
v___x_3568_ = lean_float_of_nat(v___x_3567_);
lean_dec(v___x_3567_);
v___y_3554_ = v___x_3568_;
goto v___jp_3553_;
}
}
v___jp_3491_:
{
lean_object* v___y_3495_; uint8_t v___y_3496_; 
lean_inc(v___y_3492_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__5_spec__8___redArg(v_oldTraces_3473_, v_data_3494_, v___y_3492_, v___y_3493_, v___y_3484_, v___y_3485_, v___y_3486_, v___y_3487_);
v___y_3495_ = _res.v0;
v___y_3496_ = _res.v1;
}
if (v___y_3496_ == 0)
{
lean_object* v___y_3497_; uint8_t v___y_3498_; 
lean_dec(v___y_3495_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__5_spec__9___redArg(v_fst_3489_);
v___y_3497_ = _res.v0;
v___y_3498_ = _res.v1;
}
lean_dec(v_fst_3489_);
struct lean_results_1 _res = {v___y_3497_, v___y_3498_};
return _res;
}
else
{
uint8_t v_tag_3499_; 
lean_dec(v_fst_3489_);
v_tag_3499_ = 1;
struct lean_results_1 _res = {v___y_3495_, v_tag_3499_};
return _res;
}
}
v___jp_3504_:
{
uint8_t v_result_3507_; lean_object* v___x_3508_; lean_object* v___x_3509_; double v___x_3510_; lean_object* v_data_3511_; 
v_result_3507_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__9_spec__21(v_fst_3489_);
v___x_3508_ = lean_box(v_result_3507_);
v___x_3509_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3509_, 0, v___x_3508_);
v___x_3510_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_3470_);
lean_inc_ref(v___x_3509_);
lean_inc(v_cls_3468_);
v_data_3511_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_3511_, 0, v_cls_3468_);
lean_ctor_set(v_data_3511_, 1, v___x_3509_);
lean_ctor_set(v_data_3511_, 2, v_tag_3470_);
lean_ctor_set_float(v_data_3511_, sizeof(void*)*3, v___x_3510_);
lean_ctor_set_float(v_data_3511_, sizeof(void*)*3 + 8, v___x_3510_);
lean_ctor_set_uint8(v_data_3511_, sizeof(void*)*3 + 16, v_collapsed_3469_);
if (v___x_3503_ == 0)
{
lean_dec_ref_known(v___x_3509_, 1);
lean_dec(v_snd_3501_);
lean_dec(v_fst_3500_);
lean_dec_ref(v_tag_3470_);
lean_dec(v_cls_3468_);
v___y_3492_ = v___y_3505_;
v___y_3493_ = v_a_3506_;
v_data_3494_ = v_data_3511_;
goto v___jp_3491_;
}
else
{
lean_object* v_data_3512_; double v___x_3513_; double v___x_3514_; 
lean_dec_ref_known(v_data_3511_, 3);
v_data_3512_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_3512_, 0, v_cls_3468_);
lean_ctor_set(v_data_3512_, 1, v___x_3509_);
lean_ctor_set(v_data_3512_, 2, v_tag_3470_);
v___x_3513_ = lean_unbox_float(v_fst_3500_);
lean_dec(v_fst_3500_);
lean_ctor_set_float(v_data_3512_, sizeof(void*)*3, v___x_3513_);
v___x_3514_ = lean_unbox_float(v_snd_3501_);
lean_dec(v_snd_3501_);
lean_ctor_set_float(v_data_3512_, sizeof(void*)*3 + 8, v___x_3514_);
lean_ctor_set_uint8(v_data_3512_, sizeof(void*)*3 + 16, v_collapsed_3469_);
v___y_3492_ = v___y_3505_;
v___y_3493_ = v_a_3506_;
v_data_3494_ = v_data_3512_;
goto v___jp_3491_;
}
}
v___jp_3515_:
{
lean_object* v_ref_3516_; lean_object* v___x_3517_; 
v_ref_3516_ = lean_ctor_get(v___y_3486_, 2);
lean_inc(v___y_3487_);
lean_inc_ref(v___y_3486_);
lean_inc(v___y_3485_);
lean_inc_ref(v___y_3484_);
lean_inc(v___y_3483_);
lean_inc_ref(v___y_3482_);
lean_inc(v___y_3481_);
lean_inc_ref(v___y_3480_);
lean_inc(v___y_3479_);
lean_inc(v___y_3478_);
lean_inc_ref(v___y_3477_);
lean_inc(v___y_3476_);
lean_inc(v_fst_3489_);
v___x_3517_ = lean_apply_14(v_msg_3474_, v_fst_3489_, v___y_3476_, v___y_3477_, v___y_3478_, v___y_3479_, v___y_3480_, v___y_3481_, v___y_3482_, v___y_3483_, v___y_3484_, v___y_3485_, v___y_3486_, v___y_3487_, lean_box(0));
if (lean_ptr_tag(v___x_3517_) == 0)
{
lean_object* v_a_3518_; 
v_a_3518_ = lean_ctor_get(v___x_3517_, 0);
lean_inc(v_a_3518_);
lean_dec_ref_known(v___x_3517_, 1);
v___y_3505_ = v_ref_3516_;
v_a_3506_ = v_a_3518_;
goto v___jp_3504_;
}
else
{
lean_object* v___x_3519_; 
lean_dec_ref_known(v___x_3517_, 1);
v___x_3519_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__4___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__4___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__4___closed__1);
v___y_3505_ = v_ref_3516_;
v_a_3506_ = v___x_3519_;
goto v___jp_3504_;
}
}
v___jp_3520_:
{
if (v_clsEnabled_3472_ == 0)
{
if (v___y_3521_ == 0)
{
lean_object* v___x_3522_; lean_object* v_traceState_3523_; lean_object* v_env_3524_; lean_object* v_nextMacroScope_3525_; lean_object* v_ngen_3526_; lean_object* v_auxDeclNGen_3527_; lean_object* v_cache_3528_; lean_object* v_recordedDeps_3529_; lean_object* v_messages_3530_; lean_object* v_infoState_3531_; lean_object* v_snapshotTasks_3532_; lean_object* v___x_3534_; uint8_t v_isShared_3535_; uint8_t v_isSharedCheck_3552_; 
lean_dec(v_snd_3501_);
lean_dec(v_fst_3500_);
lean_dec_ref(v_msg_3474_);
lean_dec_ref(v_tag_3470_);
lean_dec(v_cls_3468_);
v___x_3522_ = lean_st_ref_take(v___y_3487_);
v_traceState_3523_ = lean_ctor_get(v___x_3522_, 4);
v_env_3524_ = lean_ctor_get(v___x_3522_, 0);
v_nextMacroScope_3525_ = lean_ctor_get(v___x_3522_, 1);
v_ngen_3526_ = lean_ctor_get(v___x_3522_, 2);
v_auxDeclNGen_3527_ = lean_ctor_get(v___x_3522_, 3);
v_cache_3528_ = lean_ctor_get(v___x_3522_, 5);
v_recordedDeps_3529_ = lean_ctor_get(v___x_3522_, 6);
v_messages_3530_ = lean_ctor_get(v___x_3522_, 7);
v_infoState_3531_ = lean_ctor_get(v___x_3522_, 8);
v_snapshotTasks_3532_ = lean_ctor_get(v___x_3522_, 9);
v_isSharedCheck_3552_ = !lean_is_exclusive(v___x_3522_);
if (v_isSharedCheck_3552_ == 0)
{
v___x_3534_ = v___x_3522_;
v_isShared_3535_ = v_isSharedCheck_3552_;
goto v_resetjp_3533_;
}
else
{
lean_inc(v_snapshotTasks_3532_);
lean_inc(v_infoState_3531_);
lean_inc(v_messages_3530_);
lean_inc(v_recordedDeps_3529_);
lean_inc(v_cache_3528_);
lean_inc(v_traceState_3523_);
lean_inc(v_auxDeclNGen_3527_);
lean_inc(v_ngen_3526_);
lean_inc(v_nextMacroScope_3525_);
lean_inc(v_env_3524_);
lean_dec(v___x_3522_);
v___x_3534_ = lean_box(0);
v_isShared_3535_ = v_isSharedCheck_3552_;
goto v_resetjp_3533_;
}
v_resetjp_3533_:
{
uint64_t v_tid_3536_; lean_object* v_traces_3537_; lean_object* v___x_3539_; uint8_t v_isShared_3540_; uint8_t v_isSharedCheck_3551_; 
v_tid_3536_ = lean_ctor_get_uint64(v_traceState_3523_, sizeof(void*)*1);
v_traces_3537_ = lean_ctor_get(v_traceState_3523_, 0);
v_isSharedCheck_3551_ = !lean_is_exclusive(v_traceState_3523_);
if (v_isSharedCheck_3551_ == 0)
{
v___x_3539_ = v_traceState_3523_;
v_isShared_3540_ = v_isSharedCheck_3551_;
goto v_resetjp_3538_;
}
else
{
lean_inc(v_traces_3537_);
lean_dec(v_traceState_3523_);
v___x_3539_ = lean_box(0);
v_isShared_3540_ = v_isSharedCheck_3551_;
goto v_resetjp_3538_;
}
v_resetjp_3538_:
{
lean_object* v___x_3541_; lean_object* v___x_3543_; 
v___x_3541_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_3473_, v_traces_3537_);
lean_dec_ref(v_traces_3537_);
if (v_isShared_3540_ == 0)
{
lean_ctor_set(v___x_3539_, 0, v___x_3541_);
v___x_3543_ = v___x_3539_;
goto v_reusejp_3542_;
}
else
{
lean_object* v_reuseFailAlloc_3550_; 
v_reuseFailAlloc_3550_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_3550_, 0, v___x_3541_);
lean_ctor_set_uint64(v_reuseFailAlloc_3550_, sizeof(void*)*1, v_tid_3536_);
v___x_3543_ = v_reuseFailAlloc_3550_;
goto v_reusejp_3542_;
}
v_reusejp_3542_:
{
lean_object* v___x_3545_; 
if (v_isShared_3535_ == 0)
{
lean_ctor_set(v___x_3534_, 4, v___x_3543_);
v___x_3545_ = v___x_3534_;
goto v_reusejp_3544_;
}
else
{
lean_object* v_reuseFailAlloc_3549_; 
v_reuseFailAlloc_3549_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3549_, 0, v_env_3524_);
lean_ctor_set(v_reuseFailAlloc_3549_, 1, v_nextMacroScope_3525_);
lean_ctor_set(v_reuseFailAlloc_3549_, 2, v_ngen_3526_);
lean_ctor_set(v_reuseFailAlloc_3549_, 3, v_auxDeclNGen_3527_);
lean_ctor_set(v_reuseFailAlloc_3549_, 4, v___x_3543_);
lean_ctor_set(v_reuseFailAlloc_3549_, 5, v_cache_3528_);
lean_ctor_set(v_reuseFailAlloc_3549_, 6, v_recordedDeps_3529_);
lean_ctor_set(v_reuseFailAlloc_3549_, 7, v_messages_3530_);
lean_ctor_set(v_reuseFailAlloc_3549_, 8, v_infoState_3531_);
lean_ctor_set(v_reuseFailAlloc_3549_, 9, v_snapshotTasks_3532_);
v___x_3545_ = v_reuseFailAlloc_3549_;
goto v_reusejp_3544_;
}
v_reusejp_3544_:
{
lean_object* v___x_3546_; lean_object* v___y_3547_; uint8_t v___y_3548_; 
v___x_3546_ = lean_st_ref_put(v___y_3487_, v___x_3545_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__5_spec__9___redArg(v_fst_3489_);
v___y_3547_ = _res.v0;
v___y_3548_ = _res.v1;
}
lean_dec(v_fst_3489_);
struct lean_results_1 _res = {v___y_3547_, v___y_3548_};
return _res;
}
}
}
}
}
else
{
goto v___jp_3515_;
}
}
else
{
goto v___jp_3515_;
}
}
v___jp_3553_:
{
double v___x_3555_; double v___x_3556_; double v___x_3557_; uint8_t v___x_3558_; 
v___x_3555_ = lean_unbox_float(v_snd_3501_);
v___x_3556_ = lean_unbox_float(v_fst_3500_);
v___x_3557_ = lean_float_sub(v___x_3555_, v___x_3556_);
v___x_3558_ = lean_float_decLt(v___y_3554_, v___x_3557_);
v___y_3521_ = v___x_3558_;
goto v___jp_3520_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__9___boxed(lean_object** _args){
lean_object* v_cls_3569_ = _args[0];
lean_object* v_collapsed_3570_ = _args[1];
lean_object* v_tag_3571_ = _args[2];
lean_object* v_opts_3572_ = _args[3];
lean_object* v_clsEnabled_3573_ = _args[4];
lean_object* v_oldTraces_3574_ = _args[5];
lean_object* v_msg_3575_ = _args[6];
lean_object* v_resStartStop_3576_ = _args[7];
lean_object* v___y_3577_ = _args[8];
lean_object* v___y_3578_ = _args[9];
lean_object* v___y_3579_ = _args[10];
lean_object* v___y_3580_ = _args[11];
lean_object* v___y_3581_ = _args[12];
lean_object* v___y_3582_ = _args[13];
lean_object* v___y_3583_ = _args[14];
lean_object* v___y_3584_ = _args[15];
lean_object* v___y_3585_ = _args[16];
lean_object* v___y_3586_ = _args[17];
lean_object* v___y_3587_ = _args[18];
lean_object* v___y_3588_ = _args[19];
lean_object* v___y_3589_ = _args[20];
_start:
{
uint8_t v_collapsed_boxed_3590_; uint8_t v_clsEnabled_boxed_3591_; lean_object* v_res_3592_; 
v_collapsed_boxed_3590_ = lean_unbox(v_collapsed_3570_);
v_clsEnabled_boxed_3591_ = lean_unbox(v_clsEnabled_3573_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__9(v_cls_3569_, v_collapsed_boxed_3590_, v_tag_3571_, v_opts_3572_, v_clsEnabled_boxed_3591_, v_oldTraces_3574_, v_msg_3575_, v_resStartStop_3576_, v___y_3577_, v___y_3578_, v___y_3579_, v___y_3580_, v___y_3581_, v___y_3582_, v___y_3583_, v___y_3584_, v___y_3585_, v___y_3586_, v___y_3587_, v___y_3588_);
v_res_3592_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3592_, 0, _res.v0);
}
lean_dec(v___y_3588_);
lean_dec_ref(v___y_3587_);
lean_dec(v___y_3586_);
lean_dec_ref(v___y_3585_);
lean_dec(v___y_3584_);
lean_dec_ref(v___y_3583_);
lean_dec(v___y_3582_);
lean_dec_ref(v___y_3581_);
lean_dec(v___y_3580_);
lean_dec(v___y_3579_);
lean_dec_ref(v___y_3578_);
lean_dec(v___y_3577_);
lean_dec_ref(v_opts_3572_);
return v_res_3592_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_lratBitblaster___closed__6(void){
_start:
{
lean_object* v_cls_3602_; lean_object* v___x_3603_; lean_object* v___x_3604_; 
v_cls_3602_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_lratBitblaster___closed__5));
v___x_3603_ = ((lean_object*)(l_Lean_Options_set___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl_spec__1___closed__1));
v___x_3604_ = l_Lean_Name_append(v___x_3603_, v_cls_3602_);
return v___x_3604_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_lratBitblaster(lean_object* v_ctx_3608_, lean_object* v_goal_3609_, lean_object* v_reflectionResult_3610_, lean_object* v_a_3611_, lean_object* v_a_3612_, lean_object* v_a_3613_, lean_object* v_a_3614_, lean_object* v_a_3615_, lean_object* v_a_3616_, lean_object* v_a_3617_, lean_object* v_a_3618_, lean_object* v_a_3619_, lean_object* v_a_3620_, lean_object* v_a_3621_, lean_object* v_a_3622_){
_start:
{
lean_object* v_satExpr_3624_; lean_object* v_unusedHypotheses_3625_; lean_object* v___y_3627_; lean_object* v___y_3628_; lean_object* v___y_3629_; lean_object* v___y_3642_; lean_object* v___y_3643_; lean_object* v___y_3644_; lean_object* v___y_3645_; lean_object* v___y_3646_; lean_object* v___y_3647_; lean_object* v___y_3648_; lean_object* v___y_3649_; lean_object* v___y_3650_; lean_object* v___y_3651_; lean_object* v___y_3652_; lean_object* v___y_3653_; lean_object* v___y_3665_; lean_object* v___y_3666_; lean_object* v___y_3667_; lean_object* v___y_3668_; lean_object* v___y_3669_; lean_object* v___y_3670_; lean_object* v___y_3671_; lean_object* v___y_3672_; lean_object* v___y_3673_; lean_object* v___y_3674_; lean_object* v___y_3675_; lean_object* v___y_3676_; lean_object* v___y_3677_; lean_object* v___y_3678_; lean_object* v_toCold_3708_; lean_object* v_options_3709_; lean_object* v_bvExpr_3710_; lean_object* v_ref_3711_; lean_object* v_inheritedTraceOptions_3712_; uint8_t v_hasTrace_3713_; lean_object* v___f_3714_; lean_object* v___f_3715_; lean_object* v___f_3716_; lean_object* v___x_3717_; lean_object* v___x_3718_; lean_object* v___x_3719_; lean_object* v_cls_3720_; lean_object* v___f_3721_; lean_object* v___f_3722_; uint8_t v___x_3723_; lean_object* v___x_3724_; lean_object* v___y_3726_; uint8_t v___y_3727_; lean_object* v___y_3728_; lean_object* v___y_3729_; lean_object* v___y_3730_; lean_object* v___y_3731_; lean_object* v___y_3732_; lean_object* v___y_3733_; lean_object* v___y_3734_; lean_object* v___y_3735_; lean_object* v___y_3736_; lean_object* v___y_3737_; lean_object* v___y_3738_; lean_object* v___y_3739_; lean_object* v___y_3740_; lean_object* v___y_3741_; lean_object* v___y_3742_; lean_object* v___y_3743_; lean_object* v_a_3744_; lean_object* v___y_3754_; uint8_t v___y_3755_; lean_object* v___y_3756_; lean_object* v___y_3757_; lean_object* v___y_3758_; lean_object* v___y_3759_; lean_object* v___y_3760_; lean_object* v___y_3761_; lean_object* v___y_3762_; lean_object* v___y_3763_; lean_object* v___y_3764_; lean_object* v___y_3765_; lean_object* v___y_3766_; lean_object* v___y_3767_; lean_object* v___y_3768_; lean_object* v___y_3769_; lean_object* v___y_3770_; lean_object* v___y_3771_; lean_object* v_a_3772_; uint8_t v___y_3785_; lean_object* v___y_3786_; uint8_t v___y_3787_; lean_object* v___y_3788_; lean_object* v___y_3789_; lean_object* v___y_3790_; lean_object* v___y_3791_; lean_object* v___y_3792_; lean_object* v___y_3793_; lean_object* v___y_3794_; lean_object* v___y_3795_; lean_object* v___y_3796_; uint8_t v___y_3797_; lean_object* v___y_3798_; lean_object* v___y_3799_; lean_object* v___y_3800_; lean_object* v___y_3801_; lean_object* v___y_3802_; lean_object* v___y_3803_; lean_object* v___y_3804_; lean_object* v___y_3805_; lean_object* v___y_3806_; uint8_t v___y_3807_; lean_object* v___y_3823_; lean_object* v___y_3824_; lean_object* v___y_3825_; lean_object* v___y_3826_; lean_object* v___y_3827_; lean_object* v___y_3828_; lean_object* v___y_3829_; lean_object* v___y_3830_; lean_object* v___y_3831_; lean_object* v___y_3832_; lean_object* v___y_3833_; lean_object* v___y_3834_; lean_object* v___y_3835_; lean_object* v___y_3836_; lean_object* v___y_3837_; lean_object* v___y_3868_; lean_object* v___y_3869_; lean_object* v___y_3870_; lean_object* v___y_3871_; lean_object* v___y_3872_; uint8_t v___y_3873_; lean_object* v___y_3874_; lean_object* v___y_3875_; lean_object* v___y_3876_; lean_object* v___y_3877_; lean_object* v___y_3878_; lean_object* v___y_3879_; lean_object* v___y_3880_; lean_object* v___y_3881_; lean_object* v___y_3882_; lean_object* v___y_3883_; lean_object* v___y_3884_; lean_object* v___y_3885_; lean_object* v_a_3886_; lean_object* v___y_3896_; lean_object* v___y_3897_; lean_object* v___y_3898_; lean_object* v___y_3899_; lean_object* v___y_3900_; uint8_t v___y_3901_; lean_object* v___y_3902_; lean_object* v___y_3903_; lean_object* v___y_3904_; lean_object* v___y_3905_; lean_object* v___y_3906_; lean_object* v___y_3907_; lean_object* v___y_3908_; lean_object* v___y_3909_; lean_object* v___y_3910_; lean_object* v___y_3911_; lean_object* v___y_3912_; lean_object* v___y_3913_; lean_object* v_a_3914_; lean_object* v___y_3927_; lean_object* v___y_3928_; lean_object* v___y_3929_; lean_object* v___y_3930_; lean_object* v___y_3931_; lean_object* v___y_3932_; uint8_t v___y_3933_; lean_object* v___y_3934_; lean_object* v___y_3935_; lean_object* v___y_3936_; lean_object* v___y_3937_; lean_object* v___y_3938_; lean_object* v___y_3939_; lean_object* v___y_3940_; lean_object* v___y_3941_; lean_object* v___y_3942_; lean_object* v___y_3943_; lean_object* v___y_3944_; lean_object* v___y_3968_; lean_object* v___y_3969_; lean_object* v___y_3970_; lean_object* v___y_3971_; lean_object* v___y_3972_; lean_object* v___y_3973_; lean_object* v___y_3974_; lean_object* v___y_3975_; lean_object* v___y_3976_; lean_object* v___y_3977_; lean_object* v___y_3978_; lean_object* v___y_3979_; lean_object* v___y_3980_; lean_object* v___y_3981_; lean_object* v_toCold_3982_; lean_object* v_ref_3983_; lean_object* v___y_3984_; lean_object* v___y_3996_; lean_object* v___y_3997_; lean_object* v___y_3998_; lean_object* v___y_3999_; lean_object* v___y_4000_; lean_object* v___y_4001_; lean_object* v___y_4002_; lean_object* v___y_4003_; lean_object* v___y_4004_; lean_object* v___y_4005_; lean_object* v___y_4006_; lean_object* v___y_4007_; lean_object* v___y_4008_; lean_object* v___y_4009_; lean_object* v___y_4010_; lean_object* v___y_4011_; lean_object* v_entry_4036_; lean_object* v___y_4037_; lean_object* v___y_4038_; lean_object* v___y_4039_; lean_object* v___y_4040_; lean_object* v___y_4041_; lean_object* v___y_4042_; lean_object* v___y_4043_; lean_object* v___y_4044_; lean_object* v___y_4045_; lean_object* v___y_4046_; lean_object* v___y_4047_; lean_object* v___y_4048_; 
v_satExpr_3624_ = lean_ctor_get(v_reflectionResult_3610_, 0);
v_unusedHypotheses_3625_ = lean_ctor_get(v_reflectionResult_3610_, 1);
v_toCold_3708_ = lean_ctor_get(v_a_3621_, 0);
v_options_3709_ = lean_ctor_get(v_toCold_3708_, 2);
v_bvExpr_3710_ = lean_ctor_get(v_satExpr_3624_, 0);
v_ref_3711_ = lean_ctor_get(v_a_3621_, 2);
v_inheritedTraceOptions_3712_ = lean_ctor_get(v_toCold_3708_, 11);
v_hasTrace_3713_ = lean_ctor_get_uint8(v_options_3709_, sizeof(void*)*1);
v___f_3714_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_lratBitblaster___closed__0));
v___f_3715_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_lratBitblaster___closed__1));
v___f_3716_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_lratBitblaster___closed__2));
v___x_3717_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_lratBitblaster___closed__3));
v___x_3718_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__0));
v___x_3719_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__1));
v_cls_3720_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_lratBitblaster___closed__5));
lean_inc_ref(v_bvExpr_3710_);
v___f_3721_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__3), 2, 1);
lean_closure_set(v___f_3721_, 0, v_bvExpr_3710_);
lean_inc_ref(v___f_3721_);
v___f_3722_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__4___boxed), 13, 1);
lean_closure_set(v___f_3722_, 0, v___f_3721_);
v___x_3723_ = 1;
v___x_3724_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__11));
if (v_hasTrace_3713_ == 0)
{
lean_object* v___y_4071_; uint8_t v___y_4072_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__5(v___f_3722_, v_cls_3720_, v___x_3723_, v___x_3724_, v___f_3716_, v___f_3721_, v_options_3709_, v_a_3611_, v_a_3612_, v_a_3613_, v_a_3614_, v_a_3615_, v_a_3616_, v_a_3617_, v_a_3618_, v_a_3619_, v_a_3620_, v_a_3621_, v_a_3622_);
v___y_4071_ = _res.v0;
v___y_4072_ = _res.v1;
}
if (v___y_4072_ == 0)
{
v_entry_4036_ = v___y_4071_;
v___y_4037_ = v_a_3611_;
v___y_4038_ = v_a_3612_;
v___y_4039_ = v_a_3613_;
v___y_4040_ = v_a_3614_;
v___y_4041_ = v_a_3615_;
v___y_4042_ = v_a_3616_;
v___y_4043_ = v_a_3617_;
v___y_4044_ = v_a_3618_;
v___y_4045_ = v_a_3619_;
v___y_4046_ = v_a_3620_;
v___y_4047_ = v_a_3621_;
v___y_4048_ = v_a_3622_;
goto v___jp_4035_;
}
else
{
uint8_t v_tag_4073_; 
lean_dec_ref(v_reflectionResult_3610_);
lean_dec(v_goal_3609_);
lean_dec_ref(v_ctx_3608_);
v_tag_4073_ = 1;
struct lean_results_1 _res = {v___y_4071_, v_tag_4073_};
return _res;
}
}
else
{
lean_object* v___f_4074_; lean_object* v___x_4075_; uint8_t v___x_4076_; lean_object* v___y_4078_; lean_object* v___y_4079_; lean_object* v_a_4080_; lean_object* v___y_4091_; lean_object* v___y_4092_; lean_object* v_a_4093_; lean_object* v___y_4096_; lean_object* v___y_4097_; lean_object* v___y_4098_; lean_object* v___y_4109_; lean_object* v___y_4110_; lean_object* v___y_4111_; lean_object* v___y_4112_; lean_object* v___y_4140_; lean_object* v___y_4141_; lean_object* v___y_4142_; uint8_t v___y_4143_; lean_object* v___y_4144_; lean_object* v___y_4145_; lean_object* v_a_4146_; lean_object* v___y_4156_; lean_object* v___y_4157_; uint8_t v___y_4158_; lean_object* v___y_4159_; lean_object* v___y_4172_; lean_object* v___y_4173_; lean_object* v_a_4174_; lean_object* v___y_4188_; lean_object* v___y_4189_; lean_object* v_a_4190_; lean_object* v___y_4193_; lean_object* v___y_4194_; lean_object* v___y_4195_; lean_object* v___y_4206_; lean_object* v___y_4207_; lean_object* v___y_4208_; lean_object* v___y_4209_; lean_object* v___y_4237_; lean_object* v___y_4238_; lean_object* v___y_4239_; uint8_t v___y_4240_; lean_object* v___y_4241_; lean_object* v___y_4242_; lean_object* v_a_4243_; lean_object* v___y_4256_; lean_object* v___y_4257_; uint8_t v___y_4258_; lean_object* v___y_4259_; 
v___f_4074_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_lratBitblaster___closed__9));
v___x_4075_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_lratBitblaster___closed__6, &l_Lean_Meta_Tactic_BVDecide_lratBitblaster___closed__6_once, _init_l_Lean_Meta_Tactic_BVDecide_lratBitblaster___closed__6);
v___x_4076_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3712_, v_options_3709_, v___x_4075_);
if (v___x_4076_ == 0)
{
lean_object* v___x_4284_; uint8_t v___x_4285_; 
v___x_4284_ = l_Lean_trace_profiler;
v___x_4285_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__1(v_options_3709_, v___x_4284_);
if (v___x_4285_ == 0)
{
lean_object* v___y_4286_; uint8_t v___y_4287_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__5(v___f_3722_, v_cls_3720_, v___x_3723_, v___x_3724_, v___f_3716_, v___f_3721_, v_options_3709_, v_a_3611_, v_a_3612_, v_a_3613_, v_a_3614_, v_a_3615_, v_a_3616_, v_a_3617_, v_a_3618_, v_a_3619_, v_a_3620_, v_a_3621_, v_a_3622_);
v___y_4286_ = _res.v0;
v___y_4287_ = _res.v1;
}
if (v___y_4287_ == 0)
{
v_entry_4036_ = v___y_4286_;
v___y_4037_ = v_a_3611_;
v___y_4038_ = v_a_3612_;
v___y_4039_ = v_a_3613_;
v___y_4040_ = v_a_3614_;
v___y_4041_ = v_a_3615_;
v___y_4042_ = v_a_3616_;
v___y_4043_ = v_a_3617_;
v___y_4044_ = v_a_3618_;
v___y_4045_ = v_a_3619_;
v___y_4046_ = v_a_3620_;
v___y_4047_ = v_a_3621_;
v___y_4048_ = v_a_3622_;
goto v___jp_4035_;
}
else
{
uint8_t v_tag_4288_; 
lean_dec_ref(v_reflectionResult_3610_);
lean_dec(v_goal_3609_);
lean_dec_ref(v_ctx_3608_);
v_tag_4288_ = 1;
struct lean_results_1 _res = {v___y_4286_, v_tag_4288_};
return _res;
}
}
else
{
lean_inc_ref(v_unusedHypotheses_3625_);
lean_inc_ref(v_satExpr_3624_);
lean_dec_ref(v___f_3722_);
goto v___jp_4271_;
}
}
else
{
lean_inc_ref(v_unusedHypotheses_3625_);
lean_inc_ref(v_satExpr_3624_);
lean_dec_ref(v___f_3722_);
goto v___jp_4271_;
}
v___jp_4077_:
{
lean_object* v___x_4081_; double v___x_4082_; double v___x_4083_; lean_object* v___x_4084_; lean_object* v___x_4085_; lean_object* v___x_4086_; lean_object* v___x_4087_; 
v___x_4081_ = lean_io_get_num_heartbeats();
v___x_4082_ = lean_float_of_nat(v___y_4078_);
lean_dec(v___y_4078_);
v___x_4083_ = lean_float_of_nat(v___x_4081_);
lean_dec(v___x_4081_);
v___x_4084_ = lean_box_float(v___x_4082_);
v___x_4085_ = lean_box_float(v___x_4083_);
v___x_4086_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4086_, 0, v___x_4084_);
lean_ctor_set(v___x_4086_, 1, v___x_4085_);
v___x_4087_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4087_, 0, v_a_4080_);
lean_ctor_set(v___x_4087_, 1, v___x_4086_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__9(v_cls_3720_, v___x_3723_, v___x_3724_, v_options_3709_, v___x_4076_, v___y_4079_, v___f_4074_, v___x_4087_, v_a_3611_, v_a_3612_, v_a_3613_, v_a_3614_, v_a_3615_, v_a_3616_, v_a_3617_, v_a_3618_, v_a_3619_, v_a_3620_, v_a_3621_, v_a_3622_);
}
v___jp_4090_:
{
lean_object* v___x_4094_; 
v___x_4094_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4094_, 0, v_a_4093_);
v___y_4078_ = v___y_4091_;
v___y_4079_ = v___y_4092_;
v_a_4080_ = v___x_4094_;
goto v___jp_4077_;
}
v___jp_4095_:
{
if (lean_ptr_tag(v___y_4098_) == 0)
{
lean_object* v_a_4099_; lean_object* v___x_4101_; uint8_t v_isShared_4102_; uint8_t v_isSharedCheck_4106_; 
v_a_4099_ = lean_ctor_get(v___y_4098_, 0);
v_isSharedCheck_4106_ = !lean_is_exclusive(v___y_4098_);
if (v_isSharedCheck_4106_ == 0)
{
v___x_4101_ = v___y_4098_;
v_isShared_4102_ = v_isSharedCheck_4106_;
goto v_resetjp_4100_;
}
else
{
lean_inc(v_a_4099_);
lean_dec(v___y_4098_);
v___x_4101_ = lean_box(0);
v_isShared_4102_ = v_isSharedCheck_4106_;
goto v_resetjp_4100_;
}
v_resetjp_4100_:
{
lean_object* v___x_4104_; 
if (v_isShared_4102_ == 0)
{
lean_ctor_set_tag(v___x_4101_, 1);
v___x_4104_ = v___x_4101_;
goto v_reusejp_4103_;
}
else
{
lean_object* v_reuseFailAlloc_4105_; 
v_reuseFailAlloc_4105_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4105_, 0, v_a_4099_);
v___x_4104_ = v_reuseFailAlloc_4105_;
goto v_reusejp_4103_;
}
v_reusejp_4103_:
{
v___y_4078_ = v___y_4096_;
v___y_4079_ = v___y_4097_;
v_a_4080_ = v___x_4104_;
goto v___jp_4077_;
}
}
}
else
{
lean_object* v_a_4107_; 
v_a_4107_ = lean_ctor_get(v___y_4098_, 0);
lean_inc(v_a_4107_);
lean_dec_ref_known(v___y_4098_, 1);
v___y_4091_ = v___y_4096_;
v___y_4092_ = v___y_4097_;
v_a_4093_ = v_a_4107_;
goto v___jp_4090_;
}
}
v___jp_4108_:
{
if (lean_ptr_tag(v___y_4112_) == 0)
{
lean_object* v_a_4113_; lean_object* v___x_4115_; uint8_t v_isShared_4116_; uint8_t v_isSharedCheck_4137_; 
v_a_4113_ = lean_ctor_get(v___y_4112_, 0);
v_isSharedCheck_4137_ = !lean_is_exclusive(v___y_4112_);
if (v_isSharedCheck_4137_ == 0)
{
v___x_4115_ = v___y_4112_;
v_isShared_4116_ = v_isSharedCheck_4137_;
goto v_resetjp_4114_;
}
else
{
lean_inc(v_a_4113_);
lean_dec(v___y_4112_);
v___x_4115_ = lean_box(0);
v_isShared_4116_ = v_isSharedCheck_4137_;
goto v_resetjp_4114_;
}
v_resetjp_4114_:
{
lean_object* v_aig_4117_; lean_object* v_ref_4118_; lean_object* v_decls_4119_; lean_object* v___f_4120_; lean_object* v___f_4121_; 
v_aig_4117_ = lean_ctor_get(v_a_4113_, 0);
lean_inc_ref_n(v_aig_4117_, 2);
v_ref_4118_ = lean_ctor_get(v_a_4113_, 1);
v_decls_4119_ = lean_ctor_get(v_aig_4117_, 0);
lean_inc_ref(v_ref_4118_);
lean_inc(v_a_4113_);
v___f_4120_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__8___boxed), 5, 4);
lean_closure_set(v___f_4120_, 0, v_aig_4117_);
lean_closure_set(v___f_4120_, 1, v___x_3717_);
lean_closure_set(v___f_4120_, 2, v_a_4113_);
lean_closure_set(v___f_4120_, 3, v_ref_4118_);
lean_inc_ref(v___f_4120_);
v___f_4121_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__7___boxed), 13, 1);
lean_closure_set(v___f_4121_, 0, v___f_4120_);
if (v___x_4076_ == 0)
{
lean_object* v___x_4122_; lean_object* v___x_4123_; 
lean_del_object(v___x_4115_);
v___x_4122_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__13(v_ctx_3608_, v_aig_4117_, v_goal_3609_, v_unusedHypotheses_3625_, v_reflectionResult_3610_, v_satExpr_3624_, v___x_3723_, v___x_3724_, v___f_3714_, v___y_4109_, v___f_3715_, v___f_4120_, v___x_3718_, v___x_3719_, v___f_4121_, v_a_4113_, v___x_4122_, v_a_3611_, v_a_3612_, v_a_3613_, v_a_3614_, v_a_3615_, v_a_3616_, v_a_3617_, v_a_3618_, v_a_3619_, v_a_3620_, v_a_3621_, v_a_3622_);
v___x_4123_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4123_, 0, _res.v0);
}
v___y_4096_ = v___y_4110_;
v___y_4097_ = v___y_4111_;
v___y_4098_ = v___x_4123_;
goto v___jp_4095_;
}
else
{
lean_object* v___x_4124_; lean_object* v___x_4125_; lean_object* v___x_4126_; lean_object* v___x_4127_; lean_object* v___x_4128_; lean_object* v___x_4129_; lean_object* v___x_4131_; 
v___x_4124_ = lean_array_get_size(v_decls_4119_);
v___x_4125_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_lratBitblaster___closed__7));
v___x_4126_ = l_Nat_reprFast(v___x_4124_);
v___x_4127_ = lean_string_append(v___x_4125_, v___x_4126_);
lean_dec_ref(v___x_4126_);
v___x_4128_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_lratBitblaster___closed__8));
v___x_4129_ = lean_string_append(v___x_4127_, v___x_4128_);
if (v_isShared_4116_ == 0)
{
lean_ctor_set_tag(v___x_4115_, 3);
lean_ctor_set(v___x_4115_, 0, v___x_4129_);
v___x_4131_ = v___x_4115_;
goto v_reusejp_4130_;
}
else
{
lean_object* v_reuseFailAlloc_4136_; 
v_reuseFailAlloc_4136_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4136_, 0, v___x_4129_);
v___x_4131_ = v_reuseFailAlloc_4136_;
goto v_reusejp_4130_;
}
v_reusejp_4130_:
{
lean_object* v___x_4132_; lean_object* v___y_4133_; uint8_t v___y_4134_; 
v___x_4132_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4132_, 0, v___x_4131_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__2___redArg(v_cls_3720_, v___x_4132_, v_a_3619_, v_a_3620_, v_a_3621_, v_a_3622_);
v___y_4133_ = _res.v0;
v___y_4134_ = _res.v1;
}
if (v___y_4134_ == 0)
{
lean_object* v___x_4135_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__13(v_ctx_3608_, v_aig_4117_, v_goal_3609_, v_unusedHypotheses_3625_, v_reflectionResult_3610_, v_satExpr_3624_, v___x_3723_, v___x_3724_, v___f_3714_, v___y_4109_, v___f_3715_, v___f_4120_, v___x_3718_, v___x_3719_, v___f_4121_, v_a_4113_, v___y_4133_, v_a_3611_, v_a_3612_, v_a_3613_, v_a_3614_, v_a_3615_, v_a_3616_, v_a_3617_, v_a_3618_, v_a_3619_, v_a_3620_, v_a_3621_, v_a_3622_);
v___x_4135_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4135_, 0, _res.v0);
}
v___y_4096_ = v___y_4110_;
v___y_4097_ = v___y_4111_;
v___y_4098_ = v___x_4135_;
goto v___jp_4095_;
}
else
{
lean_dec_ref(v___f_4121_);
lean_dec_ref(v___f_4120_);
lean_dec_ref(v_aig_4117_);
lean_dec(v_a_4113_);
lean_dec_ref(v_unusedHypotheses_3625_);
lean_dec_ref(v_satExpr_3624_);
lean_dec_ref(v_reflectionResult_3610_);
lean_dec(v_goal_3609_);
lean_dec_ref(v_ctx_3608_);
v___y_4091_ = v___y_4110_;
v___y_4092_ = v___y_4111_;
v_a_4093_ = v___y_4133_;
goto v___jp_4090_;
}
}
}
}
}
else
{
lean_object* v_a_4138_; 
lean_dec_ref(v_unusedHypotheses_3625_);
lean_dec_ref(v_satExpr_3624_);
lean_dec_ref(v_reflectionResult_3610_);
lean_dec(v_goal_3609_);
lean_dec_ref(v_ctx_3608_);
v_a_4138_ = lean_ctor_get(v___y_4112_, 0);
lean_inc(v_a_4138_);
lean_dec_ref_known(v___y_4112_, 1);
v___y_4091_ = v___y_4110_;
v___y_4092_ = v___y_4111_;
v_a_4093_ = v_a_4138_;
goto v___jp_4090_;
}
}
v___jp_4139_:
{
lean_object* v___x_4147_; double v___x_4148_; double v___x_4149_; lean_object* v___x_4150_; lean_object* v___x_4151_; lean_object* v___x_4152_; lean_object* v___x_4153_; lean_object* v___x_4154_; 
v___x_4147_ = lean_io_get_num_heartbeats();
v___x_4148_ = lean_float_of_nat(v___y_4144_);
lean_dec(v___y_4144_);
v___x_4149_ = lean_float_of_nat(v___x_4147_);
lean_dec(v___x_4147_);
v___x_4150_ = lean_box_float(v___x_4148_);
v___x_4151_ = lean_box_float(v___x_4149_);
v___x_4152_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4152_, 0, v___x_4150_);
lean_ctor_set(v___x_4152_, 1, v___x_4151_);
v___x_4153_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4153_, 0, v_a_4146_);
lean_ctor_set(v___x_4153_, 1, v___x_4152_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__8(v_cls_3720_, v___x_3723_, v___x_3724_, v_options_3709_, v___y_4143_, v___y_4141_, v___f_3716_, v___x_4153_, v_a_3611_, v_a_3612_, v_a_3613_, v_a_3614_, v_a_3615_, v_a_3616_, v_a_3617_, v_a_3618_, v_a_3619_, v_a_3620_, v_a_3621_, v_a_3622_);
v___x_4154_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4154_, 0, _res.v0);
}
v___y_4109_ = v___y_4140_;
v___y_4110_ = v___y_4142_;
v___y_4111_ = v___y_4145_;
v___y_4112_ = v___x_4154_;
goto v___jp_4108_;
}
v___jp_4155_:
{
lean_object* v___y_4160_; uint8_t v___y_4161_; lean_object* v___x_4162_; lean_object* v___y_4163_; uint8_t v___y_4164_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__4___redArg(v_a_3622_);
v___y_4160_ = _res.v0;
v___y_4161_ = _res.v1;
}
v___x_4162_ = lean_io_get_num_heartbeats();
{
struct lean_results_1 _res = l_IO_lazyPure___redArg(v___f_3721_);
v___y_4163_ = _res.v0;
v___y_4164_ = _res.v1;
}
if (v___y_4164_ == 0)
{
lean_object* v___x_4165_; 
v___x_4165_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4165_, 0, v___y_4163_);
v___y_4140_ = v___y_4156_;
v___y_4141_ = v___y_4160_;
v___y_4142_ = v___y_4157_;
v___y_4143_ = v___y_4158_;
v___y_4144_ = v___x_4162_;
v___y_4145_ = v___y_4159_;
v_a_4146_ = v___x_4165_;
goto v___jp_4139_;
}
else
{
lean_object* v___x_4166_; lean_object* v___x_4167_; lean_object* v___x_4168_; lean_object* v___x_4169_; lean_object* v___x_4170_; 
v___x_4166_ = lean_io_error_to_string(v___y_4163_);
v___x_4167_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4167_, 0, v___x_4166_);
v___x_4168_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4168_, 0, v___x_4167_);
lean_inc(v_ref_3711_);
v___x_4169_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4169_, 0, v_ref_3711_);
lean_ctor_set(v___x_4169_, 1, v___x_4168_);
v___x_4170_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4170_, 0, v___x_4169_);
v___y_4140_ = v___y_4156_;
v___y_4141_ = v___y_4160_;
v___y_4142_ = v___y_4157_;
v___y_4143_ = v___y_4158_;
v___y_4144_ = v___x_4162_;
v___y_4145_ = v___y_4159_;
v_a_4146_ = v___x_4170_;
goto v___jp_4139_;
}
}
v___jp_4171_:
{
lean_object* v___x_4175_; double v___x_4176_; double v___x_4177_; double v___x_4178_; double v___x_4179_; double v___x_4180_; lean_object* v___x_4181_; lean_object* v___x_4182_; lean_object* v___x_4183_; lean_object* v___x_4184_; 
v___x_4175_ = lean_io_mono_nanos_now();
v___x_4176_ = lean_float_of_nat(v___y_4172_);
lean_dec(v___y_4172_);
v___x_4177_ = lean_float_of_bits(4741671816366391296ULL);
v___x_4178_ = lean_float_div(v___x_4176_, v___x_4177_);
v___x_4179_ = lean_float_of_nat(v___x_4175_);
lean_dec(v___x_4175_);
v___x_4180_ = lean_float_div(v___x_4179_, v___x_4177_);
v___x_4181_ = lean_box_float(v___x_4178_);
v___x_4182_ = lean_box_float(v___x_4180_);
v___x_4183_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4183_, 0, v___x_4181_);
lean_ctor_set(v___x_4183_, 1, v___x_4182_);
v___x_4184_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4184_, 0, v_a_4174_);
lean_ctor_set(v___x_4184_, 1, v___x_4183_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__9(v_cls_3720_, v___x_3723_, v___x_3724_, v_options_3709_, v___x_4076_, v___y_4173_, v___f_4074_, v___x_4184_, v_a_3611_, v_a_3612_, v_a_3613_, v_a_3614_, v_a_3615_, v_a_3616_, v_a_3617_, v_a_3618_, v_a_3619_, v_a_3620_, v_a_3621_, v_a_3622_);
}
v___jp_4187_:
{
lean_object* v___x_4191_; 
v___x_4191_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4191_, 0, v_a_4190_);
v___y_4172_ = v___y_4188_;
v___y_4173_ = v___y_4189_;
v_a_4174_ = v___x_4191_;
goto v___jp_4171_;
}
v___jp_4192_:
{
if (lean_ptr_tag(v___y_4195_) == 0)
{
lean_object* v_a_4196_; lean_object* v___x_4198_; uint8_t v_isShared_4199_; uint8_t v_isSharedCheck_4203_; 
v_a_4196_ = lean_ctor_get(v___y_4195_, 0);
v_isSharedCheck_4203_ = !lean_is_exclusive(v___y_4195_);
if (v_isSharedCheck_4203_ == 0)
{
v___x_4198_ = v___y_4195_;
v_isShared_4199_ = v_isSharedCheck_4203_;
goto v_resetjp_4197_;
}
else
{
lean_inc(v_a_4196_);
lean_dec(v___y_4195_);
v___x_4198_ = lean_box(0);
v_isShared_4199_ = v_isSharedCheck_4203_;
goto v_resetjp_4197_;
}
v_resetjp_4197_:
{
lean_object* v___x_4201_; 
if (v_isShared_4199_ == 0)
{
lean_ctor_set_tag(v___x_4198_, 1);
v___x_4201_ = v___x_4198_;
goto v_reusejp_4200_;
}
else
{
lean_object* v_reuseFailAlloc_4202_; 
v_reuseFailAlloc_4202_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4202_, 0, v_a_4196_);
v___x_4201_ = v_reuseFailAlloc_4202_;
goto v_reusejp_4200_;
}
v_reusejp_4200_:
{
v___y_4172_ = v___y_4193_;
v___y_4173_ = v___y_4194_;
v_a_4174_ = v___x_4201_;
goto v___jp_4171_;
}
}
}
else
{
lean_object* v_a_4204_; 
v_a_4204_ = lean_ctor_get(v___y_4195_, 0);
lean_inc(v_a_4204_);
lean_dec_ref_known(v___y_4195_, 1);
v___y_4188_ = v___y_4193_;
v___y_4189_ = v___y_4194_;
v_a_4190_ = v_a_4204_;
goto v___jp_4187_;
}
}
v___jp_4205_:
{
if (lean_ptr_tag(v___y_4209_) == 0)
{
lean_object* v_a_4210_; lean_object* v___x_4212_; uint8_t v_isShared_4213_; uint8_t v_isSharedCheck_4234_; 
v_a_4210_ = lean_ctor_get(v___y_4209_, 0);
v_isSharedCheck_4234_ = !lean_is_exclusive(v___y_4209_);
if (v_isSharedCheck_4234_ == 0)
{
v___x_4212_ = v___y_4209_;
v_isShared_4213_ = v_isSharedCheck_4234_;
goto v_resetjp_4211_;
}
else
{
lean_inc(v_a_4210_);
lean_dec(v___y_4209_);
v___x_4212_ = lean_box(0);
v_isShared_4213_ = v_isSharedCheck_4234_;
goto v_resetjp_4211_;
}
v_resetjp_4211_:
{
lean_object* v_aig_4214_; lean_object* v_ref_4215_; lean_object* v_decls_4216_; lean_object* v___f_4217_; lean_object* v___f_4218_; 
v_aig_4214_ = lean_ctor_get(v_a_4210_, 0);
lean_inc_ref_n(v_aig_4214_, 2);
v_ref_4215_ = lean_ctor_get(v_a_4210_, 1);
v_decls_4216_ = lean_ctor_get(v_aig_4214_, 0);
lean_inc_ref(v_ref_4215_);
lean_inc(v_a_4210_);
v___f_4217_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__8___boxed), 5, 4);
lean_closure_set(v___f_4217_, 0, v_aig_4214_);
lean_closure_set(v___f_4217_, 1, v___x_3717_);
lean_closure_set(v___f_4217_, 2, v_a_4210_);
lean_closure_set(v___f_4217_, 3, v_ref_4215_);
lean_inc_ref(v___f_4217_);
v___f_4218_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__7___boxed), 13, 1);
lean_closure_set(v___f_4218_, 0, v___f_4217_);
if (v___x_4076_ == 0)
{
lean_object* v___x_4219_; lean_object* v___x_4220_; 
lean_del_object(v___x_4212_);
v___x_4219_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10(v_ctx_3608_, v_aig_4214_, v_goal_3609_, v_unusedHypotheses_3625_, v_reflectionResult_3610_, v_satExpr_3624_, v___x_3723_, v___x_3724_, v___f_3714_, v___y_4206_, v___f_3715_, v___f_4217_, v___x_3718_, v___x_3719_, v___f_4218_, v_a_4210_, v___x_4219_, v_a_3611_, v_a_3612_, v_a_3613_, v_a_3614_, v_a_3615_, v_a_3616_, v_a_3617_, v_a_3618_, v_a_3619_, v_a_3620_, v_a_3621_, v_a_3622_);
v___x_4220_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4220_, 0, _res.v0);
}
v___y_4193_ = v___y_4207_;
v___y_4194_ = v___y_4208_;
v___y_4195_ = v___x_4220_;
goto v___jp_4192_;
}
else
{
lean_object* v___x_4221_; lean_object* v___x_4222_; lean_object* v___x_4223_; lean_object* v___x_4224_; lean_object* v___x_4225_; lean_object* v___x_4226_; lean_object* v___x_4228_; 
v___x_4221_ = lean_array_get_size(v_decls_4216_);
v___x_4222_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_lratBitblaster___closed__7));
v___x_4223_ = l_Nat_reprFast(v___x_4221_);
v___x_4224_ = lean_string_append(v___x_4222_, v___x_4223_);
lean_dec_ref(v___x_4223_);
v___x_4225_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_lratBitblaster___closed__8));
v___x_4226_ = lean_string_append(v___x_4224_, v___x_4225_);
if (v_isShared_4213_ == 0)
{
lean_ctor_set_tag(v___x_4212_, 3);
lean_ctor_set(v___x_4212_, 0, v___x_4226_);
v___x_4228_ = v___x_4212_;
goto v_reusejp_4227_;
}
else
{
lean_object* v_reuseFailAlloc_4233_; 
v_reuseFailAlloc_4233_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4233_, 0, v___x_4226_);
v___x_4228_ = v_reuseFailAlloc_4233_;
goto v_reusejp_4227_;
}
v_reusejp_4227_:
{
lean_object* v___x_4229_; lean_object* v___y_4230_; uint8_t v___y_4231_; 
v___x_4229_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4229_, 0, v___x_4228_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__2___redArg(v_cls_3720_, v___x_4229_, v_a_3619_, v_a_3620_, v_a_3621_, v_a_3622_);
v___y_4230_ = _res.v0;
v___y_4231_ = _res.v1;
}
if (v___y_4231_ == 0)
{
lean_object* v___x_4232_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10(v_ctx_3608_, v_aig_4214_, v_goal_3609_, v_unusedHypotheses_3625_, v_reflectionResult_3610_, v_satExpr_3624_, v___x_3723_, v___x_3724_, v___f_3714_, v___y_4206_, v___f_3715_, v___f_4217_, v___x_3718_, v___x_3719_, v___f_4218_, v_a_4210_, v___y_4230_, v_a_3611_, v_a_3612_, v_a_3613_, v_a_3614_, v_a_3615_, v_a_3616_, v_a_3617_, v_a_3618_, v_a_3619_, v_a_3620_, v_a_3621_, v_a_3622_);
v___x_4232_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4232_, 0, _res.v0);
}
v___y_4193_ = v___y_4207_;
v___y_4194_ = v___y_4208_;
v___y_4195_ = v___x_4232_;
goto v___jp_4192_;
}
else
{
lean_dec_ref(v___f_4218_);
lean_dec_ref(v___f_4217_);
lean_dec_ref(v_aig_4214_);
lean_dec(v_a_4210_);
lean_dec_ref(v_unusedHypotheses_3625_);
lean_dec_ref(v_satExpr_3624_);
lean_dec_ref(v_reflectionResult_3610_);
lean_dec(v_goal_3609_);
lean_dec_ref(v_ctx_3608_);
v___y_4188_ = v___y_4207_;
v___y_4189_ = v___y_4208_;
v_a_4190_ = v___y_4230_;
goto v___jp_4187_;
}
}
}
}
}
else
{
lean_object* v_a_4235_; 
lean_dec_ref(v_unusedHypotheses_3625_);
lean_dec_ref(v_satExpr_3624_);
lean_dec_ref(v_reflectionResult_3610_);
lean_dec(v_goal_3609_);
lean_dec_ref(v_ctx_3608_);
v_a_4235_ = lean_ctor_get(v___y_4209_, 0);
lean_inc(v_a_4235_);
lean_dec_ref_known(v___y_4209_, 1);
v___y_4188_ = v___y_4207_;
v___y_4189_ = v___y_4208_;
v_a_4190_ = v_a_4235_;
goto v___jp_4187_;
}
}
v___jp_4236_:
{
lean_object* v___x_4244_; double v___x_4245_; double v___x_4246_; double v___x_4247_; double v___x_4248_; double v___x_4249_; lean_object* v___x_4250_; lean_object* v___x_4251_; lean_object* v___x_4252_; lean_object* v___x_4253_; lean_object* v___x_4254_; 
v___x_4244_ = lean_io_mono_nanos_now();
v___x_4245_ = lean_float_of_nat(v___y_4238_);
lean_dec(v___y_4238_);
v___x_4246_ = lean_float_of_bits(4741671816366391296ULL);
v___x_4247_ = lean_float_div(v___x_4245_, v___x_4246_);
v___x_4248_ = lean_float_of_nat(v___x_4244_);
lean_dec(v___x_4244_);
v___x_4249_ = lean_float_div(v___x_4248_, v___x_4246_);
v___x_4250_ = lean_box_float(v___x_4247_);
v___x_4251_ = lean_box_float(v___x_4249_);
v___x_4252_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4252_, 0, v___x_4250_);
lean_ctor_set(v___x_4252_, 1, v___x_4251_);
v___x_4253_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4253_, 0, v_a_4243_);
lean_ctor_set(v___x_4253_, 1, v___x_4252_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__8(v_cls_3720_, v___x_3723_, v___x_3724_, v_options_3709_, v___y_4240_, v___y_4242_, v___f_3716_, v___x_4253_, v_a_3611_, v_a_3612_, v_a_3613_, v_a_3614_, v_a_3615_, v_a_3616_, v_a_3617_, v_a_3618_, v_a_3619_, v_a_3620_, v_a_3621_, v_a_3622_);
v___x_4254_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4254_, 0, _res.v0);
}
v___y_4206_ = v___y_4237_;
v___y_4207_ = v___y_4239_;
v___y_4208_ = v___y_4241_;
v___y_4209_ = v___x_4254_;
goto v___jp_4205_;
}
v___jp_4255_:
{
lean_object* v___y_4260_; uint8_t v___y_4261_; lean_object* v___x_4262_; lean_object* v___y_4263_; uint8_t v___y_4264_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__4___redArg(v_a_3622_);
v___y_4260_ = _res.v0;
v___y_4261_ = _res.v1;
}
v___x_4262_ = lean_io_mono_nanos_now();
{
struct lean_results_1 _res = l_IO_lazyPure___redArg(v___f_3721_);
v___y_4263_ = _res.v0;
v___y_4264_ = _res.v1;
}
if (v___y_4264_ == 0)
{
lean_object* v___x_4265_; 
v___x_4265_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4265_, 0, v___y_4263_);
v___y_4237_ = v___y_4256_;
v___y_4238_ = v___x_4262_;
v___y_4239_ = v___y_4257_;
v___y_4240_ = v___y_4258_;
v___y_4241_ = v___y_4259_;
v___y_4242_ = v___y_4260_;
v_a_4243_ = v___x_4265_;
goto v___jp_4236_;
}
else
{
lean_object* v___x_4266_; lean_object* v___x_4267_; lean_object* v___x_4268_; lean_object* v___x_4269_; lean_object* v___x_4270_; 
v___x_4266_ = lean_io_error_to_string(v___y_4263_);
v___x_4267_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4267_, 0, v___x_4266_);
v___x_4268_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4268_, 0, v___x_4267_);
lean_inc(v_ref_3711_);
v___x_4269_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4269_, 0, v_ref_3711_);
lean_ctor_set(v___x_4269_, 1, v___x_4268_);
v___x_4270_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4270_, 0, v___x_4269_);
v___y_4237_ = v___y_4256_;
v___y_4238_ = v___x_4262_;
v___y_4239_ = v___y_4257_;
v___y_4240_ = v___y_4258_;
v___y_4241_ = v___y_4259_;
v___y_4242_ = v___y_4260_;
v_a_4243_ = v___x_4270_;
goto v___jp_4236_;
}
}
v___jp_4271_:
{
lean_object* v___y_4272_; uint8_t v___y_4273_; lean_object* v___x_4274_; uint8_t v___x_4275_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__4___redArg(v_a_3622_);
v___y_4272_ = _res.v0;
v___y_4273_ = _res.v1;
}
v___x_4274_ = l_Lean_trace_profiler_useHeartbeats;
v___x_4275_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__1(v_options_3709_, v___x_4274_);
if (v___x_4275_ == 0)
{
lean_object* v___x_4276_; 
v___x_4276_ = lean_io_mono_nanos_now();
if (v___x_4076_ == 0)
{
lean_object* v___x_4277_; uint8_t v___x_4278_; 
v___x_4277_ = l_Lean_trace_profiler;
v___x_4278_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__1(v_options_3709_, v___x_4277_);
if (v___x_4278_ == 0)
{
lean_object* v___x_4279_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__4(v___f_3721_, v_a_3612_, v_a_3613_, v_a_3614_, v_a_3615_, v_a_3616_, v_a_3617_, v_a_3618_, v_a_3619_, v_a_3620_, v_a_3621_, v_a_3622_);
v___x_4279_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4279_, 0, _res.v0);
}
v___y_4206_ = v___x_4274_;
v___y_4207_ = v___x_4276_;
v___y_4208_ = v___y_4272_;
v___y_4209_ = v___x_4279_;
goto v___jp_4205_;
}
else
{
v___y_4256_ = v___x_4274_;
v___y_4257_ = v___x_4276_;
v___y_4258_ = v___x_4076_;
v___y_4259_ = v___y_4272_;
goto v___jp_4255_;
}
}
else
{
v___y_4256_ = v___x_4274_;
v___y_4257_ = v___x_4276_;
v___y_4258_ = v___x_4076_;
v___y_4259_ = v___y_4272_;
goto v___jp_4255_;
}
}
else
{
lean_object* v___x_4280_; 
v___x_4280_ = lean_io_get_num_heartbeats();
if (v___x_4076_ == 0)
{
lean_object* v___x_4281_; uint8_t v___x_4282_; 
v___x_4281_ = l_Lean_trace_profiler;
v___x_4282_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__1(v_options_3709_, v___x_4281_);
if (v___x_4282_ == 0)
{
lean_object* v___x_4283_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__4(v___f_3721_, v_a_3612_, v_a_3613_, v_a_3614_, v_a_3615_, v_a_3616_, v_a_3617_, v_a_3618_, v_a_3619_, v_a_3620_, v_a_3621_, v_a_3622_);
v___x_4283_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4283_, 0, _res.v0);
}
v___y_4109_ = v___x_4274_;
v___y_4110_ = v___x_4280_;
v___y_4111_ = v___y_4272_;
v___y_4112_ = v___x_4283_;
goto v___jp_4108_;
}
else
{
v___y_4156_ = v___x_4274_;
v___y_4157_ = v___x_4280_;
v___y_4158_ = v___x_4076_;
v___y_4159_ = v___y_4272_;
goto v___jp_4155_;
}
}
else
{
v___y_4156_ = v___x_4274_;
v___y_4157_ = v___x_4280_;
v___y_4158_ = v___x_4076_;
v___y_4159_ = v___y_4272_;
goto v___jp_4155_;
}
}
}
}
v___jp_3626_:
{
lean_object* v___y_3630_; uint8_t v___y_3631_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_ReifyM_atomsAssignmentMap___redArg(v___y_3629_);
v___y_3630_ = _res.v0;
v___y_3631_ = _res.v1;
}
if (v___y_3631_ == 0)
{
lean_object* v___x_3632_; lean_object* v___x_3633_; lean_object* v___x_3634_; lean_object* v___x_3635_; lean_object* v___x_3636_; lean_object* v___x_3637_; lean_object* v___x_3638_; uint8_t v_tag_3639_; 
v___x_3632_ = l_Lean_Meta_Tactic_BVDecide_reconstructCounterExample(v___y_3628_, v___y_3627_, v___y_3630_);
lean_dec(v___y_3630_);
lean_dec_ref(v___y_3627_);
v___x_3633_ = lean_unsigned_to_nat(0u);
v___x_3634_ = lean_array_get_size(v___x_3632_);
v___x_3635_ = l_Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__1(v___x_3632_, v___x_3633_, v___x_3634_);
lean_dec_ref(v___x_3632_);
v___x_3636_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10___closed__0));
v___x_3637_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3637_, 0, v_goal_3609_);
lean_ctor_set(v___x_3637_, 1, v_unusedHypotheses_3625_);
lean_ctor_set(v___x_3637_, 2, v___x_3635_);
lean_ctor_set(v___x_3637_, 3, v___x_3636_);
v___x_3638_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3638_, 0, v___x_3637_);
v_tag_3639_ = 0;
struct lean_results_1 _res = {v___x_3638_, v_tag_3639_};
return _res;
}
else
{
uint8_t v_tag_3640_; 
lean_dec_ref(v___y_3628_);
lean_dec_ref(v___y_3627_);
lean_dec_ref(v_unusedHypotheses_3625_);
lean_dec(v_goal_3609_);
v_tag_3640_ = 1;
struct lean_results_1 _res = {v___y_3630_, v_tag_3640_};
return _res;
}
}
v___jp_3641_:
{
lean_object* v___y_3654_; uint8_t v___y_3655_; 
lean_inc_ref(v___y_3642_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof(v___y_3642_, v_ctx_3608_, v_reflectionResult_3610_, v___y_3650_, v___y_3651_, v___y_3652_, v___y_3653_);
v___y_3654_ = _res.v0;
v___y_3655_ = _res.v1;
}
if (v___y_3655_ == 0)
{
lean_object* v___y_3656_; uint8_t v___y_3657_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_SatAtBVLogical_proveFalse(v_satExpr_3624_, v___y_3654_, v___y_3643_, v___y_3644_, v___y_3645_, v___y_3646_, v___y_3647_, v___y_3648_, v___y_3649_, v___y_3650_, v___y_3651_, v___y_3652_, v___y_3653_);
v___y_3656_ = _res.v0;
v___y_3657_ = _res.v1;
}
if (v___y_3657_ == 0)
{
lean_object* v___y_3658_; uint8_t v___y_3659_; lean_object* v___x_3660_; uint8_t v_tag_3661_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3___redArg(v_goal_3609_, v___y_3656_, v___y_3651_);
v___y_3658_ = _res.v0;
v___y_3659_ = _res.v1;
}
lean_dec(v___y_3658_);
v___x_3660_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3660_, 0, v___y_3642_);
v_tag_3661_ = 0;
struct lean_results_1 _res = {v___x_3660_, v_tag_3661_};
return _res;
}
else
{
uint8_t v_tag_3662_; 
lean_dec_ref(v___y_3642_);
lean_dec(v_goal_3609_);
v_tag_3662_ = 1;
struct lean_results_1 _res = {v___y_3656_, v_tag_3662_};
return _res;
}
}
else
{
uint8_t v_tag_3663_; 
lean_dec_ref(v___y_3642_);
lean_dec_ref(v_satExpr_3624_);
lean_dec(v_goal_3609_);
v_tag_3663_ = 1;
struct lean_results_1 _res = {v___y_3654_, v_tag_3663_};
return _res;
}
}
v___jp_3664_:
{
if (lean_ptr_tag(v___y_3678_) == 0)
{
lean_object* v_a_3679_; 
v_a_3679_ = lean_ctor_get(v___y_3678_, 0);
lean_inc(v_a_3679_);
lean_dec_ref_known(v___y_3678_, 1);
if (lean_obj_tag(v_a_3679_) == 0)
{
lean_object* v_toCold_3680_; lean_object* v_options_3681_; uint8_t v_hasTrace_3682_; 
lean_inc_ref(v_unusedHypotheses_3625_);
lean_dec_ref(v_satExpr_3624_);
lean_dec_ref(v_reflectionResult_3610_);
lean_dec_ref(v_ctx_3608_);
v_toCold_3680_ = lean_ctor_get(v___y_3668_, 0);
v_options_3681_ = lean_ctor_get(v_toCold_3680_, 2);
v_hasTrace_3682_ = lean_ctor_get_uint8(v_options_3681_, sizeof(void*)*1);
if (v_hasTrace_3682_ == 0)
{
lean_object* v_a_3683_; 
v_a_3683_ = lean_ctor_get(v_a_3679_, 0);
lean_inc(v_a_3683_);
lean_dec_ref_known(v_a_3679_, 1);
v___y_3627_ = v_a_3683_;
v___y_3628_ = v___y_3669_;
v___y_3629_ = v___y_3673_;
goto v___jp_3626_;
}
else
{
lean_object* v_a_3684_; lean_object* v_inheritedTraceOptions_3685_; lean_object* v___x_3686_; lean_object* v___x_3687_; uint8_t v___x_3688_; 
v_a_3684_ = lean_ctor_get(v_a_3679_, 0);
lean_inc(v_a_3684_);
lean_dec_ref_known(v_a_3679_, 1);
v_inheritedTraceOptions_3685_ = lean_ctor_get(v_toCold_3680_, 11);
v___x_3686_ = ((lean_object*)(l_Lean_Options_set___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl_spec__1___closed__1));
lean_inc(v___y_3667_);
v___x_3687_ = l_Lean_Name_append(v___x_3686_, v___y_3667_);
v___x_3688_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3685_, v_options_3681_, v___x_3687_);
lean_dec(v___x_3687_);
if (v___x_3688_ == 0)
{
v___y_3627_ = v_a_3684_;
v___y_3628_ = v___y_3669_;
v___y_3629_ = v___y_3673_;
goto v___jp_3626_;
}
else
{
lean_object* v___x_3689_; lean_object* v___y_3690_; uint8_t v___y_3691_; 
v___x_3689_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10___closed__2, &l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10___closed__2);
lean_inc(v___y_3667_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__2___redArg(v___y_3667_, v___x_3689_, v___y_3665_, v___y_3670_, v___y_3668_, v___y_3675_);
v___y_3690_ = _res.v0;
v___y_3691_ = _res.v1;
}
if (v___y_3691_ == 0)
{
lean_dec(v___y_3690_);
v___y_3627_ = v_a_3684_;
v___y_3628_ = v___y_3669_;
v___y_3629_ = v___y_3673_;
goto v___jp_3626_;
}
else
{
uint8_t v_tag_3692_; 
lean_dec(v_a_3684_);
lean_dec_ref(v___y_3669_);
lean_dec_ref(v_unusedHypotheses_3625_);
lean_dec(v_goal_3609_);
v_tag_3692_ = 1;
struct lean_results_1 _res = {v___y_3690_, v_tag_3692_};
return _res;
}
}
}
}
else
{
lean_object* v_toCold_3693_; lean_object* v_options_3694_; uint8_t v_hasTrace_3695_; 
lean_dec_ref(v___y_3669_);
v_toCold_3693_ = lean_ctor_get(v___y_3668_, 0);
v_options_3694_ = lean_ctor_get(v_toCold_3693_, 2);
v_hasTrace_3695_ = lean_ctor_get_uint8(v_options_3694_, sizeof(void*)*1);
if (v_hasTrace_3695_ == 0)
{
lean_object* v_a_3696_; 
v_a_3696_ = lean_ctor_get(v_a_3679_, 0);
lean_inc(v_a_3696_);
lean_dec_ref_known(v_a_3679_, 1);
v___y_3642_ = v_a_3696_;
v___y_3643_ = v___y_3676_;
v___y_3644_ = v___y_3673_;
v___y_3645_ = v___y_3666_;
v___y_3646_ = v___y_3672_;
v___y_3647_ = v___y_3677_;
v___y_3648_ = v___y_3671_;
v___y_3649_ = v___y_3674_;
v___y_3650_ = v___y_3665_;
v___y_3651_ = v___y_3670_;
v___y_3652_ = v___y_3668_;
v___y_3653_ = v___y_3675_;
goto v___jp_3641_;
}
else
{
lean_object* v_a_3697_; lean_object* v_inheritedTraceOptions_3698_; lean_object* v___x_3699_; lean_object* v___x_3700_; uint8_t v___x_3701_; 
v_a_3697_ = lean_ctor_get(v_a_3679_, 0);
lean_inc(v_a_3697_);
lean_dec_ref_known(v_a_3679_, 1);
v_inheritedTraceOptions_3698_ = lean_ctor_get(v_toCold_3693_, 11);
v___x_3699_ = ((lean_object*)(l_Lean_Options_set___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl_spec__1___closed__1));
lean_inc(v___y_3667_);
v___x_3700_ = l_Lean_Name_append(v___x_3699_, v___y_3667_);
v___x_3701_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3698_, v_options_3694_, v___x_3700_);
lean_dec(v___x_3700_);
if (v___x_3701_ == 0)
{
v___y_3642_ = v_a_3697_;
v___y_3643_ = v___y_3676_;
v___y_3644_ = v___y_3673_;
v___y_3645_ = v___y_3666_;
v___y_3646_ = v___y_3672_;
v___y_3647_ = v___y_3677_;
v___y_3648_ = v___y_3671_;
v___y_3649_ = v___y_3674_;
v___y_3650_ = v___y_3665_;
v___y_3651_ = v___y_3670_;
v___y_3652_ = v___y_3668_;
v___y_3653_ = v___y_3675_;
goto v___jp_3641_;
}
else
{
lean_object* v___x_3702_; lean_object* v___y_3703_; uint8_t v___y_3704_; 
v___x_3702_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10___closed__4, &l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10___closed__4_once, _init_l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10___closed__4);
lean_inc(v___y_3667_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__2___redArg(v___y_3667_, v___x_3702_, v___y_3665_, v___y_3670_, v___y_3668_, v___y_3675_);
v___y_3703_ = _res.v0;
v___y_3704_ = _res.v1;
}
if (v___y_3704_ == 0)
{
lean_dec(v___y_3703_);
v___y_3642_ = v_a_3697_;
v___y_3643_ = v___y_3676_;
v___y_3644_ = v___y_3673_;
v___y_3645_ = v___y_3666_;
v___y_3646_ = v___y_3672_;
v___y_3647_ = v___y_3677_;
v___y_3648_ = v___y_3671_;
v___y_3649_ = v___y_3674_;
v___y_3650_ = v___y_3665_;
v___y_3651_ = v___y_3670_;
v___y_3652_ = v___y_3668_;
v___y_3653_ = v___y_3675_;
goto v___jp_3641_;
}
else
{
uint8_t v_tag_3705_; 
lean_dec(v_a_3697_);
lean_dec_ref(v_satExpr_3624_);
lean_dec_ref(v_reflectionResult_3610_);
lean_dec(v_goal_3609_);
lean_dec_ref(v_ctx_3608_);
v_tag_3705_ = 1;
struct lean_results_1 _res = {v___y_3703_, v_tag_3705_};
return _res;
}
}
}
}
}
else
{
lean_object* v_a_3706_; uint8_t v_tag_3707_; 
lean_dec_ref(v___y_3669_);
lean_dec_ref(v_satExpr_3624_);
lean_dec_ref(v_reflectionResult_3610_);
lean_dec(v_goal_3609_);
lean_dec_ref(v_ctx_3608_);
v_a_3706_ = lean_ctor_get(v___y_3678_, 0);
lean_inc(v_a_3706_);
lean_dec_ref_known(v___y_3678_, 1);
v_tag_3707_ = 1;
struct lean_results_1 _res = {v_a_3706_, v_tag_3707_};
return _res;
}
}
v___jp_3725_:
{
lean_object* v___x_3745_; double v___x_3746_; double v___x_3747_; lean_object* v___x_3748_; lean_object* v___x_3749_; lean_object* v___x_3750_; lean_object* v___x_3751_; lean_object* v___x_3752_; 
v___x_3745_ = lean_io_get_num_heartbeats();
v___x_3746_ = lean_float_of_nat(v___y_3743_);
lean_dec(v___y_3743_);
v___x_3747_ = lean_float_of_nat(v___x_3745_);
lean_dec(v___x_3745_);
v___x_3748_ = lean_box_float(v___x_3746_);
v___x_3749_ = lean_box_float(v___x_3747_);
v___x_3750_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3750_, 0, v___x_3748_);
lean_ctor_set(v___x_3750_, 1, v___x_3749_);
v___x_3751_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3751_, 0, v_a_3744_);
lean_ctor_set(v___x_3751_, 1, v___x_3750_);
lean_inc(v___y_3729_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__5(v___y_3729_, v___x_3723_, v___x_3724_, v___y_3736_, v___y_3727_, v___y_3739_, v___f_3714_, v___x_3751_, v___y_3730_, v___y_3741_, v___y_3737_, v___y_3728_, v___y_3735_, v___y_3742_, v___y_3734_, v___y_3738_, v___y_3726_, v___y_3733_, v___y_3731_, v___y_3740_);
v___x_3752_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3752_, 0, _res.v0);
}
v___y_3665_ = v___y_3726_;
v___y_3666_ = v___y_3728_;
v___y_3667_ = v___y_3729_;
v___y_3668_ = v___y_3731_;
v___y_3669_ = v___y_3732_;
v___y_3670_ = v___y_3733_;
v___y_3671_ = v___y_3734_;
v___y_3672_ = v___y_3735_;
v___y_3673_ = v___y_3737_;
v___y_3674_ = v___y_3738_;
v___y_3675_ = v___y_3740_;
v___y_3676_ = v___y_3741_;
v___y_3677_ = v___y_3742_;
v___y_3678_ = v___x_3752_;
goto v___jp_3664_;
}
v___jp_3753_:
{
lean_object* v___x_3773_; double v___x_3774_; double v___x_3775_; double v___x_3776_; double v___x_3777_; double v___x_3778_; lean_object* v___x_3779_; lean_object* v___x_3780_; lean_object* v___x_3781_; lean_object* v___x_3782_; lean_object* v___x_3783_; 
v___x_3773_ = lean_io_mono_nanos_now();
v___x_3774_ = lean_float_of_nat(v___y_3756_);
lean_dec(v___y_3756_);
v___x_3775_ = lean_float_of_bits(4741671816366391296ULL);
v___x_3776_ = lean_float_div(v___x_3774_, v___x_3775_);
v___x_3777_ = lean_float_of_nat(v___x_3773_);
lean_dec(v___x_3773_);
v___x_3778_ = lean_float_div(v___x_3777_, v___x_3775_);
v___x_3779_ = lean_box_float(v___x_3776_);
v___x_3780_ = lean_box_float(v___x_3778_);
v___x_3781_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3781_, 0, v___x_3779_);
lean_ctor_set(v___x_3781_, 1, v___x_3780_);
v___x_3782_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3782_, 0, v_a_3772_);
lean_ctor_set(v___x_3782_, 1, v___x_3781_);
lean_inc(v___y_3758_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__5(v___y_3758_, v___x_3723_, v___x_3724_, v___y_3765_, v___y_3755_, v___y_3768_, v___f_3714_, v___x_3782_, v___y_3759_, v___y_3770_, v___y_3766_, v___y_3757_, v___y_3764_, v___y_3771_, v___y_3763_, v___y_3767_, v___y_3754_, v___y_3762_, v___y_3760_, v___y_3769_);
v___x_3783_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3783_, 0, _res.v0);
}
v___y_3665_ = v___y_3754_;
v___y_3666_ = v___y_3757_;
v___y_3667_ = v___y_3758_;
v___y_3668_ = v___y_3760_;
v___y_3669_ = v___y_3761_;
v___y_3670_ = v___y_3762_;
v___y_3671_ = v___y_3763_;
v___y_3672_ = v___y_3764_;
v___y_3673_ = v___y_3766_;
v___y_3674_ = v___y_3767_;
v___y_3675_ = v___y_3769_;
v___y_3676_ = v___y_3770_;
v___y_3677_ = v___y_3771_;
v___y_3678_ = v___x_3783_;
goto v___jp_3664_;
}
v___jp_3784_:
{
lean_object* v___y_3808_; uint8_t v___y_3809_; lean_object* v___x_3810_; uint8_t v___x_3811_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__4___redArg(v___y_3805_);
v___y_3808_ = _res.v0;
v___y_3809_ = _res.v1;
}
v___x_3810_ = l_Lean_trace_profiler_useHeartbeats;
v___x_3811_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__1(v___y_3800_, v___x_3810_);
if (v___x_3811_ == 0)
{
lean_object* v___x_3812_; lean_object* v___y_3813_; uint8_t v___y_3814_; 
v___x_3812_ = lean_io_mono_nanos_now();
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_runExternal(v___y_3806_, v___y_3790_, v___y_3789_, v___y_3807_, v___y_3788_, v___y_3797_, v___y_3787_, v___y_3794_, v___y_3805_);
v___y_3813_ = _res.v0;
v___y_3814_ = _res.v1;
}
if (v___y_3814_ == 0)
{
lean_object* v___x_3815_; 
v___x_3815_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3815_, 0, v___y_3813_);
v___y_3754_ = v___y_3786_;
v___y_3755_ = v___y_3785_;
v___y_3756_ = v___x_3812_;
v___y_3757_ = v___y_3791_;
v___y_3758_ = v___y_3792_;
v___y_3759_ = v___y_3793_;
v___y_3760_ = v___y_3794_;
v___y_3761_ = v___y_3795_;
v___y_3762_ = v___y_3796_;
v___y_3763_ = v___y_3798_;
v___y_3764_ = v___y_3799_;
v___y_3765_ = v___y_3800_;
v___y_3766_ = v___y_3801_;
v___y_3767_ = v___y_3802_;
v___y_3768_ = v___y_3808_;
v___y_3769_ = v___y_3805_;
v___y_3770_ = v___y_3803_;
v___y_3771_ = v___y_3804_;
v_a_3772_ = v___x_3815_;
goto v___jp_3753_;
}
else
{
lean_object* v___x_3816_; 
v___x_3816_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3816_, 0, v___y_3813_);
v___y_3754_ = v___y_3786_;
v___y_3755_ = v___y_3785_;
v___y_3756_ = v___x_3812_;
v___y_3757_ = v___y_3791_;
v___y_3758_ = v___y_3792_;
v___y_3759_ = v___y_3793_;
v___y_3760_ = v___y_3794_;
v___y_3761_ = v___y_3795_;
v___y_3762_ = v___y_3796_;
v___y_3763_ = v___y_3798_;
v___y_3764_ = v___y_3799_;
v___y_3765_ = v___y_3800_;
v___y_3766_ = v___y_3801_;
v___y_3767_ = v___y_3802_;
v___y_3768_ = v___y_3808_;
v___y_3769_ = v___y_3805_;
v___y_3770_ = v___y_3803_;
v___y_3771_ = v___y_3804_;
v_a_3772_ = v___x_3816_;
goto v___jp_3753_;
}
}
else
{
lean_object* v___x_3817_; lean_object* v___y_3818_; uint8_t v___y_3819_; 
v___x_3817_ = lean_io_get_num_heartbeats();
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_runExternal(v___y_3806_, v___y_3790_, v___y_3789_, v___y_3807_, v___y_3788_, v___y_3797_, v___y_3787_, v___y_3794_, v___y_3805_);
v___y_3818_ = _res.v0;
v___y_3819_ = _res.v1;
}
if (v___y_3819_ == 0)
{
lean_object* v___x_3820_; 
v___x_3820_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3820_, 0, v___y_3818_);
v___y_3726_ = v___y_3786_;
v___y_3727_ = v___y_3785_;
v___y_3728_ = v___y_3791_;
v___y_3729_ = v___y_3792_;
v___y_3730_ = v___y_3793_;
v___y_3731_ = v___y_3794_;
v___y_3732_ = v___y_3795_;
v___y_3733_ = v___y_3796_;
v___y_3734_ = v___y_3798_;
v___y_3735_ = v___y_3799_;
v___y_3736_ = v___y_3800_;
v___y_3737_ = v___y_3801_;
v___y_3738_ = v___y_3802_;
v___y_3739_ = v___y_3808_;
v___y_3740_ = v___y_3805_;
v___y_3741_ = v___y_3803_;
v___y_3742_ = v___y_3804_;
v___y_3743_ = v___x_3817_;
v_a_3744_ = v___x_3820_;
goto v___jp_3725_;
}
else
{
lean_object* v___x_3821_; 
v___x_3821_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3821_, 0, v___y_3818_);
v___y_3726_ = v___y_3786_;
v___y_3727_ = v___y_3785_;
v___y_3728_ = v___y_3791_;
v___y_3729_ = v___y_3792_;
v___y_3730_ = v___y_3793_;
v___y_3731_ = v___y_3794_;
v___y_3732_ = v___y_3795_;
v___y_3733_ = v___y_3796_;
v___y_3734_ = v___y_3798_;
v___y_3735_ = v___y_3799_;
v___y_3736_ = v___y_3800_;
v___y_3737_ = v___y_3801_;
v___y_3738_ = v___y_3802_;
v___y_3739_ = v___y_3808_;
v___y_3740_ = v___y_3805_;
v___y_3741_ = v___y_3803_;
v___y_3742_ = v___y_3804_;
v___y_3743_ = v___x_3817_;
v_a_3744_ = v___x_3821_;
goto v___jp_3725_;
}
}
}
v___jp_3822_:
{
if (lean_ptr_tag(v___y_3837_) == 0)
{
lean_object* v_toCold_3838_; lean_object* v_options_3839_; uint8_t v_hasTrace_3840_; 
v_toCold_3838_ = lean_ctor_get(v___y_3827_, 0);
v_options_3839_ = lean_ctor_get(v_toCold_3838_, 2);
v_hasTrace_3840_ = lean_ctor_get_uint8(v_options_3839_, sizeof(void*)*1);
if (v_hasTrace_3840_ == 0)
{
lean_object* v_config_3841_; lean_object* v_a_3842_; lean_object* v_solver_3843_; lean_object* v_lratPath_3844_; lean_object* v_timeout_3845_; uint8_t v_trimProofs_3846_; uint8_t v_binaryProofs_3847_; uint8_t v_solverMode_3848_; lean_object* v___x_3849_; 
v_config_3841_ = lean_ctor_get(v_ctx_3608_, 5);
v_a_3842_ = lean_ctor_get(v___y_3837_, 0);
lean_inc(v_a_3842_);
lean_dec_ref_known(v___y_3837_, 1);
v_solver_3843_ = lean_ctor_get(v_ctx_3608_, 3);
v_lratPath_3844_ = lean_ctor_get(v_ctx_3608_, 4);
v_timeout_3845_ = lean_ctor_get(v_config_3841_, 0);
v_trimProofs_3846_ = lean_ctor_get_uint8(v_config_3841_, sizeof(void*)*3);
v_binaryProofs_3847_ = lean_ctor_get_uint8(v_config_3841_, sizeof(void*)*3 + 1);
v_solverMode_3848_ = lean_ctor_get_uint8(v_config_3841_, sizeof(void*)*3 + 10);
lean_inc(v_timeout_3845_);
lean_inc_ref(v_lratPath_3844_);
lean_inc_ref(v_solver_3843_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_runExternal(v_a_3842_, v_solver_3843_, v_lratPath_3844_, v_trimProofs_3846_, v_timeout_3845_, v_binaryProofs_3847_, v_solverMode_3848_, v___y_3827_, v___y_3835_);
v___x_3849_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3849_, 0, _res.v0);
}
v___y_3665_ = v___y_3823_;
v___y_3666_ = v___y_3824_;
v___y_3667_ = v___y_3825_;
v___y_3668_ = v___y_3827_;
v___y_3669_ = v___y_3828_;
v___y_3670_ = v___y_3829_;
v___y_3671_ = v___y_3830_;
v___y_3672_ = v___y_3831_;
v___y_3673_ = v___y_3832_;
v___y_3674_ = v___y_3833_;
v___y_3675_ = v___y_3835_;
v___y_3676_ = v___y_3836_;
v___y_3677_ = v___y_3834_;
v___y_3678_ = v___x_3849_;
goto v___jp_3664_;
}
else
{
lean_object* v_config_3850_; lean_object* v_a_3851_; lean_object* v_solver_3852_; lean_object* v_lratPath_3853_; lean_object* v_timeout_3854_; uint8_t v_trimProofs_3855_; uint8_t v_binaryProofs_3856_; uint8_t v_solverMode_3857_; lean_object* v_inheritedTraceOptions_3858_; lean_object* v___x_3859_; lean_object* v___x_3860_; uint8_t v___x_3861_; 
v_config_3850_ = lean_ctor_get(v_ctx_3608_, 5);
v_a_3851_ = lean_ctor_get(v___y_3837_, 0);
lean_inc(v_a_3851_);
lean_dec_ref_known(v___y_3837_, 1);
v_solver_3852_ = lean_ctor_get(v_ctx_3608_, 3);
v_lratPath_3853_ = lean_ctor_get(v_ctx_3608_, 4);
v_timeout_3854_ = lean_ctor_get(v_config_3850_, 0);
v_trimProofs_3855_ = lean_ctor_get_uint8(v_config_3850_, sizeof(void*)*3);
v_binaryProofs_3856_ = lean_ctor_get_uint8(v_config_3850_, sizeof(void*)*3 + 1);
v_solverMode_3857_ = lean_ctor_get_uint8(v_config_3850_, sizeof(void*)*3 + 10);
v_inheritedTraceOptions_3858_ = lean_ctor_get(v_toCold_3838_, 11);
v___x_3859_ = ((lean_object*)(l_Lean_Options_set___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl_spec__1___closed__1));
lean_inc(v___y_3825_);
v___x_3860_ = l_Lean_Name_append(v___x_3859_, v___y_3825_);
v___x_3861_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3858_, v_options_3839_, v___x_3860_);
lean_dec(v___x_3860_);
if (v___x_3861_ == 0)
{
lean_object* v___x_3862_; uint8_t v___x_3863_; 
v___x_3862_ = l_Lean_trace_profiler;
v___x_3863_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__1(v_options_3839_, v___x_3862_);
if (v___x_3863_ == 0)
{
lean_object* v___x_3864_; 
lean_inc(v_timeout_3854_);
lean_inc_ref(v_lratPath_3853_);
lean_inc_ref(v_solver_3852_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_runExternal(v_a_3851_, v_solver_3852_, v_lratPath_3853_, v_trimProofs_3855_, v_timeout_3854_, v_binaryProofs_3856_, v_solverMode_3857_, v___y_3827_, v___y_3835_);
v___x_3864_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3864_, 0, _res.v0);
}
v___y_3665_ = v___y_3823_;
v___y_3666_ = v___y_3824_;
v___y_3667_ = v___y_3825_;
v___y_3668_ = v___y_3827_;
v___y_3669_ = v___y_3828_;
v___y_3670_ = v___y_3829_;
v___y_3671_ = v___y_3830_;
v___y_3672_ = v___y_3831_;
v___y_3673_ = v___y_3832_;
v___y_3674_ = v___y_3833_;
v___y_3675_ = v___y_3835_;
v___y_3676_ = v___y_3836_;
v___y_3677_ = v___y_3834_;
v___y_3678_ = v___x_3864_;
goto v___jp_3664_;
}
else
{
lean_inc_ref(v_solver_3852_);
lean_inc_ref(v_lratPath_3853_);
lean_inc(v_timeout_3854_);
v___y_3785_ = v___x_3861_;
v___y_3786_ = v___y_3823_;
v___y_3787_ = v_solverMode_3857_;
v___y_3788_ = v_timeout_3854_;
v___y_3789_ = v_lratPath_3853_;
v___y_3790_ = v_solver_3852_;
v___y_3791_ = v___y_3824_;
v___y_3792_ = v___y_3825_;
v___y_3793_ = v___y_3826_;
v___y_3794_ = v___y_3827_;
v___y_3795_ = v___y_3828_;
v___y_3796_ = v___y_3829_;
v___y_3797_ = v_binaryProofs_3856_;
v___y_3798_ = v___y_3830_;
v___y_3799_ = v___y_3831_;
v___y_3800_ = v_options_3839_;
v___y_3801_ = v___y_3832_;
v___y_3802_ = v___y_3833_;
v___y_3803_ = v___y_3836_;
v___y_3804_ = v___y_3834_;
v___y_3805_ = v___y_3835_;
v___y_3806_ = v_a_3851_;
v___y_3807_ = v_trimProofs_3855_;
goto v___jp_3784_;
}
}
else
{
lean_inc_ref(v_solver_3852_);
lean_inc_ref(v_lratPath_3853_);
lean_inc(v_timeout_3854_);
v___y_3785_ = v___x_3861_;
v___y_3786_ = v___y_3823_;
v___y_3787_ = v_solverMode_3857_;
v___y_3788_ = v_timeout_3854_;
v___y_3789_ = v_lratPath_3853_;
v___y_3790_ = v_solver_3852_;
v___y_3791_ = v___y_3824_;
v___y_3792_ = v___y_3825_;
v___y_3793_ = v___y_3826_;
v___y_3794_ = v___y_3827_;
v___y_3795_ = v___y_3828_;
v___y_3796_ = v___y_3829_;
v___y_3797_ = v_binaryProofs_3856_;
v___y_3798_ = v___y_3830_;
v___y_3799_ = v___y_3831_;
v___y_3800_ = v_options_3839_;
v___y_3801_ = v___y_3832_;
v___y_3802_ = v___y_3833_;
v___y_3803_ = v___y_3836_;
v___y_3804_ = v___y_3834_;
v___y_3805_ = v___y_3835_;
v___y_3806_ = v_a_3851_;
v___y_3807_ = v_trimProofs_3855_;
goto v___jp_3784_;
}
}
}
else
{
lean_object* v_a_3865_; uint8_t v_tag_3866_; 
lean_dec_ref(v___y_3828_);
lean_dec_ref(v_satExpr_3624_);
lean_dec_ref(v_reflectionResult_3610_);
lean_dec(v_goal_3609_);
lean_dec_ref(v_ctx_3608_);
v_a_3865_ = lean_ctor_get(v___y_3837_, 0);
lean_inc(v_a_3865_);
lean_dec_ref_known(v___y_3837_, 1);
v_tag_3866_ = 1;
struct lean_results_1 _res = {v_a_3865_, v_tag_3866_};
return _res;
}
}
v___jp_3867_:
{
lean_object* v___x_3887_; double v___x_3888_; double v___x_3889_; lean_object* v___x_3890_; lean_object* v___x_3891_; lean_object* v___x_3892_; lean_object* v___x_3893_; lean_object* v___x_3894_; 
v___x_3887_ = lean_io_get_num_heartbeats();
v___x_3888_ = lean_float_of_nat(v___y_3872_);
lean_dec(v___y_3872_);
v___x_3889_ = lean_float_of_nat(v___x_3887_);
lean_dec(v___x_3887_);
v___x_3890_ = lean_box_float(v___x_3888_);
v___x_3891_ = lean_box_float(v___x_3889_);
v___x_3892_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3892_, 0, v___x_3890_);
lean_ctor_set(v___x_3892_, 1, v___x_3891_);
v___x_3893_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3893_, 0, v_a_3886_);
lean_ctor_set(v___x_3893_, 1, v___x_3892_);
lean_inc(v___y_3871_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__6(v___y_3871_, v___x_3723_, v___x_3724_, v___y_3869_, v___y_3873_, v___y_3878_, v___f_3715_, v___x_3893_, v___y_3874_, v___y_3884_, v___y_3881_, v___y_3870_, v___y_3880_, v___y_3885_, v___y_3879_, v___y_3882_, v___y_3868_, v___y_3877_, v___y_3875_, v___y_3883_);
v___x_3894_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3894_, 0, _res.v0);
}
v___y_3823_ = v___y_3868_;
v___y_3824_ = v___y_3870_;
v___y_3825_ = v___y_3871_;
v___y_3826_ = v___y_3874_;
v___y_3827_ = v___y_3875_;
v___y_3828_ = v___y_3876_;
v___y_3829_ = v___y_3877_;
v___y_3830_ = v___y_3879_;
v___y_3831_ = v___y_3880_;
v___y_3832_ = v___y_3881_;
v___y_3833_ = v___y_3882_;
v___y_3834_ = v___y_3885_;
v___y_3835_ = v___y_3883_;
v___y_3836_ = v___y_3884_;
v___y_3837_ = v___x_3894_;
goto v___jp_3822_;
}
v___jp_3895_:
{
lean_object* v___x_3915_; double v___x_3916_; double v___x_3917_; double v___x_3918_; double v___x_3919_; double v___x_3920_; lean_object* v___x_3921_; lean_object* v___x_3922_; lean_object* v___x_3923_; lean_object* v___x_3924_; lean_object* v___x_3925_; 
v___x_3915_ = lean_io_mono_nanos_now();
v___x_3916_ = lean_float_of_nat(v___y_3900_);
lean_dec(v___y_3900_);
v___x_3917_ = lean_float_of_bits(4741671816366391296ULL);
v___x_3918_ = lean_float_div(v___x_3916_, v___x_3917_);
v___x_3919_ = lean_float_of_nat(v___x_3915_);
lean_dec(v___x_3915_);
v___x_3920_ = lean_float_div(v___x_3919_, v___x_3917_);
v___x_3921_ = lean_box_float(v___x_3918_);
v___x_3922_ = lean_box_float(v___x_3920_);
v___x_3923_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3923_, 0, v___x_3921_);
lean_ctor_set(v___x_3923_, 1, v___x_3922_);
v___x_3924_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3924_, 0, v_a_3914_);
lean_ctor_set(v___x_3924_, 1, v___x_3923_);
lean_inc(v___y_3899_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__6(v___y_3899_, v___x_3723_, v___x_3724_, v___y_3897_, v___y_3901_, v___y_3906_, v___f_3715_, v___x_3924_, v___y_3902_, v___y_3912_, v___y_3909_, v___y_3898_, v___y_3908_, v___y_3913_, v___y_3907_, v___y_3910_, v___y_3896_, v___y_3905_, v___y_3903_, v___y_3911_);
v___x_3925_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3925_, 0, _res.v0);
}
v___y_3823_ = v___y_3896_;
v___y_3824_ = v___y_3898_;
v___y_3825_ = v___y_3899_;
v___y_3826_ = v___y_3902_;
v___y_3827_ = v___y_3903_;
v___y_3828_ = v___y_3904_;
v___y_3829_ = v___y_3905_;
v___y_3830_ = v___y_3907_;
v___y_3831_ = v___y_3908_;
v___y_3832_ = v___y_3909_;
v___y_3833_ = v___y_3910_;
v___y_3834_ = v___y_3913_;
v___y_3835_ = v___y_3911_;
v___y_3836_ = v___y_3912_;
v___y_3837_ = v___x_3925_;
goto v___jp_3822_;
}
v___jp_3926_:
{
lean_object* v___y_3945_; uint8_t v___y_3946_; lean_object* v___x_3947_; uint8_t v___x_3948_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__4___redArg(v___y_3944_);
v___y_3945_ = _res.v0;
v___y_3946_ = _res.v1;
}
v___x_3947_ = l_Lean_trace_profiler_useHeartbeats;
v___x_3948_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__1(v___y_3928_, v___x_3947_);
if (v___x_3948_ == 0)
{
lean_object* v___x_3949_; lean_object* v___y_3950_; uint8_t v___y_3951_; 
v___x_3949_ = lean_io_mono_nanos_now();
{
struct lean_results_1 _res = l_IO_lazyPure___redArg(v___y_3929_);
v___y_3950_ = _res.v0;
v___y_3951_ = _res.v1;
}
if (v___y_3951_ == 0)
{
lean_object* v___x_3952_; 
v___x_3952_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3952_, 0, v___y_3950_);
v___y_3896_ = v___y_3927_;
v___y_3897_ = v___y_3928_;
v___y_3898_ = v___y_3930_;
v___y_3899_ = v___y_3931_;
v___y_3900_ = v___x_3949_;
v___y_3901_ = v___y_3933_;
v___y_3902_ = v___y_3934_;
v___y_3903_ = v___y_3935_;
v___y_3904_ = v___y_3936_;
v___y_3905_ = v___y_3937_;
v___y_3906_ = v___y_3945_;
v___y_3907_ = v___y_3938_;
v___y_3908_ = v___y_3939_;
v___y_3909_ = v___y_3940_;
v___y_3910_ = v___y_3941_;
v___y_3911_ = v___y_3944_;
v___y_3912_ = v___y_3942_;
v___y_3913_ = v___y_3943_;
v_a_3914_ = v___x_3952_;
goto v___jp_3895_;
}
else
{
lean_object* v___x_3953_; lean_object* v___x_3954_; lean_object* v___x_3955_; lean_object* v___x_3956_; lean_object* v___x_3957_; 
v___x_3953_ = lean_io_error_to_string(v___y_3950_);
v___x_3954_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3954_, 0, v___x_3953_);
v___x_3955_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3955_, 0, v___x_3954_);
lean_inc(v___y_3932_);
v___x_3956_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3956_, 0, v___y_3932_);
lean_ctor_set(v___x_3956_, 1, v___x_3955_);
v___x_3957_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3957_, 0, v___x_3956_);
v___y_3896_ = v___y_3927_;
v___y_3897_ = v___y_3928_;
v___y_3898_ = v___y_3930_;
v___y_3899_ = v___y_3931_;
v___y_3900_ = v___x_3949_;
v___y_3901_ = v___y_3933_;
v___y_3902_ = v___y_3934_;
v___y_3903_ = v___y_3935_;
v___y_3904_ = v___y_3936_;
v___y_3905_ = v___y_3937_;
v___y_3906_ = v___y_3945_;
v___y_3907_ = v___y_3938_;
v___y_3908_ = v___y_3939_;
v___y_3909_ = v___y_3940_;
v___y_3910_ = v___y_3941_;
v___y_3911_ = v___y_3944_;
v___y_3912_ = v___y_3942_;
v___y_3913_ = v___y_3943_;
v_a_3914_ = v___x_3957_;
goto v___jp_3895_;
}
}
else
{
lean_object* v___x_3958_; lean_object* v___y_3959_; uint8_t v___y_3960_; 
v___x_3958_ = lean_io_get_num_heartbeats();
{
struct lean_results_1 _res = l_IO_lazyPure___redArg(v___y_3929_);
v___y_3959_ = _res.v0;
v___y_3960_ = _res.v1;
}
if (v___y_3960_ == 0)
{
lean_object* v___x_3961_; 
v___x_3961_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3961_, 0, v___y_3959_);
v___y_3868_ = v___y_3927_;
v___y_3869_ = v___y_3928_;
v___y_3870_ = v___y_3930_;
v___y_3871_ = v___y_3931_;
v___y_3872_ = v___x_3958_;
v___y_3873_ = v___y_3933_;
v___y_3874_ = v___y_3934_;
v___y_3875_ = v___y_3935_;
v___y_3876_ = v___y_3936_;
v___y_3877_ = v___y_3937_;
v___y_3878_ = v___y_3945_;
v___y_3879_ = v___y_3938_;
v___y_3880_ = v___y_3939_;
v___y_3881_ = v___y_3940_;
v___y_3882_ = v___y_3941_;
v___y_3883_ = v___y_3944_;
v___y_3884_ = v___y_3942_;
v___y_3885_ = v___y_3943_;
v_a_3886_ = v___x_3961_;
goto v___jp_3867_;
}
else
{
lean_object* v___x_3962_; lean_object* v___x_3963_; lean_object* v___x_3964_; lean_object* v___x_3965_; lean_object* v___x_3966_; 
v___x_3962_ = lean_io_error_to_string(v___y_3959_);
v___x_3963_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3963_, 0, v___x_3962_);
v___x_3964_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3964_, 0, v___x_3963_);
lean_inc(v___y_3932_);
v___x_3965_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3965_, 0, v___y_3932_);
lean_ctor_set(v___x_3965_, 1, v___x_3964_);
v___x_3966_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3966_, 0, v___x_3965_);
v___y_3868_ = v___y_3927_;
v___y_3869_ = v___y_3928_;
v___y_3870_ = v___y_3930_;
v___y_3871_ = v___y_3931_;
v___y_3872_ = v___x_3958_;
v___y_3873_ = v___y_3933_;
v___y_3874_ = v___y_3934_;
v___y_3875_ = v___y_3935_;
v___y_3876_ = v___y_3936_;
v___y_3877_ = v___y_3937_;
v___y_3878_ = v___y_3945_;
v___y_3879_ = v___y_3938_;
v___y_3880_ = v___y_3939_;
v___y_3881_ = v___y_3940_;
v___y_3882_ = v___y_3941_;
v___y_3883_ = v___y_3944_;
v___y_3884_ = v___y_3942_;
v___y_3885_ = v___y_3943_;
v_a_3886_ = v___x_3966_;
goto v___jp_3867_;
}
}
}
v___jp_3967_:
{
lean_object* v_options_3985_; lean_object* v_inheritedTraceOptions_3986_; uint8_t v_hasTrace_3987_; lean_object* v___x_3988_; 
v_options_3985_ = lean_ctor_get(v_toCold_3982_, 2);
v_inheritedTraceOptions_3986_ = lean_ctor_get(v_toCold_3982_, 11);
v_hasTrace_3987_ = lean_ctor_get_uint8(v_options_3985_, sizeof(void*)*1);
v___x_3988_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__3));
if (v_hasTrace_3987_ == 0)
{
lean_object* v___x_3989_; 
lean_dec_ref(v___y_3968_);
lean_inc(v___y_3984_);
lean_inc_ref(v___y_3981_);
lean_inc(v___y_3980_);
lean_inc_ref(v___y_3979_);
lean_inc(v___y_3978_);
lean_inc_ref(v___y_3977_);
lean_inc(v___y_3976_);
lean_inc_ref(v___y_3975_);
lean_inc(v___y_3974_);
lean_inc(v___y_3973_);
lean_inc_ref(v___y_3972_);
v___x_3989_ = lean_apply_12(v___y_3969_, v___y_3972_, v___y_3973_, v___y_3974_, v___y_3975_, v___y_3976_, v___y_3977_, v___y_3978_, v___y_3979_, v___y_3980_, v___y_3981_, v___y_3984_, lean_box(0));
v___y_3823_ = v___y_3979_;
v___y_3824_ = v___y_3974_;
v___y_3825_ = v___x_3988_;
v___y_3826_ = v___y_3971_;
v___y_3827_ = v___y_3981_;
v___y_3828_ = v___y_3970_;
v___y_3829_ = v___y_3980_;
v___y_3830_ = v___y_3977_;
v___y_3831_ = v___y_3975_;
v___y_3832_ = v___y_3973_;
v___y_3833_ = v___y_3978_;
v___y_3834_ = v___y_3976_;
v___y_3835_ = v___y_3984_;
v___y_3836_ = v___y_3972_;
v___y_3837_ = v___x_3989_;
goto v___jp_3822_;
}
else
{
lean_object* v___x_3990_; uint8_t v___x_3991_; 
v___x_3990_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__23, &l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__23_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__23);
v___x_3991_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3986_, v_options_3985_, v___x_3990_);
if (v___x_3991_ == 0)
{
lean_object* v___x_3992_; uint8_t v___x_3993_; 
v___x_3992_ = l_Lean_trace_profiler;
v___x_3993_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__1(v_options_3985_, v___x_3992_);
if (v___x_3993_ == 0)
{
lean_object* v___x_3994_; 
lean_dec_ref(v___y_3968_);
lean_inc(v___y_3984_);
lean_inc_ref(v___y_3981_);
lean_inc(v___y_3980_);
lean_inc_ref(v___y_3979_);
lean_inc(v___y_3978_);
lean_inc_ref(v___y_3977_);
lean_inc(v___y_3976_);
lean_inc_ref(v___y_3975_);
lean_inc(v___y_3974_);
lean_inc(v___y_3973_);
lean_inc_ref(v___y_3972_);
v___x_3994_ = lean_apply_12(v___y_3969_, v___y_3972_, v___y_3973_, v___y_3974_, v___y_3975_, v___y_3976_, v___y_3977_, v___y_3978_, v___y_3979_, v___y_3980_, v___y_3981_, v___y_3984_, lean_box(0));
v___y_3823_ = v___y_3979_;
v___y_3824_ = v___y_3974_;
v___y_3825_ = v___x_3988_;
v___y_3826_ = v___y_3971_;
v___y_3827_ = v___y_3981_;
v___y_3828_ = v___y_3970_;
v___y_3829_ = v___y_3980_;
v___y_3830_ = v___y_3977_;
v___y_3831_ = v___y_3975_;
v___y_3832_ = v___y_3973_;
v___y_3833_ = v___y_3978_;
v___y_3834_ = v___y_3976_;
v___y_3835_ = v___y_3984_;
v___y_3836_ = v___y_3972_;
v___y_3837_ = v___x_3994_;
goto v___jp_3822_;
}
else
{
lean_dec_ref(v___y_3969_);
v___y_3927_ = v___y_3979_;
v___y_3928_ = v_options_3985_;
v___y_3929_ = v___y_3968_;
v___y_3930_ = v___y_3974_;
v___y_3931_ = v___x_3988_;
v___y_3932_ = v_ref_3983_;
v___y_3933_ = v___x_3991_;
v___y_3934_ = v___y_3971_;
v___y_3935_ = v___y_3981_;
v___y_3936_ = v___y_3970_;
v___y_3937_ = v___y_3980_;
v___y_3938_ = v___y_3977_;
v___y_3939_ = v___y_3975_;
v___y_3940_ = v___y_3973_;
v___y_3941_ = v___y_3978_;
v___y_3942_ = v___y_3972_;
v___y_3943_ = v___y_3976_;
v___y_3944_ = v___y_3984_;
goto v___jp_3926_;
}
}
else
{
lean_dec_ref(v___y_3969_);
v___y_3927_ = v___y_3979_;
v___y_3928_ = v_options_3985_;
v___y_3929_ = v___y_3968_;
v___y_3930_ = v___y_3974_;
v___y_3931_ = v___x_3988_;
v___y_3932_ = v_ref_3983_;
v___y_3933_ = v___x_3991_;
v___y_3934_ = v___y_3971_;
v___y_3935_ = v___y_3981_;
v___y_3936_ = v___y_3970_;
v___y_3937_ = v___y_3980_;
v___y_3938_ = v___y_3977_;
v___y_3939_ = v___y_3975_;
v___y_3940_ = v___y_3973_;
v___y_3941_ = v___y_3978_;
v___y_3942_ = v___y_3972_;
v___y_3943_ = v___y_3976_;
v___y_3944_ = v___y_3984_;
goto v___jp_3926_;
}
}
}
v___jp_3995_:
{
lean_object* v_config_4012_; uint8_t v_graphviz_4013_; 
v_config_4012_ = lean_ctor_get(v_ctx_3608_, 5);
v_graphviz_4013_ = lean_ctor_get_uint8(v_config_4012_, sizeof(void*)*3 + 8);
if (v_graphviz_4013_ == 0)
{
lean_object* v_toCold_4014_; lean_object* v_ref_4015_; 
lean_inc_ref(v_satExpr_3624_);
lean_dec_ref(v___y_3997_);
v_toCold_4014_ = lean_ctor_get(v___y_4010_, 0);
v_ref_4015_ = lean_ctor_get(v___y_4010_, 2);
v___y_3968_ = v___y_3996_;
v___y_3969_ = v___y_3998_;
v___y_3970_ = v___y_3999_;
v___y_3971_ = v___y_4000_;
v___y_3972_ = v___y_4001_;
v___y_3973_ = v___y_4002_;
v___y_3974_ = v___y_4003_;
v___y_3975_ = v___y_4004_;
v___y_3976_ = v___y_4005_;
v___y_3977_ = v___y_4006_;
v___y_3978_ = v___y_4007_;
v___y_3979_ = v___y_4008_;
v___y_3980_ = v___y_4009_;
v___y_3981_ = v___y_4010_;
v_toCold_3982_ = v_toCold_4014_;
v_ref_3983_ = v_ref_4015_;
v___y_3984_ = v___y_4011_;
goto v___jp_3967_;
}
else
{
lean_object* v_toCold_4016_; lean_object* v_ref_4017_; lean_object* v___x_4018_; lean_object* v___x_4019_; lean_object* v___y_4020_; uint8_t v___y_4021_; 
v_toCold_4016_ = lean_ctor_get(v___y_4010_, 0);
v_ref_4017_ = lean_ctor_get(v___y_4010_, 2);
v___x_4018_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10___closed__7, &l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10___closed__7_once, _init_l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__10___closed__7);
v___x_4019_ = l_Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7(v___y_3997_);
{
struct lean_results_1 _res = l_IO_FS_writeFile(v___x_4018_, v___x_4019_);
v___y_4020_ = _res.v0;
v___y_4021_ = _res.v1;
}
lean_dec_ref(v___x_4019_);
if (v___y_4021_ == 0)
{
lean_inc_ref(v_satExpr_3624_);
lean_dec(v___y_4020_);
v___y_3968_ = v___y_3996_;
v___y_3969_ = v___y_3998_;
v___y_3970_ = v___y_3999_;
v___y_3971_ = v___y_4000_;
v___y_3972_ = v___y_4001_;
v___y_3973_ = v___y_4002_;
v___y_3974_ = v___y_4003_;
v___y_3975_ = v___y_4004_;
v___y_3976_ = v___y_4005_;
v___y_3977_ = v___y_4006_;
v___y_3978_ = v___y_4007_;
v___y_3979_ = v___y_4008_;
v___y_3980_ = v___y_4009_;
v___y_3981_ = v___y_4010_;
v_toCold_3982_ = v_toCold_4016_;
v_ref_3983_ = v_ref_4017_;
v___y_3984_ = v___y_4011_;
goto v___jp_3967_;
}
else
{
lean_object* v___x_4023_; uint8_t v_isShared_4024_; uint8_t v_isSharedCheck_4032_; 
lean_dec_ref(v___y_3999_);
lean_dec_ref(v___y_3998_);
lean_dec_ref(v___y_3996_);
lean_dec(v_goal_3609_);
lean_dec_ref(v_ctx_3608_);
v_isSharedCheck_4032_ = !lean_is_exclusive(v_reflectionResult_3610_);
if (v_isSharedCheck_4032_ == 0)
{
lean_object* v_unused_4033_; lean_object* v_unused_4034_; 
v_unused_4033_ = lean_ctor_get(v_reflectionResult_3610_, 1);
lean_dec(v_unused_4033_);
v_unused_4034_ = lean_ctor_get(v_reflectionResult_3610_, 0);
lean_dec(v_unused_4034_);
v___x_4023_ = v_reflectionResult_3610_;
v_isShared_4024_ = v_isSharedCheck_4032_;
goto v_resetjp_4022_;
}
else
{
lean_dec(v_reflectionResult_3610_);
v___x_4023_ = lean_box(0);
v_isShared_4024_ = v_isSharedCheck_4032_;
goto v_resetjp_4022_;
}
v_resetjp_4022_:
{
lean_object* v___x_4025_; lean_object* v___x_4026_; lean_object* v___x_4027_; lean_object* v___x_4029_; 
v___x_4025_ = lean_io_error_to_string(v___y_4020_);
v___x_4026_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4026_, 0, v___x_4025_);
v___x_4027_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4027_, 0, v___x_4026_);
lean_inc(v_ref_4017_);
if (v_isShared_4024_ == 0)
{
lean_ctor_set(v___x_4023_, 1, v___x_4027_);
lean_ctor_set(v___x_4023_, 0, v_ref_4017_);
v___x_4029_ = v___x_4023_;
goto v_reusejp_4028_;
}
else
{
lean_object* v_reuseFailAlloc_4031_; 
v_reuseFailAlloc_4031_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4031_, 0, v_ref_4017_);
lean_ctor_set(v_reuseFailAlloc_4031_, 1, v___x_4027_);
v___x_4029_ = v_reuseFailAlloc_4031_;
goto v_reusejp_4028_;
}
v_reusejp_4028_:
{
uint8_t v_tag_4030_; 
v_tag_4030_ = 1;
struct lean_results_1 _res = {v___x_4029_, v_tag_4030_};
return _res;
}
}
}
}
}
v___jp_4035_:
{
lean_object* v_aig_4049_; lean_object* v_toCold_4050_; lean_object* v_options_4051_; lean_object* v_ref_4052_; lean_object* v_decls_4053_; lean_object* v_inheritedTraceOptions_4054_; uint8_t v_hasTrace_4055_; lean_object* v___f_4056_; lean_object* v___f_4057_; 
v_aig_4049_ = lean_ctor_get(v_entry_4036_, 0);
lean_inc_ref_n(v_aig_4049_, 2);
v_toCold_4050_ = lean_ctor_get(v___y_4047_, 0);
v_options_4051_ = lean_ctor_get(v_toCold_4050_, 2);
v_ref_4052_ = lean_ctor_get(v_entry_4036_, 1);
v_decls_4053_ = lean_ctor_get(v_aig_4049_, 0);
v_inheritedTraceOptions_4054_ = lean_ctor_get(v_toCold_4050_, 11);
v_hasTrace_4055_ = lean_ctor_get_uint8(v_options_4051_, sizeof(void*)*1);
lean_inc_ref(v_ref_4052_);
lean_inc_ref(v_entry_4036_);
v___f_4056_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__6___boxed), 5, 4);
lean_closure_set(v___f_4056_, 0, v_aig_4049_);
lean_closure_set(v___f_4056_, 1, v___x_3717_);
lean_closure_set(v___f_4056_, 2, v_entry_4036_);
lean_closure_set(v___f_4056_, 3, v_ref_4052_);
lean_inc_ref(v___f_4056_);
v___f_4057_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__7___boxed), 13, 1);
lean_closure_set(v___f_4057_, 0, v___f_4056_);
if (v_hasTrace_4055_ == 0)
{
v___y_3996_ = v___f_4056_;
v___y_3997_ = v_entry_4036_;
v___y_3998_ = v___f_4057_;
v___y_3999_ = v_aig_4049_;
v___y_4000_ = v___y_4037_;
v___y_4001_ = v___y_4038_;
v___y_4002_ = v___y_4039_;
v___y_4003_ = v___y_4040_;
v___y_4004_ = v___y_4041_;
v___y_4005_ = v___y_4042_;
v___y_4006_ = v___y_4043_;
v___y_4007_ = v___y_4044_;
v___y_4008_ = v___y_4045_;
v___y_4009_ = v___y_4046_;
v___y_4010_ = v___y_4047_;
v___y_4011_ = v___y_4048_;
goto v___jp_3995_;
}
else
{
lean_object* v___x_4058_; uint8_t v___x_4059_; 
v___x_4058_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_lratBitblaster___closed__6, &l_Lean_Meta_Tactic_BVDecide_lratBitblaster___closed__6_once, _init_l_Lean_Meta_Tactic_BVDecide_lratBitblaster___closed__6);
v___x_4059_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4054_, v_options_4051_, v___x_4058_);
if (v___x_4059_ == 0)
{
v___y_3996_ = v___f_4056_;
v___y_3997_ = v_entry_4036_;
v___y_3998_ = v___f_4057_;
v___y_3999_ = v_aig_4049_;
v___y_4000_ = v___y_4037_;
v___y_4001_ = v___y_4038_;
v___y_4002_ = v___y_4039_;
v___y_4003_ = v___y_4040_;
v___y_4004_ = v___y_4041_;
v___y_4005_ = v___y_4042_;
v___y_4006_ = v___y_4043_;
v___y_4007_ = v___y_4044_;
v___y_4008_ = v___y_4045_;
v___y_4009_ = v___y_4046_;
v___y_4010_ = v___y_4047_;
v___y_4011_ = v___y_4048_;
goto v___jp_3995_;
}
else
{
lean_object* v_aigSize_4060_; lean_object* v___x_4061_; lean_object* v___x_4062_; lean_object* v___x_4063_; lean_object* v___x_4064_; lean_object* v___x_4065_; lean_object* v___x_4066_; lean_object* v___x_4067_; lean_object* v___y_4068_; uint8_t v___y_4069_; 
v_aigSize_4060_ = lean_array_get_size(v_decls_4053_);
v___x_4061_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_lratBitblaster___closed__7));
v___x_4062_ = l_Nat_reprFast(v_aigSize_4060_);
v___x_4063_ = lean_string_append(v___x_4061_, v___x_4062_);
lean_dec_ref(v___x_4062_);
v___x_4064_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_lratBitblaster___closed__8));
v___x_4065_ = lean_string_append(v___x_4063_, v___x_4064_);
v___x_4066_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4066_, 0, v___x_4065_);
v___x_4067_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4067_, 0, v___x_4066_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__2___redArg(v_cls_3720_, v___x_4067_, v___y_4045_, v___y_4046_, v___y_4047_, v___y_4048_);
v___y_4068_ = _res.v0;
v___y_4069_ = _res.v1;
}
if (v___y_4069_ == 0)
{
lean_dec(v___y_4068_);
v___y_3996_ = v___f_4056_;
v___y_3997_ = v_entry_4036_;
v___y_3998_ = v___f_4057_;
v___y_3999_ = v_aig_4049_;
v___y_4000_ = v___y_4037_;
v___y_4001_ = v___y_4038_;
v___y_4002_ = v___y_4039_;
v___y_4003_ = v___y_4040_;
v___y_4004_ = v___y_4041_;
v___y_4005_ = v___y_4042_;
v___y_4006_ = v___y_4043_;
v___y_4007_ = v___y_4044_;
v___y_4008_ = v___y_4045_;
v___y_4009_ = v___y_4046_;
v___y_4010_ = v___y_4047_;
v___y_4011_ = v___y_4048_;
goto v___jp_3995_;
}
else
{
uint8_t v_tag_4070_; 
lean_dec_ref(v___f_4057_);
lean_dec_ref(v___f_4056_);
lean_dec_ref(v_aig_4049_);
lean_dec_ref(v_entry_4036_);
lean_dec_ref(v_reflectionResult_3610_);
lean_dec(v_goal_3609_);
lean_dec_ref(v_ctx_3608_);
v_tag_4070_ = 1;
struct lean_results_1 _res = {v___y_4068_, v_tag_4070_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___boxed(lean_object* v_ctx_4289_, lean_object* v_goal_4290_, lean_object* v_reflectionResult_4291_, lean_object* v_a_4292_, lean_object* v_a_4293_, lean_object* v_a_4294_, lean_object* v_a_4295_, lean_object* v_a_4296_, lean_object* v_a_4297_, lean_object* v_a_4298_, lean_object* v_a_4299_, lean_object* v_a_4300_, lean_object* v_a_4301_, lean_object* v_a_4302_, lean_object* v_a_4303_, lean_object* v_a_4304_){
_start:
{
lean_object* v_res_4305_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_lratBitblaster(v_ctx_4289_, v_goal_4290_, v_reflectionResult_4291_, v_a_4292_, v_a_4293_, v_a_4294_, v_a_4295_, v_a_4296_, v_a_4297_, v_a_4298_, v_a_4299_, v_a_4300_, v_a_4301_, v_a_4302_, v_a_4303_);
v_res_4305_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4305_, 0, _res.v0);
}
lean_dec(v_a_4303_);
lean_dec_ref(v_a_4302_);
lean_dec(v_a_4301_);
lean_dec_ref(v_a_4300_);
lean_dec(v_a_4299_);
lean_dec_ref(v_a_4298_);
lean_dec(v_a_4297_);
lean_dec_ref(v_a_4296_);
lean_dec(v_a_4295_);
lean_dec(v_a_4294_);
lean_dec_ref(v_a_4293_);
lean_dec(v_a_4292_);
return v_res_4305_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__2(lean_object* v_cls_4306_, lean_object* v_msg_4307_, lean_object* v___y_4308_, lean_object* v___y_4309_, lean_object* v___y_4310_, lean_object* v___y_4311_, lean_object* v___y_4312_, lean_object* v___y_4313_, lean_object* v___y_4314_, lean_object* v___y_4315_, lean_object* v___y_4316_, lean_object* v___y_4317_, lean_object* v___y_4318_, lean_object* v___y_4319_){
_start:
{
return l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__2___redArg(v_cls_4306_, v_msg_4307_, v___y_4316_, v___y_4317_, v___y_4318_, v___y_4319_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__2___boxed(lean_object* v_cls_4323_, lean_object* v_msg_4324_, lean_object* v___y_4325_, lean_object* v___y_4326_, lean_object* v___y_4327_, lean_object* v___y_4328_, lean_object* v___y_4329_, lean_object* v___y_4330_, lean_object* v___y_4331_, lean_object* v___y_4332_, lean_object* v___y_4333_, lean_object* v___y_4334_, lean_object* v___y_4335_, lean_object* v___y_4336_, lean_object* v___y_4337_){
_start:
{
lean_object* v_res_4338_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__2(v_cls_4323_, v_msg_4324_, v___y_4325_, v___y_4326_, v___y_4327_, v___y_4328_, v___y_4329_, v___y_4330_, v___y_4331_, v___y_4332_, v___y_4333_, v___y_4334_, v___y_4335_, v___y_4336_);
v_res_4338_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4338_, 0, _res.v0);
}
lean_dec(v___y_4336_);
lean_dec_ref(v___y_4335_);
lean_dec(v___y_4334_);
lean_dec_ref(v___y_4333_);
lean_dec(v___y_4332_);
lean_dec_ref(v___y_4331_);
lean_dec(v___y_4330_);
lean_dec_ref(v___y_4329_);
lean_dec(v___y_4328_);
lean_dec(v___y_4327_);
lean_dec_ref(v___y_4326_);
lean_dec(v___y_4325_);
return v_res_4338_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3(lean_object* v_mvarId_4339_, lean_object* v_val_4340_, lean_object* v___y_4341_, lean_object* v___y_4342_, lean_object* v___y_4343_, lean_object* v___y_4344_, lean_object* v___y_4345_, lean_object* v___y_4346_, lean_object* v___y_4347_, lean_object* v___y_4348_, lean_object* v___y_4349_, lean_object* v___y_4350_, lean_object* v___y_4351_, lean_object* v___y_4352_){
_start:
{
return l_Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3___redArg(v_mvarId_4339_, v_val_4340_, v___y_4350_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3___boxed(lean_object* v_mvarId_4356_, lean_object* v_val_4357_, lean_object* v___y_4358_, lean_object* v___y_4359_, lean_object* v___y_4360_, lean_object* v___y_4361_, lean_object* v___y_4362_, lean_object* v___y_4363_, lean_object* v___y_4364_, lean_object* v___y_4365_, lean_object* v___y_4366_, lean_object* v___y_4367_, lean_object* v___y_4368_, lean_object* v___y_4369_, lean_object* v___y_4370_){
_start:
{
lean_object* v_res_4371_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3(v_mvarId_4356_, v_val_4357_, v___y_4358_, v___y_4359_, v___y_4360_, v___y_4361_, v___y_4362_, v___y_4363_, v___y_4364_, v___y_4365_, v___y_4366_, v___y_4367_, v___y_4368_, v___y_4369_);
v_res_4371_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4371_, 0, _res.v0);
}
lean_dec(v___y_4369_);
lean_dec_ref(v___y_4368_);
lean_dec(v___y_4367_);
lean_dec_ref(v___y_4366_);
lean_dec(v___y_4365_);
lean_dec_ref(v___y_4364_);
lean_dec(v___y_4363_);
lean_dec_ref(v___y_4362_);
lean_dec(v___y_4361_);
lean_dec(v___y_4360_);
lean_dec_ref(v___y_4359_);
lean_dec(v___y_4358_);
return v_res_4371_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__5_spec__9(lean_object* v_00_u03b1_4372_, lean_object* v_x_4373_, lean_object* v___y_4374_, lean_object* v___y_4375_, lean_object* v___y_4376_, lean_object* v___y_4377_, lean_object* v___y_4378_, lean_object* v___y_4379_, lean_object* v___y_4380_, lean_object* v___y_4381_, lean_object* v___y_4382_, lean_object* v___y_4383_, lean_object* v___y_4384_, lean_object* v___y_4385_){
_start:
{
return l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__5_spec__9___redArg(v_x_4373_);
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__5_spec__9___boxed(lean_object* v_00_u03b1_4389_, lean_object* v_x_4390_, lean_object* v___y_4391_, lean_object* v___y_4392_, lean_object* v___y_4393_, lean_object* v___y_4394_, lean_object* v___y_4395_, lean_object* v___y_4396_, lean_object* v___y_4397_, lean_object* v___y_4398_, lean_object* v___y_4399_, lean_object* v___y_4400_, lean_object* v___y_4401_, lean_object* v___y_4402_, lean_object* v___y_4403_){
_start:
{
lean_object* v_res_4404_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__5_spec__9(v_00_u03b1_4389_, v_x_4390_, v___y_4391_, v___y_4392_, v___y_4393_, v___y_4394_, v___y_4395_, v___y_4396_, v___y_4397_, v___y_4398_, v___y_4399_, v___y_4400_, v___y_4401_, v___y_4402_);
v_res_4404_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4404_, 0, _res.v0);
}
lean_dec(v___y_4402_);
lean_dec_ref(v___y_4401_);
lean_dec(v___y_4400_);
lean_dec_ref(v___y_4399_);
lean_dec(v___y_4398_);
lean_dec_ref(v___y_4397_);
lean_dec(v___y_4396_);
lean_dec_ref(v___y_4395_);
lean_dec(v___y_4394_);
lean_dec(v___y_4393_);
lean_dec_ref(v___y_4392_);
lean_dec(v___y_4391_);
lean_dec_ref(v_x_4390_);
return v_res_4404_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3_spec__5(lean_object* v_00_u03b2_4405_, lean_object* v_x_4406_, lean_object* v_x_4407_, lean_object* v_x_4408_){
_start:
{
lean_object* v___x_4409_; 
v___x_4409_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3_spec__5___redArg(v_x_4406_, v_x_4407_, v_x_4408_);
return v___x_4409_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__5_spec__8(lean_object* v_oldTraces_4410_, lean_object* v_data_4411_, lean_object* v_ref_4412_, lean_object* v_msg_4413_, lean_object* v___y_4414_, lean_object* v___y_4415_, lean_object* v___y_4416_, lean_object* v___y_4417_, lean_object* v___y_4418_, lean_object* v___y_4419_, lean_object* v___y_4420_, lean_object* v___y_4421_, lean_object* v___y_4422_, lean_object* v___y_4423_, lean_object* v___y_4424_, lean_object* v___y_4425_){
_start:
{
return l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__5_spec__8___redArg(v_oldTraces_4410_, v_data_4411_, v_ref_4412_, v_msg_4413_, v___y_4422_, v___y_4423_, v___y_4424_, v___y_4425_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__5_spec__8___boxed(lean_object** _args){
lean_object* v_oldTraces_4429_ = _args[0];
lean_object* v_data_4430_ = _args[1];
lean_object* v_ref_4431_ = _args[2];
lean_object* v_msg_4432_ = _args[3];
lean_object* v___y_4433_ = _args[4];
lean_object* v___y_4434_ = _args[5];
lean_object* v___y_4435_ = _args[6];
lean_object* v___y_4436_ = _args[7];
lean_object* v___y_4437_ = _args[8];
lean_object* v___y_4438_ = _args[9];
lean_object* v___y_4439_ = _args[10];
lean_object* v___y_4440_ = _args[11];
lean_object* v___y_4441_ = _args[12];
lean_object* v___y_4442_ = _args[13];
lean_object* v___y_4443_ = _args[14];
lean_object* v___y_4444_ = _args[15];
lean_object* v___y_4445_ = _args[16];
_start:
{
lean_object* v_res_4446_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__5_spec__8(v_oldTraces_4429_, v_data_4430_, v_ref_4431_, v_msg_4432_, v___y_4433_, v___y_4434_, v___y_4435_, v___y_4436_, v___y_4437_, v___y_4438_, v___y_4439_, v___y_4440_, v___y_4441_, v___y_4442_, v___y_4443_, v___y_4444_);
v_res_4446_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4446_, 0, _res.v0);
}
lean_dec(v___y_4444_);
lean_dec_ref(v___y_4443_);
lean_dec(v___y_4442_);
lean_dec_ref(v___y_4441_);
lean_dec(v___y_4440_);
lean_dec_ref(v___y_4439_);
lean_dec(v___y_4438_);
lean_dec_ref(v___y_4437_);
lean_dec(v___y_4436_);
lean_dec(v___y_4435_);
lean_dec_ref(v___y_4434_);
lean_dec(v___y_4433_);
return v_res_4446_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15(lean_object* v_acc_4447_, lean_object* v_decls_4448_, lean_object* v_hinv_4449_, lean_object* v_idx_4450_, lean_object* v_hidx_4451_, lean_object* v_a_4452_){
_start:
{
lean_object* v___x_4453_; 
v___x_4453_ = l_Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15___redArg(v_acc_4447_, v_decls_4448_, v_idx_4450_, v_a_4452_);
return v___x_4453_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15___boxed(lean_object* v_acc_4454_, lean_object* v_decls_4455_, lean_object* v_hinv_4456_, lean_object* v_idx_4457_, lean_object* v_hidx_4458_, lean_object* v_a_4459_){
_start:
{
lean_object* v_res_4460_; 
v_res_4460_ = l_Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15(v_acc_4454_, v_decls_4455_, v_hinv_4456_, v_idx_4457_, v_hidx_4458_, v_a_4459_);
lean_dec_ref(v_decls_4455_);
return v_res_4460_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3_spec__5_spec__7(lean_object* v_00_u03b2_4461_, lean_object* v_x_4462_, size_t v_x_4463_, size_t v_x_4464_, lean_object* v_x_4465_, lean_object* v_x_4466_){
_start:
{
lean_object* v___x_4467_; 
v___x_4467_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3_spec__5_spec__7___redArg(v_x_4462_, v_x_4463_, v_x_4464_, v_x_4465_, v_x_4466_);
return v___x_4467_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3_spec__5_spec__7___boxed(lean_object* v_00_u03b2_4468_, lean_object* v_x_4469_, lean_object* v_x_4470_, lean_object* v_x_4471_, lean_object* v_x_4472_, lean_object* v_x_4473_){
_start:
{
size_t v_x_633412__boxed_4474_; size_t v_x_633413__boxed_4475_; lean_object* v_res_4476_; 
v_x_633412__boxed_4474_ = lean_unbox_usize(v_x_4470_);
lean_dec(v_x_4470_);
v_x_633413__boxed_4475_ = lean_unbox_usize(v_x_4471_);
lean_dec(v_x_4471_);
v_res_4476_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3_spec__5_spec__7(v_00_u03b2_4468_, v_x_4469_, v_x_633412__boxed_4474_, v_x_633413__boxed_4475_, v_x_4472_, v_x_4473_);
return v_res_4476_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__17(lean_object* v___x_4477_, lean_object* v_00_u03b2_4478_, lean_object* v_m_4479_, lean_object* v_a_4480_){
_start:
{
uint8_t v___x_4481_; 
v___x_4481_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__17___redArg(v___x_4477_, v_m_4479_, v_a_4480_);
return v___x_4481_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__17___boxed(lean_object* v___x_4482_, lean_object* v_00_u03b2_4483_, lean_object* v_m_4484_, lean_object* v_a_4485_){
_start:
{
uint8_t v_res_4486_; lean_object* v_r_4487_; 
v_res_4486_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__17(v___x_4482_, v_00_u03b2_4483_, v_m_4484_, v_a_4485_);
lean_dec(v_a_4485_);
lean_dec_ref(v_m_4484_);
lean_dec(v___x_4482_);
v_r_4487_ = lean_box(v_res_4486_);
return v_r_4487_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__18(lean_object* v___x_4488_, lean_object* v_00_u03b2_4489_, lean_object* v_m_4490_, lean_object* v_a_4491_, lean_object* v_b_4492_){
_start:
{
lean_object* v___x_4493_; 
v___x_4493_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__18___redArg(v___x_4488_, v_m_4490_, v_a_4491_, v_b_4492_);
return v___x_4493_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__18___boxed(lean_object* v___x_4494_, lean_object* v_00_u03b2_4495_, lean_object* v_m_4496_, lean_object* v_a_4497_, lean_object* v_b_4498_){
_start:
{
lean_object* v_res_4499_; 
v_res_4499_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__18(v___x_4494_, v_00_u03b2_4495_, v_m_4496_, v_a_4497_, v_b_4498_);
lean_dec(v___x_4494_);
return v_res_4499_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3_spec__5_spec__7_spec__19(lean_object* v_00_u03b2_4500_, lean_object* v_n_4501_, lean_object* v_k_4502_, lean_object* v_v_4503_){
_start:
{
lean_object* v___x_4504_; 
v___x_4504_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3_spec__5_spec__7_spec__19___redArg(v_n_4501_, v_k_4502_, v_v_4503_);
return v___x_4504_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3_spec__5_spec__7_spec__20(lean_object* v_00_u03b2_4505_, size_t v_depth_4506_, lean_object* v_keys_4507_, lean_object* v_vals_4508_, lean_object* v_heq_4509_, lean_object* v_i_4510_, lean_object* v_entries_4511_){
_start:
{
lean_object* v___x_4512_; 
v___x_4512_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3_spec__5_spec__7_spec__20___redArg(v_depth_4506_, v_keys_4507_, v_vals_4508_, v_i_4510_, v_entries_4511_);
return v___x_4512_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3_spec__5_spec__7_spec__20___boxed(lean_object* v_00_u03b2_4513_, lean_object* v_depth_4514_, lean_object* v_keys_4515_, lean_object* v_vals_4516_, lean_object* v_heq_4517_, lean_object* v_i_4518_, lean_object* v_entries_4519_){
_start:
{
size_t v_depth_boxed_4520_; lean_object* v_res_4521_; 
v_depth_boxed_4520_ = lean_unbox_usize(v_depth_4514_);
lean_dec(v_depth_4514_);
v_res_4521_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3_spec__5_spec__7_spec__20(v_00_u03b2_4513_, v_depth_boxed_4520_, v_keys_4515_, v_vals_4516_, v_heq_4517_, v_i_4518_, v_entries_4519_);
lean_dec_ref(v_vals_4516_);
lean_dec_ref(v_keys_4515_);
return v_res_4521_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__17_spec__24(lean_object* v___x_4522_, lean_object* v_00_u03b2_4523_, lean_object* v_a_4524_, lean_object* v_x_4525_){
_start:
{
uint8_t v___x_4526_; 
v___x_4526_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__17_spec__24___redArg(v_a_4524_, v_x_4525_);
return v___x_4526_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__17_spec__24___boxed(lean_object* v___x_4527_, lean_object* v_00_u03b2_4528_, lean_object* v_a_4529_, lean_object* v_x_4530_){
_start:
{
uint8_t v_res_4531_; lean_object* v_r_4532_; 
v_res_4531_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__17_spec__24(v___x_4527_, v_00_u03b2_4528_, v_a_4529_, v_x_4530_);
lean_dec(v_x_4530_);
lean_dec(v_a_4529_);
lean_dec(v___x_4527_);
v_r_4532_ = lean_box(v_res_4531_);
return v_r_4532_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__18_spec__26(lean_object* v___x_4533_, lean_object* v_00_u03b2_4534_, lean_object* v_data_4535_){
_start:
{
lean_object* v___x_4536_; 
v___x_4536_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__18_spec__26___redArg(v___x_4533_, v_data_4535_);
return v___x_4536_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__18_spec__26___boxed(lean_object* v___x_4537_, lean_object* v_00_u03b2_4538_, lean_object* v_data_4539_){
_start:
{
lean_object* v_res_4540_; 
v_res_4540_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__18_spec__26(v___x_4537_, v_00_u03b2_4538_, v_data_4539_);
lean_dec(v___x_4537_);
return v_res_4540_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3_spec__5_spec__7_spec__19_spec__24(lean_object* v_00_u03b2_4541_, lean_object* v_x_4542_, lean_object* v_x_4543_, lean_object* v_x_4544_, lean_object* v_x_4545_){
_start:
{
lean_object* v___x_4546_; 
v___x_4546_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3_spec__5_spec__7_spec__19_spec__24___redArg(v_x_4542_, v_x_4543_, v_x_4544_, v_x_4545_);
return v___x_4546_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__18_spec__26_spec__30(lean_object* v___x_4547_, lean_object* v_00_u03b2_4548_, lean_object* v_i_4549_, lean_object* v_source_4550_, lean_object* v_target_4551_){
_start:
{
lean_object* v___x_4552_; 
v___x_4552_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__18_spec__26_spec__30___redArg(v_i_4549_, v_source_4550_, v_target_4551_);
return v___x_4552_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__18_spec__26_spec__30___boxed(lean_object* v___x_4553_, lean_object* v_00_u03b2_4554_, lean_object* v_i_4555_, lean_object* v_source_4556_, lean_object* v_target_4557_){
_start:
{
lean_object* v_res_4558_; 
v_res_4558_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__18_spec__26_spec__30(v___x_4553_, v_00_u03b2_4554_, v_i_4555_, v_source_4556_, v_target_4557_);
lean_dec(v___x_4553_);
return v_res_4558_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__18_spec__26_spec__30_spec__31(lean_object* v_00_u03b2_4559_, lean_object* v_x_4560_, lean_object* v_x_4561_){
_start:
{
lean_object* v___x_4562_; 
v___x_4562_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Internal_Sat_AIG_toGraphviz_go___at___00Std_Internal_Sat_AIG_toGraphviz___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__7_spec__15_spec__18_spec__26_spec__30_spec__31___redArg(v_x_4560_, v_x_4561_);
return v___x_4562_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__1___redArg(lean_object* v___y_4563_){
_start:
{
lean_object* v___x_4565_; lean_object* v_traceState_4566_; lean_object* v_traces_4567_; lean_object* v___x_4568_; lean_object* v_traceState_4569_; lean_object* v_env_4570_; lean_object* v_nextMacroScope_4571_; lean_object* v_ngen_4572_; lean_object* v_auxDeclNGen_4573_; lean_object* v_cache_4574_; lean_object* v_recordedDeps_4575_; lean_object* v_messages_4576_; lean_object* v_infoState_4577_; lean_object* v_snapshotTasks_4578_; lean_object* v___x_4580_; uint8_t v_isShared_4581_; uint8_t v_isSharedCheck_4599_; 
v___x_4565_ = lean_st_ref_get(v___y_4563_);
v_traceState_4566_ = lean_ctor_get(v___x_4565_, 4);
lean_inc_ref(v_traceState_4566_);
lean_dec(v___x_4565_);
v_traces_4567_ = lean_ctor_get(v_traceState_4566_, 0);
lean_inc_ref(v_traces_4567_);
lean_dec_ref(v_traceState_4566_);
v___x_4568_ = lean_st_ref_take(v___y_4563_);
v_traceState_4569_ = lean_ctor_get(v___x_4568_, 4);
v_env_4570_ = lean_ctor_get(v___x_4568_, 0);
v_nextMacroScope_4571_ = lean_ctor_get(v___x_4568_, 1);
v_ngen_4572_ = lean_ctor_get(v___x_4568_, 2);
v_auxDeclNGen_4573_ = lean_ctor_get(v___x_4568_, 3);
v_cache_4574_ = lean_ctor_get(v___x_4568_, 5);
v_recordedDeps_4575_ = lean_ctor_get(v___x_4568_, 6);
v_messages_4576_ = lean_ctor_get(v___x_4568_, 7);
v_infoState_4577_ = lean_ctor_get(v___x_4568_, 8);
v_snapshotTasks_4578_ = lean_ctor_get(v___x_4568_, 9);
v_isSharedCheck_4599_ = !lean_is_exclusive(v___x_4568_);
if (v_isSharedCheck_4599_ == 0)
{
v___x_4580_ = v___x_4568_;
v_isShared_4581_ = v_isSharedCheck_4599_;
goto v_resetjp_4579_;
}
else
{
lean_inc(v_snapshotTasks_4578_);
lean_inc(v_infoState_4577_);
lean_inc(v_messages_4576_);
lean_inc(v_recordedDeps_4575_);
lean_inc(v_cache_4574_);
lean_inc(v_traceState_4569_);
lean_inc(v_auxDeclNGen_4573_);
lean_inc(v_ngen_4572_);
lean_inc(v_nextMacroScope_4571_);
lean_inc(v_env_4570_);
lean_dec(v___x_4568_);
v___x_4580_ = lean_box(0);
v_isShared_4581_ = v_isSharedCheck_4599_;
goto v_resetjp_4579_;
}
v_resetjp_4579_:
{
uint64_t v_tid_4582_; lean_object* v___x_4584_; uint8_t v_isShared_4585_; uint8_t v_isSharedCheck_4597_; 
v_tid_4582_ = lean_ctor_get_uint64(v_traceState_4569_, sizeof(void*)*1);
v_isSharedCheck_4597_ = !lean_is_exclusive(v_traceState_4569_);
if (v_isSharedCheck_4597_ == 0)
{
lean_object* v_unused_4598_; 
v_unused_4598_ = lean_ctor_get(v_traceState_4569_, 0);
lean_dec(v_unused_4598_);
v___x_4584_ = v_traceState_4569_;
v_isShared_4585_ = v_isSharedCheck_4597_;
goto v_resetjp_4583_;
}
else
{
lean_dec(v_traceState_4569_);
v___x_4584_ = lean_box(0);
v_isShared_4585_ = v_isSharedCheck_4597_;
goto v_resetjp_4583_;
}
v_resetjp_4583_:
{
lean_object* v___x_4586_; lean_object* v___x_4587_; lean_object* v___x_4588_; lean_object* v___x_4590_; 
v___x_4586_ = lean_unsigned_to_nat(32u);
v___x_4587_ = lean_mk_empty_array_with_capacity(v___x_4586_);
lean_dec_ref(v___x_4587_);
v___x_4588_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__0___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__0___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__0___redArg___closed__1);
if (v_isShared_4585_ == 0)
{
lean_ctor_set(v___x_4584_, 0, v___x_4588_);
v___x_4590_ = v___x_4584_;
goto v_reusejp_4589_;
}
else
{
lean_object* v_reuseFailAlloc_4596_; 
v_reuseFailAlloc_4596_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_4596_, 0, v___x_4588_);
lean_ctor_set_uint64(v_reuseFailAlloc_4596_, sizeof(void*)*1, v_tid_4582_);
v___x_4590_ = v_reuseFailAlloc_4596_;
goto v_reusejp_4589_;
}
v_reusejp_4589_:
{
lean_object* v___x_4592_; 
if (v_isShared_4581_ == 0)
{
lean_ctor_set(v___x_4580_, 4, v___x_4590_);
v___x_4592_ = v___x_4580_;
goto v_reusejp_4591_;
}
else
{
lean_object* v_reuseFailAlloc_4595_; 
v_reuseFailAlloc_4595_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4595_, 0, v_env_4570_);
lean_ctor_set(v_reuseFailAlloc_4595_, 1, v_nextMacroScope_4571_);
lean_ctor_set(v_reuseFailAlloc_4595_, 2, v_ngen_4572_);
lean_ctor_set(v_reuseFailAlloc_4595_, 3, v_auxDeclNGen_4573_);
lean_ctor_set(v_reuseFailAlloc_4595_, 4, v___x_4590_);
lean_ctor_set(v_reuseFailAlloc_4595_, 5, v_cache_4574_);
lean_ctor_set(v_reuseFailAlloc_4595_, 6, v_recordedDeps_4575_);
lean_ctor_set(v_reuseFailAlloc_4595_, 7, v_messages_4576_);
lean_ctor_set(v_reuseFailAlloc_4595_, 8, v_infoState_4577_);
lean_ctor_set(v_reuseFailAlloc_4595_, 9, v_snapshotTasks_4578_);
v___x_4592_ = v_reuseFailAlloc_4595_;
goto v_reusejp_4591_;
}
v_reusejp_4591_:
{
lean_object* v___x_4593_; uint8_t v_tag_4594_; 
v___x_4593_ = lean_st_ref_put(v___y_4563_, v___x_4592_);
v_tag_4594_ = 0;
struct lean_results_1 _res = {v_traces_4567_, v_tag_4594_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__1___redArg___boxed(lean_object* v___y_4600_, lean_object* v___y_4601_){
_start:
{
lean_object* v_res_4602_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__1___redArg(v___y_4600_);
v_res_4602_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4602_, 0, _res.v0);
}
lean_dec(v___y_4600_);
return v_res_4602_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__1(lean_object* v___y_4603_, lean_object* v___y_4604_, lean_object* v___y_4605_, lean_object* v___y_4606_, lean_object* v___y_4607_, lean_object* v___y_4608_, lean_object* v___y_4609_, lean_object* v___y_4610_, lean_object* v___y_4611_, lean_object* v___y_4612_, lean_object* v___y_4613_){
_start:
{
return l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__1___redArg(v___y_4613_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__1___boxed(lean_object* v___y_4617_, lean_object* v___y_4618_, lean_object* v___y_4619_, lean_object* v___y_4620_, lean_object* v___y_4621_, lean_object* v___y_4622_, lean_object* v___y_4623_, lean_object* v___y_4624_, lean_object* v___y_4625_, lean_object* v___y_4626_, lean_object* v___y_4627_, lean_object* v___y_4628_){
_start:
{
lean_object* v_res_4629_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__1(v___y_4617_, v___y_4618_, v___y_4619_, v___y_4620_, v___y_4621_, v___y_4622_, v___y_4623_, v___y_4624_, v___y_4625_, v___y_4626_, v___y_4627_);
v_res_4629_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4629_, 0, _res.v0);
}
lean_dec(v___y_4627_);
lean_dec_ref(v___y_4626_);
lean_dec(v___y_4625_);
lean_dec_ref(v___y_4624_);
lean_dec(v___y_4623_);
lean_dec_ref(v___y_4622_);
lean_dec(v___y_4621_);
lean_dec_ref(v___y_4620_);
lean_dec(v___y_4619_);
lean_dec(v___y_4618_);
lean_dec_ref(v___y_4617_);
return v_res_4629_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_lratChecker___redArg___lam__0(lean_object* v_x_4630_, lean_object* v___y_4631_, lean_object* v___y_4632_, lean_object* v___y_4633_, lean_object* v___y_4634_, lean_object* v___y_4635_, lean_object* v___y_4636_, lean_object* v___y_4637_, lean_object* v___y_4638_, lean_object* v___y_4639_, lean_object* v___y_4640_, lean_object* v___y_4641_){
_start:
{
lean_object* v___x_4643_; uint8_t v_tag_4644_; 
v___x_4643_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_lratBitblaster___lam__12___closed__2));
v_tag_4644_ = 0;
struct lean_results_1 _res = {v___x_4643_, v_tag_4644_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_lratChecker___redArg___lam__0___boxed(lean_object* v_x_4645_, lean_object* v___y_4646_, lean_object* v___y_4647_, lean_object* v___y_4648_, lean_object* v___y_4649_, lean_object* v___y_4650_, lean_object* v___y_4651_, lean_object* v___y_4652_, lean_object* v___y_4653_, lean_object* v___y_4654_, lean_object* v___y_4655_, lean_object* v___y_4656_, lean_object* v___y_4657_){
_start:
{
lean_object* v_res_4658_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_lratChecker___redArg___lam__0(v_x_4645_, v___y_4646_, v___y_4647_, v___y_4648_, v___y_4649_, v___y_4650_, v___y_4651_, v___y_4652_, v___y_4653_, v___y_4654_, v___y_4655_, v___y_4656_);
v_res_4658_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4658_, 0, _res.v0);
}
lean_dec(v___y_4656_);
lean_dec_ref(v___y_4655_);
lean_dec(v___y_4654_);
lean_dec_ref(v___y_4653_);
lean_dec(v___y_4652_);
lean_dec_ref(v___y_4651_);
lean_dec(v___y_4650_);
lean_dec_ref(v___y_4649_);
lean_dec(v___y_4648_);
lean_dec(v___y_4647_);
lean_dec_ref(v___y_4646_);
lean_dec_ref(v_x_4645_);
return v_res_4658_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__2_spec__4(lean_object* v_e_4659_){
_start:
{
if (lean_ptr_tag(v_e_4659_) == 0)
{
uint8_t v___x_4660_; 
v___x_4660_ = 2;
return v___x_4660_;
}
else
{
uint8_t v___x_4661_; 
v___x_4661_ = 0;
return v___x_4661_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__2_spec__4___boxed(lean_object* v_e_4662_){
_start:
{
uint8_t v_res_4663_; lean_object* v_r_4664_; 
v_res_4663_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__2_spec__4(v_e_4662_);
lean_dec_ref(v_e_4662_);
v_r_4664_ = lean_box(v_res_4663_);
return v_r_4664_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__2_spec__2___redArg(lean_object* v_oldTraces_4665_, lean_object* v_data_4666_, lean_object* v_ref_4667_, lean_object* v_msg_4668_, lean_object* v___y_4669_, lean_object* v___y_4670_, lean_object* v___y_4671_, lean_object* v___y_4672_){
_start:
{
lean_object* v_toCold_4674_; lean_object* v_currRecDepth_4675_; lean_object* v_ref_4676_; uint16_t v_optionFlags_4677_; uint8_t v_suppressElabErrors_4678_; uint8_t v_checkDeprecated_4679_; uint8_t v_isRecordingDeps_4680_; lean_object* v_ref_4681_; lean_object* v___x_4682_; lean_object* v___x_4683_; lean_object* v_traceState_4684_; lean_object* v_traces_4685_; lean_object* v___x_4686_; size_t v_sz_4687_; size_t v___x_4688_; lean_object* v___x_4689_; lean_object* v_msg_4690_; lean_object* v___y_4691_; uint8_t v___y_4692_; lean_object* v___x_4693_; lean_object* v_traceState_4694_; lean_object* v_env_4695_; lean_object* v_nextMacroScope_4696_; lean_object* v_ngen_4697_; lean_object* v_auxDeclNGen_4698_; lean_object* v_cache_4699_; lean_object* v_recordedDeps_4700_; lean_object* v_messages_4701_; lean_object* v_infoState_4702_; lean_object* v_snapshotTasks_4703_; lean_object* v___x_4705_; uint8_t v_isShared_4706_; uint8_t v_isSharedCheck_4724_; 
v_toCold_4674_ = lean_ctor_get(v___y_4671_, 0);
v_currRecDepth_4675_ = lean_ctor_get(v___y_4671_, 1);
v_ref_4676_ = lean_ctor_get(v___y_4671_, 2);
v_optionFlags_4677_ = lean_ctor_get_uint16(v___y_4671_, sizeof(void*)*3);
v_suppressElabErrors_4678_ = lean_ctor_get_uint8(v___y_4671_, sizeof(void*)*3 + 2);
v_checkDeprecated_4679_ = lean_ctor_get_uint8(v___y_4671_, sizeof(void*)*3 + 3);
v_isRecordingDeps_4680_ = lean_ctor_get_uint8(v___y_4671_, sizeof(void*)*3 + 4);
v_ref_4681_ = l_Lean_replaceRef(v_ref_4667_, v_ref_4676_);
lean_inc(v_currRecDepth_4675_);
lean_inc_ref(v_toCold_4674_);
v___x_4682_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_4682_, 0, v_toCold_4674_);
lean_ctor_set(v___x_4682_, 1, v_currRecDepth_4675_);
lean_ctor_set(v___x_4682_, 2, v_ref_4681_);
lean_ctor_set_uint16(v___x_4682_, sizeof(void*)*3, v_optionFlags_4677_);
lean_ctor_set_uint8(v___x_4682_, sizeof(void*)*3 + 2, v_suppressElabErrors_4678_);
lean_ctor_set_uint8(v___x_4682_, sizeof(void*)*3 + 3, v_checkDeprecated_4679_);
lean_ctor_set_uint8(v___x_4682_, sizeof(void*)*3 + 4, v_isRecordingDeps_4680_);
v___x_4683_ = lean_st_ref_get(v___y_4672_);
v_traceState_4684_ = lean_ctor_get(v___x_4683_, 4);
lean_inc_ref(v_traceState_4684_);
lean_dec(v___x_4683_);
v_traces_4685_ = lean_ctor_get(v_traceState_4684_, 0);
lean_inc_ref(v_traces_4685_);
lean_dec_ref(v_traceState_4684_);
v___x_4686_ = l_Lean_PersistentArray_toArray___redArg(v_traces_4685_);
lean_dec_ref(v_traces_4685_);
v_sz_4687_ = lean_array_size(v___x_4686_);
v___x_4688_ = ((size_t)0ULL);
v___x_4689_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__2_spec__2_spec__3(v_sz_4687_, v___x_4688_, v___x_4686_);
v_msg_4690_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_msg_4690_, 0, v_data_4666_);
lean_ctor_set(v_msg_4690_, 1, v_msg_4668_);
lean_ctor_set(v_msg_4690_, 2, v___x_4689_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__3_spec__6(v_msg_4690_, v___y_4669_, v___y_4670_, v___x_4682_, v___y_4672_);
v___y_4691_ = _res.v0;
v___y_4692_ = _res.v1;
}
lean_dec_ref_known(v___x_4682_, 3);
v___x_4693_ = lean_st_ref_take(v___y_4672_);
v_traceState_4694_ = lean_ctor_get(v___x_4693_, 4);
v_env_4695_ = lean_ctor_get(v___x_4693_, 0);
v_nextMacroScope_4696_ = lean_ctor_get(v___x_4693_, 1);
v_ngen_4697_ = lean_ctor_get(v___x_4693_, 2);
v_auxDeclNGen_4698_ = lean_ctor_get(v___x_4693_, 3);
v_cache_4699_ = lean_ctor_get(v___x_4693_, 5);
v_recordedDeps_4700_ = lean_ctor_get(v___x_4693_, 6);
v_messages_4701_ = lean_ctor_get(v___x_4693_, 7);
v_infoState_4702_ = lean_ctor_get(v___x_4693_, 8);
v_snapshotTasks_4703_ = lean_ctor_get(v___x_4693_, 9);
v_isSharedCheck_4724_ = !lean_is_exclusive(v___x_4693_);
if (v_isSharedCheck_4724_ == 0)
{
v___x_4705_ = v___x_4693_;
v_isShared_4706_ = v_isSharedCheck_4724_;
goto v_resetjp_4704_;
}
else
{
lean_inc(v_snapshotTasks_4703_);
lean_inc(v_infoState_4702_);
lean_inc(v_messages_4701_);
lean_inc(v_recordedDeps_4700_);
lean_inc(v_cache_4699_);
lean_inc(v_traceState_4694_);
lean_inc(v_auxDeclNGen_4698_);
lean_inc(v_ngen_4697_);
lean_inc(v_nextMacroScope_4696_);
lean_inc(v_env_4695_);
lean_dec(v___x_4693_);
v___x_4705_ = lean_box(0);
v_isShared_4706_ = v_isSharedCheck_4724_;
goto v_resetjp_4704_;
}
v_resetjp_4704_:
{
uint64_t v_tid_4707_; lean_object* v___x_4709_; uint8_t v_isShared_4710_; uint8_t v_isSharedCheck_4722_; 
v_tid_4707_ = lean_ctor_get_uint64(v_traceState_4694_, sizeof(void*)*1);
v_isSharedCheck_4722_ = !lean_is_exclusive(v_traceState_4694_);
if (v_isSharedCheck_4722_ == 0)
{
lean_object* v_unused_4723_; 
v_unused_4723_ = lean_ctor_get(v_traceState_4694_, 0);
lean_dec(v_unused_4723_);
v___x_4709_ = v_traceState_4694_;
v_isShared_4710_ = v_isSharedCheck_4722_;
goto v_resetjp_4708_;
}
else
{
lean_dec(v_traceState_4694_);
v___x_4709_ = lean_box(0);
v_isShared_4710_ = v_isSharedCheck_4722_;
goto v_resetjp_4708_;
}
v_resetjp_4708_:
{
lean_object* v___x_4711_; lean_object* v___x_4712_; lean_object* v___x_4713_; lean_object* v___x_4715_; 
v___x_4711_ = lean_box(0);
v___x_4712_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4712_, 0, v_ref_4667_);
lean_ctor_set(v___x_4712_, 1, v___y_4691_);
v___x_4713_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_4665_, v___x_4712_);
if (v_isShared_4710_ == 0)
{
lean_ctor_set(v___x_4709_, 0, v___x_4713_);
v___x_4715_ = v___x_4709_;
goto v_reusejp_4714_;
}
else
{
lean_object* v_reuseFailAlloc_4721_; 
v_reuseFailAlloc_4721_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_4721_, 0, v___x_4713_);
lean_ctor_set_uint64(v_reuseFailAlloc_4721_, sizeof(void*)*1, v_tid_4707_);
v___x_4715_ = v_reuseFailAlloc_4721_;
goto v_reusejp_4714_;
}
v_reusejp_4714_:
{
lean_object* v___x_4717_; 
if (v_isShared_4706_ == 0)
{
lean_ctor_set(v___x_4705_, 4, v___x_4715_);
v___x_4717_ = v___x_4705_;
goto v_reusejp_4716_;
}
else
{
lean_object* v_reuseFailAlloc_4720_; 
v_reuseFailAlloc_4720_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4720_, 0, v_env_4695_);
lean_ctor_set(v_reuseFailAlloc_4720_, 1, v_nextMacroScope_4696_);
lean_ctor_set(v_reuseFailAlloc_4720_, 2, v_ngen_4697_);
lean_ctor_set(v_reuseFailAlloc_4720_, 3, v_auxDeclNGen_4698_);
lean_ctor_set(v_reuseFailAlloc_4720_, 4, v___x_4715_);
lean_ctor_set(v_reuseFailAlloc_4720_, 5, v_cache_4699_);
lean_ctor_set(v_reuseFailAlloc_4720_, 6, v_recordedDeps_4700_);
lean_ctor_set(v_reuseFailAlloc_4720_, 7, v_messages_4701_);
lean_ctor_set(v_reuseFailAlloc_4720_, 8, v_infoState_4702_);
lean_ctor_set(v_reuseFailAlloc_4720_, 9, v_snapshotTasks_4703_);
v___x_4717_ = v_reuseFailAlloc_4720_;
goto v_reusejp_4716_;
}
v_reusejp_4716_:
{
lean_object* v___x_4718_; uint8_t v_tag_4719_; 
v___x_4718_ = lean_st_ref_put(v___y_4672_, v___x_4717_);
v_tag_4719_ = 0;
struct lean_results_1 _res = {v___x_4711_, v_tag_4719_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__2_spec__2___redArg___boxed(lean_object* v_oldTraces_4725_, lean_object* v_data_4726_, lean_object* v_ref_4727_, lean_object* v_msg_4728_, lean_object* v___y_4729_, lean_object* v___y_4730_, lean_object* v___y_4731_, lean_object* v___y_4732_, lean_object* v___y_4733_){
_start:
{
lean_object* v_res_4734_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__2_spec__2___redArg(v_oldTraces_4725_, v_data_4726_, v_ref_4727_, v_msg_4728_, v___y_4729_, v___y_4730_, v___y_4731_, v___y_4732_);
v_res_4734_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4734_, 0, _res.v0);
}
lean_dec(v___y_4732_);
lean_dec_ref(v___y_4731_);
lean_dec(v___y_4730_);
lean_dec_ref(v___y_4729_);
return v_res_4734_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__2_spec__3___redArg(lean_object* v_x_4735_){
_start:
{
if (lean_ptr_tag(v_x_4735_) == 0)
{
lean_object* v_a_4737_; uint8_t v_tag_4738_; 
v_a_4737_ = lean_ctor_get(v_x_4735_, 0);
v_tag_4738_ = 1;
lean_inc(v_a_4737_);
struct lean_results_1 _res = {v_a_4737_, v_tag_4738_};
return _res;
}
else
{
lean_object* v_a_4739_; uint8_t v_tag_4740_; 
v_a_4739_ = lean_ctor_get(v_x_4735_, 0);
v_tag_4740_ = 0;
lean_inc(v_a_4739_);
struct lean_results_1 _res = {v_a_4739_, v_tag_4740_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__2_spec__3___redArg___boxed(lean_object* v_x_4741_, lean_object* v___y_4742_){
_start:
{
lean_object* v_res_4743_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__2_spec__3___redArg(v_x_4741_);
v_res_4743_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4743_, 0, _res.v0);
}
lean_dec_ref(v_x_4741_);
return v_res_4743_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__2(lean_object* v_cls_4744_, uint8_t v_collapsed_4745_, lean_object* v_tag_4746_, lean_object* v_opts_4747_, uint8_t v_clsEnabled_4748_, lean_object* v_oldTraces_4749_, lean_object* v_msg_4750_, lean_object* v_resStartStop_4751_, lean_object* v___y_4752_, lean_object* v___y_4753_, lean_object* v___y_4754_, lean_object* v___y_4755_, lean_object* v___y_4756_, lean_object* v___y_4757_, lean_object* v___y_4758_, lean_object* v___y_4759_, lean_object* v___y_4760_, lean_object* v___y_4761_, lean_object* v___y_4762_){
_start:
{
lean_object* v_fst_4764_; lean_object* v_snd_4765_; lean_object* v___y_4767_; lean_object* v___y_4768_; lean_object* v_data_4769_; lean_object* v_fst_4775_; lean_object* v_snd_4776_; lean_object* v___x_4777_; uint8_t v___x_4778_; lean_object* v___y_4780_; lean_object* v_a_4781_; uint8_t v___y_4796_; double v___y_4829_; 
v_fst_4764_ = lean_ctor_get(v_resStartStop_4751_, 0);
lean_inc(v_fst_4764_);
v_snd_4765_ = lean_ctor_get(v_resStartStop_4751_, 1);
lean_inc(v_snd_4765_);
lean_dec_ref(v_resStartStop_4751_);
v_fst_4775_ = lean_ctor_get(v_snd_4765_, 0);
lean_inc(v_fst_4775_);
v_snd_4776_ = lean_ctor_get(v_snd_4765_, 1);
lean_inc(v_snd_4776_);
lean_dec(v_snd_4765_);
v___x_4777_ = l_Lean_trace_profiler;
v___x_4778_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__1(v_opts_4747_, v___x_4777_);
if (v___x_4778_ == 0)
{
v___y_4796_ = v___x_4778_;
goto v___jp_4795_;
}
else
{
lean_object* v___x_4834_; uint8_t v___x_4835_; 
v___x_4834_ = l_Lean_trace_profiler_useHeartbeats;
v___x_4835_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__1(v_opts_4747_, v___x_4834_);
if (v___x_4835_ == 0)
{
lean_object* v___x_4836_; lean_object* v___x_4837_; double v___x_4838_; double v___x_4839_; double v___x_4840_; 
v___x_4836_ = l_Lean_trace_profiler_threshold;
v___x_4837_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl_spec__0(v_opts_4747_, v___x_4836_);
v___x_4838_ = lean_float_of_nat(v___x_4837_);
lean_dec(v___x_4837_);
v___x_4839_ = lean_float_of_bits(4652007308841189376ULL);
v___x_4840_ = lean_float_div(v___x_4838_, v___x_4839_);
v___y_4829_ = v___x_4840_;
goto v___jp_4828_;
}
else
{
lean_object* v___x_4841_; lean_object* v___x_4842_; double v___x_4843_; 
v___x_4841_ = l_Lean_trace_profiler_threshold;
v___x_4842_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_mkAuxDecl_spec__0(v_opts_4747_, v___x_4841_);
v___x_4843_ = lean_float_of_nat(v___x_4842_);
lean_dec(v___x_4842_);
v___y_4829_ = v___x_4843_;
goto v___jp_4828_;
}
}
v___jp_4766_:
{
lean_object* v___y_4770_; uint8_t v___y_4771_; 
lean_inc(v___y_4768_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__2_spec__2___redArg(v_oldTraces_4749_, v_data_4769_, v___y_4768_, v___y_4767_, v___y_4759_, v___y_4760_, v___y_4761_, v___y_4762_);
v___y_4770_ = _res.v0;
v___y_4771_ = _res.v1;
}
if (v___y_4771_ == 0)
{
lean_object* v___y_4772_; uint8_t v___y_4773_; 
lean_dec(v___y_4770_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__2_spec__3___redArg(v_fst_4764_);
v___y_4772_ = _res.v0;
v___y_4773_ = _res.v1;
}
lean_dec(v_fst_4764_);
struct lean_results_1 _res = {v___y_4772_, v___y_4773_};
return _res;
}
else
{
uint8_t v_tag_4774_; 
lean_dec(v_fst_4764_);
v_tag_4774_ = 1;
struct lean_results_1 _res = {v___y_4770_, v_tag_4774_};
return _res;
}
}
v___jp_4779_:
{
uint8_t v_result_4782_; lean_object* v___x_4783_; lean_object* v___x_4784_; double v___x_4785_; lean_object* v_data_4786_; 
v_result_4782_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__2_spec__4(v_fst_4764_);
v___x_4783_ = lean_box(v_result_4782_);
v___x_4784_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4784_, 0, v___x_4783_);
v___x_4785_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_4746_);
lean_inc_ref(v___x_4784_);
lean_inc(v_cls_4744_);
v_data_4786_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_4786_, 0, v_cls_4744_);
lean_ctor_set(v_data_4786_, 1, v___x_4784_);
lean_ctor_set(v_data_4786_, 2, v_tag_4746_);
lean_ctor_set_float(v_data_4786_, sizeof(void*)*3, v___x_4785_);
lean_ctor_set_float(v_data_4786_, sizeof(void*)*3 + 8, v___x_4785_);
lean_ctor_set_uint8(v_data_4786_, sizeof(void*)*3 + 16, v_collapsed_4745_);
if (v___x_4778_ == 0)
{
lean_dec_ref_known(v___x_4784_, 1);
lean_dec(v_snd_4776_);
lean_dec(v_fst_4775_);
lean_dec_ref(v_tag_4746_);
lean_dec(v_cls_4744_);
v___y_4767_ = v_a_4781_;
v___y_4768_ = v___y_4780_;
v_data_4769_ = v_data_4786_;
goto v___jp_4766_;
}
else
{
lean_object* v_data_4787_; double v___x_4788_; double v___x_4789_; 
lean_dec_ref_known(v_data_4786_, 3);
v_data_4787_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_4787_, 0, v_cls_4744_);
lean_ctor_set(v_data_4787_, 1, v___x_4784_);
lean_ctor_set(v_data_4787_, 2, v_tag_4746_);
v___x_4788_ = lean_unbox_float(v_fst_4775_);
lean_dec(v_fst_4775_);
lean_ctor_set_float(v_data_4787_, sizeof(void*)*3, v___x_4788_);
v___x_4789_ = lean_unbox_float(v_snd_4776_);
lean_dec(v_snd_4776_);
lean_ctor_set_float(v_data_4787_, sizeof(void*)*3 + 8, v___x_4789_);
lean_ctor_set_uint8(v_data_4787_, sizeof(void*)*3 + 16, v_collapsed_4745_);
v___y_4767_ = v_a_4781_;
v___y_4768_ = v___y_4780_;
v_data_4769_ = v_data_4787_;
goto v___jp_4766_;
}
}
v___jp_4790_:
{
lean_object* v_ref_4791_; lean_object* v___x_4792_; 
v_ref_4791_ = lean_ctor_get(v___y_4761_, 2);
lean_inc(v___y_4762_);
lean_inc_ref(v___y_4761_);
lean_inc(v___y_4760_);
lean_inc_ref(v___y_4759_);
lean_inc(v___y_4758_);
lean_inc_ref(v___y_4757_);
lean_inc(v___y_4756_);
lean_inc_ref(v___y_4755_);
lean_inc(v___y_4754_);
lean_inc(v___y_4753_);
lean_inc_ref(v___y_4752_);
lean_inc(v_fst_4764_);
v___x_4792_ = lean_apply_13(v_msg_4750_, v_fst_4764_, v___y_4752_, v___y_4753_, v___y_4754_, v___y_4755_, v___y_4756_, v___y_4757_, v___y_4758_, v___y_4759_, v___y_4760_, v___y_4761_, v___y_4762_, lean_box(0));
if (lean_ptr_tag(v___x_4792_) == 0)
{
lean_object* v_a_4793_; 
v_a_4793_ = lean_ctor_get(v___x_4792_, 0);
lean_inc(v_a_4793_);
lean_dec_ref_known(v___x_4792_, 1);
v___y_4780_ = v_ref_4791_;
v_a_4781_ = v_a_4793_;
goto v___jp_4779_;
}
else
{
lean_object* v___x_4794_; 
lean_dec_ref_known(v___x_4792_, 1);
v___x_4794_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__4___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__4___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__4___closed__1);
v___y_4780_ = v_ref_4791_;
v_a_4781_ = v___x_4794_;
goto v___jp_4779_;
}
}
v___jp_4795_:
{
if (v_clsEnabled_4748_ == 0)
{
if (v___y_4796_ == 0)
{
lean_object* v___x_4797_; lean_object* v_traceState_4798_; lean_object* v_env_4799_; lean_object* v_nextMacroScope_4800_; lean_object* v_ngen_4801_; lean_object* v_auxDeclNGen_4802_; lean_object* v_cache_4803_; lean_object* v_recordedDeps_4804_; lean_object* v_messages_4805_; lean_object* v_infoState_4806_; lean_object* v_snapshotTasks_4807_; lean_object* v___x_4809_; uint8_t v_isShared_4810_; uint8_t v_isSharedCheck_4827_; 
lean_dec(v_snd_4776_);
lean_dec(v_fst_4775_);
lean_dec_ref(v_msg_4750_);
lean_dec_ref(v_tag_4746_);
lean_dec(v_cls_4744_);
v___x_4797_ = lean_st_ref_take(v___y_4762_);
v_traceState_4798_ = lean_ctor_get(v___x_4797_, 4);
v_env_4799_ = lean_ctor_get(v___x_4797_, 0);
v_nextMacroScope_4800_ = lean_ctor_get(v___x_4797_, 1);
v_ngen_4801_ = lean_ctor_get(v___x_4797_, 2);
v_auxDeclNGen_4802_ = lean_ctor_get(v___x_4797_, 3);
v_cache_4803_ = lean_ctor_get(v___x_4797_, 5);
v_recordedDeps_4804_ = lean_ctor_get(v___x_4797_, 6);
v_messages_4805_ = lean_ctor_get(v___x_4797_, 7);
v_infoState_4806_ = lean_ctor_get(v___x_4797_, 8);
v_snapshotTasks_4807_ = lean_ctor_get(v___x_4797_, 9);
v_isSharedCheck_4827_ = !lean_is_exclusive(v___x_4797_);
if (v_isSharedCheck_4827_ == 0)
{
v___x_4809_ = v___x_4797_;
v_isShared_4810_ = v_isSharedCheck_4827_;
goto v_resetjp_4808_;
}
else
{
lean_inc(v_snapshotTasks_4807_);
lean_inc(v_infoState_4806_);
lean_inc(v_messages_4805_);
lean_inc(v_recordedDeps_4804_);
lean_inc(v_cache_4803_);
lean_inc(v_traceState_4798_);
lean_inc(v_auxDeclNGen_4802_);
lean_inc(v_ngen_4801_);
lean_inc(v_nextMacroScope_4800_);
lean_inc(v_env_4799_);
lean_dec(v___x_4797_);
v___x_4809_ = lean_box(0);
v_isShared_4810_ = v_isSharedCheck_4827_;
goto v_resetjp_4808_;
}
v_resetjp_4808_:
{
uint64_t v_tid_4811_; lean_object* v_traces_4812_; lean_object* v___x_4814_; uint8_t v_isShared_4815_; uint8_t v_isSharedCheck_4826_; 
v_tid_4811_ = lean_ctor_get_uint64(v_traceState_4798_, sizeof(void*)*1);
v_traces_4812_ = lean_ctor_get(v_traceState_4798_, 0);
v_isSharedCheck_4826_ = !lean_is_exclusive(v_traceState_4798_);
if (v_isSharedCheck_4826_ == 0)
{
v___x_4814_ = v_traceState_4798_;
v_isShared_4815_ = v_isSharedCheck_4826_;
goto v_resetjp_4813_;
}
else
{
lean_inc(v_traces_4812_);
lean_dec(v_traceState_4798_);
v___x_4814_ = lean_box(0);
v_isShared_4815_ = v_isSharedCheck_4826_;
goto v_resetjp_4813_;
}
v_resetjp_4813_:
{
lean_object* v___x_4816_; lean_object* v___x_4818_; 
v___x_4816_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_4749_, v_traces_4812_);
lean_dec_ref(v_traces_4812_);
if (v_isShared_4815_ == 0)
{
lean_ctor_set(v___x_4814_, 0, v___x_4816_);
v___x_4818_ = v___x_4814_;
goto v_reusejp_4817_;
}
else
{
lean_object* v_reuseFailAlloc_4825_; 
v_reuseFailAlloc_4825_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_4825_, 0, v___x_4816_);
lean_ctor_set_uint64(v_reuseFailAlloc_4825_, sizeof(void*)*1, v_tid_4811_);
v___x_4818_ = v_reuseFailAlloc_4825_;
goto v_reusejp_4817_;
}
v_reusejp_4817_:
{
lean_object* v___x_4820_; 
if (v_isShared_4810_ == 0)
{
lean_ctor_set(v___x_4809_, 4, v___x_4818_);
v___x_4820_ = v___x_4809_;
goto v_reusejp_4819_;
}
else
{
lean_object* v_reuseFailAlloc_4824_; 
v_reuseFailAlloc_4824_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4824_, 0, v_env_4799_);
lean_ctor_set(v_reuseFailAlloc_4824_, 1, v_nextMacroScope_4800_);
lean_ctor_set(v_reuseFailAlloc_4824_, 2, v_ngen_4801_);
lean_ctor_set(v_reuseFailAlloc_4824_, 3, v_auxDeclNGen_4802_);
lean_ctor_set(v_reuseFailAlloc_4824_, 4, v___x_4818_);
lean_ctor_set(v_reuseFailAlloc_4824_, 5, v_cache_4803_);
lean_ctor_set(v_reuseFailAlloc_4824_, 6, v_recordedDeps_4804_);
lean_ctor_set(v_reuseFailAlloc_4824_, 7, v_messages_4805_);
lean_ctor_set(v_reuseFailAlloc_4824_, 8, v_infoState_4806_);
lean_ctor_set(v_reuseFailAlloc_4824_, 9, v_snapshotTasks_4807_);
v___x_4820_ = v_reuseFailAlloc_4824_;
goto v_reusejp_4819_;
}
v_reusejp_4819_:
{
lean_object* v___x_4821_; lean_object* v___y_4822_; uint8_t v___y_4823_; 
v___x_4821_ = lean_st_ref_put(v___y_4762_, v___x_4820_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__2_spec__3___redArg(v_fst_4764_);
v___y_4822_ = _res.v0;
v___y_4823_ = _res.v1;
}
lean_dec(v_fst_4764_);
struct lean_results_1 _res = {v___y_4822_, v___y_4823_};
return _res;
}
}
}
}
}
else
{
goto v___jp_4790_;
}
}
else
{
goto v___jp_4790_;
}
}
v___jp_4828_:
{
double v___x_4830_; double v___x_4831_; double v___x_4832_; uint8_t v___x_4833_; 
v___x_4830_ = lean_unbox_float(v_snd_4776_);
v___x_4831_ = lean_unbox_float(v_fst_4775_);
v___x_4832_ = lean_float_sub(v___x_4830_, v___x_4831_);
v___x_4833_ = lean_float_decLt(v___y_4829_, v___x_4832_);
v___y_4796_ = v___x_4833_;
goto v___jp_4795_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__2___boxed(lean_object** _args){
lean_object* v_cls_4844_ = _args[0];
lean_object* v_collapsed_4845_ = _args[1];
lean_object* v_tag_4846_ = _args[2];
lean_object* v_opts_4847_ = _args[3];
lean_object* v_clsEnabled_4848_ = _args[4];
lean_object* v_oldTraces_4849_ = _args[5];
lean_object* v_msg_4850_ = _args[6];
lean_object* v_resStartStop_4851_ = _args[7];
lean_object* v___y_4852_ = _args[8];
lean_object* v___y_4853_ = _args[9];
lean_object* v___y_4854_ = _args[10];
lean_object* v___y_4855_ = _args[11];
lean_object* v___y_4856_ = _args[12];
lean_object* v___y_4857_ = _args[13];
lean_object* v___y_4858_ = _args[14];
lean_object* v___y_4859_ = _args[15];
lean_object* v___y_4860_ = _args[16];
lean_object* v___y_4861_ = _args[17];
lean_object* v___y_4862_ = _args[18];
lean_object* v___y_4863_ = _args[19];
_start:
{
uint8_t v_collapsed_boxed_4864_; uint8_t v_clsEnabled_boxed_4865_; lean_object* v_res_4866_; 
v_collapsed_boxed_4864_ = lean_unbox(v_collapsed_4845_);
v_clsEnabled_boxed_4865_ = lean_unbox(v_clsEnabled_4848_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__2(v_cls_4844_, v_collapsed_boxed_4864_, v_tag_4846_, v_opts_4847_, v_clsEnabled_boxed_4865_, v_oldTraces_4849_, v_msg_4850_, v_resStartStop_4851_, v___y_4852_, v___y_4853_, v___y_4854_, v___y_4855_, v___y_4856_, v___y_4857_, v___y_4858_, v___y_4859_, v___y_4860_, v___y_4861_, v___y_4862_);
v_res_4866_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4866_, 0, _res.v0);
}
lean_dec(v___y_4862_);
lean_dec_ref(v___y_4861_);
lean_dec(v___y_4860_);
lean_dec_ref(v___y_4859_);
lean_dec(v___y_4858_);
lean_dec_ref(v___y_4857_);
lean_dec(v___y_4856_);
lean_dec_ref(v___y_4855_);
lean_dec(v___y_4854_);
lean_dec(v___y_4853_);
lean_dec_ref(v___y_4852_);
lean_dec_ref(v_opts_4847_);
return v_res_4866_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__0___redArg(lean_object* v_mvarId_4867_, lean_object* v_val_4868_, lean_object* v___y_4869_){
_start:
{
lean_object* v___x_4871_; lean_object* v_mctx_4872_; lean_object* v_cache_4873_; lean_object* v_zetaDeltaFVarIds_4874_; lean_object* v_postponed_4875_; lean_object* v_diag_4876_; lean_object* v___x_4878_; uint8_t v_isShared_4879_; uint8_t v_isSharedCheck_4905_; 
v___x_4871_ = lean_st_ref_take(v___y_4869_);
v_mctx_4872_ = lean_ctor_get(v___x_4871_, 0);
v_cache_4873_ = lean_ctor_get(v___x_4871_, 1);
v_zetaDeltaFVarIds_4874_ = lean_ctor_get(v___x_4871_, 2);
v_postponed_4875_ = lean_ctor_get(v___x_4871_, 3);
v_diag_4876_ = lean_ctor_get(v___x_4871_, 4);
v_isSharedCheck_4905_ = !lean_is_exclusive(v___x_4871_);
if (v_isSharedCheck_4905_ == 0)
{
v___x_4878_ = v___x_4871_;
v_isShared_4879_ = v_isSharedCheck_4905_;
goto v_resetjp_4877_;
}
else
{
lean_inc(v_diag_4876_);
lean_inc(v_postponed_4875_);
lean_inc(v_zetaDeltaFVarIds_4874_);
lean_inc(v_cache_4873_);
lean_inc(v_mctx_4872_);
lean_dec(v___x_4871_);
v___x_4878_ = lean_box(0);
v_isShared_4879_ = v_isSharedCheck_4905_;
goto v_resetjp_4877_;
}
v_resetjp_4877_:
{
lean_object* v_depth_4880_; lean_object* v_levelAssignDepth_4881_; lean_object* v_lmvarCounter_4882_; lean_object* v_mvarCounter_4883_; lean_object* v_lDecls_4884_; lean_object* v_decls_4885_; lean_object* v_userNames_4886_; lean_object* v_lAssignment_4887_; lean_object* v_eAssignment_4888_; lean_object* v_dAssignment_4889_; lean_object* v_instanceTypedMVars_4890_; lean_object* v___x_4892_; uint8_t v_isShared_4893_; uint8_t v_isSharedCheck_4904_; 
v_depth_4880_ = lean_ctor_get(v_mctx_4872_, 0);
v_levelAssignDepth_4881_ = lean_ctor_get(v_mctx_4872_, 1);
v_lmvarCounter_4882_ = lean_ctor_get(v_mctx_4872_, 2);
v_mvarCounter_4883_ = lean_ctor_get(v_mctx_4872_, 3);
v_lDecls_4884_ = lean_ctor_get(v_mctx_4872_, 4);
v_decls_4885_ = lean_ctor_get(v_mctx_4872_, 5);
v_userNames_4886_ = lean_ctor_get(v_mctx_4872_, 6);
v_lAssignment_4887_ = lean_ctor_get(v_mctx_4872_, 7);
v_eAssignment_4888_ = lean_ctor_get(v_mctx_4872_, 8);
v_dAssignment_4889_ = lean_ctor_get(v_mctx_4872_, 9);
v_instanceTypedMVars_4890_ = lean_ctor_get(v_mctx_4872_, 10);
v_isSharedCheck_4904_ = !lean_is_exclusive(v_mctx_4872_);
if (v_isSharedCheck_4904_ == 0)
{
v___x_4892_ = v_mctx_4872_;
v_isShared_4893_ = v_isSharedCheck_4904_;
goto v_resetjp_4891_;
}
else
{
lean_inc(v_instanceTypedMVars_4890_);
lean_inc(v_dAssignment_4889_);
lean_inc(v_eAssignment_4888_);
lean_inc(v_lAssignment_4887_);
lean_inc(v_userNames_4886_);
lean_inc(v_decls_4885_);
lean_inc(v_lDecls_4884_);
lean_inc(v_mvarCounter_4883_);
lean_inc(v_lmvarCounter_4882_);
lean_inc(v_levelAssignDepth_4881_);
lean_inc(v_depth_4880_);
lean_dec(v_mctx_4872_);
v___x_4892_ = lean_box(0);
v_isShared_4893_ = v_isSharedCheck_4904_;
goto v_resetjp_4891_;
}
v_resetjp_4891_:
{
lean_object* v___x_4894_; lean_object* v___x_4895_; lean_object* v___x_4897_; 
v___x_4894_ = lean_box(0);
v___x_4895_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratBitblaster_spec__3_spec__5___redArg(v_eAssignment_4888_, v_mvarId_4867_, v_val_4868_);
if (v_isShared_4893_ == 0)
{
lean_ctor_set(v___x_4892_, 8, v___x_4895_);
v___x_4897_ = v___x_4892_;
goto v_reusejp_4896_;
}
else
{
lean_object* v_reuseFailAlloc_4903_; 
v_reuseFailAlloc_4903_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_4903_, 0, v_depth_4880_);
lean_ctor_set(v_reuseFailAlloc_4903_, 1, v_levelAssignDepth_4881_);
lean_ctor_set(v_reuseFailAlloc_4903_, 2, v_lmvarCounter_4882_);
lean_ctor_set(v_reuseFailAlloc_4903_, 3, v_mvarCounter_4883_);
lean_ctor_set(v_reuseFailAlloc_4903_, 4, v_lDecls_4884_);
lean_ctor_set(v_reuseFailAlloc_4903_, 5, v_decls_4885_);
lean_ctor_set(v_reuseFailAlloc_4903_, 6, v_userNames_4886_);
lean_ctor_set(v_reuseFailAlloc_4903_, 7, v_lAssignment_4887_);
lean_ctor_set(v_reuseFailAlloc_4903_, 8, v___x_4895_);
lean_ctor_set(v_reuseFailAlloc_4903_, 9, v_dAssignment_4889_);
lean_ctor_set(v_reuseFailAlloc_4903_, 10, v_instanceTypedMVars_4890_);
v___x_4897_ = v_reuseFailAlloc_4903_;
goto v_reusejp_4896_;
}
v_reusejp_4896_:
{
lean_object* v___x_4899_; 
if (v_isShared_4879_ == 0)
{
lean_ctor_set(v___x_4878_, 0, v___x_4897_);
v___x_4899_ = v___x_4878_;
goto v_reusejp_4898_;
}
else
{
lean_object* v_reuseFailAlloc_4902_; 
v_reuseFailAlloc_4902_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4902_, 0, v___x_4897_);
lean_ctor_set(v_reuseFailAlloc_4902_, 1, v_cache_4873_);
lean_ctor_set(v_reuseFailAlloc_4902_, 2, v_zetaDeltaFVarIds_4874_);
lean_ctor_set(v_reuseFailAlloc_4902_, 3, v_postponed_4875_);
lean_ctor_set(v_reuseFailAlloc_4902_, 4, v_diag_4876_);
v___x_4899_ = v_reuseFailAlloc_4902_;
goto v_reusejp_4898_;
}
v_reusejp_4898_:
{
lean_object* v___x_4900_; uint8_t v_tag_4901_; 
v___x_4900_ = lean_st_ref_put(v___y_4869_, v___x_4899_);
v_tag_4901_ = 0;
struct lean_results_1 _res = {v___x_4894_, v_tag_4901_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__0___redArg___boxed(lean_object* v_mvarId_4906_, lean_object* v_val_4907_, lean_object* v___y_4908_, lean_object* v___y_4909_){
_start:
{
lean_object* v_res_4910_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__0___redArg(v_mvarId_4906_, v_val_4907_, v___y_4908_);
v_res_4910_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4910_, 0, _res.v0);
}
lean_dec(v___y_4908_);
return v_res_4910_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_lratChecker___redArg(lean_object* v_ctx_4916_, lean_object* v_goal_4917_, lean_object* v_reflectionResult_4918_, lean_object* v_a_4919_, lean_object* v_a_4920_, lean_object* v_a_4921_, lean_object* v_a_4922_, lean_object* v_a_4923_, lean_object* v_a_4924_, lean_object* v_a_4925_, lean_object* v_a_4926_, lean_object* v_a_4927_, lean_object* v_a_4928_, lean_object* v_a_4929_){
_start:
{
lean_object* v_cert_4932_; lean_object* v___y_4933_; lean_object* v___y_4934_; lean_object* v___y_4935_; lean_object* v___y_4936_; lean_object* v___y_4937_; lean_object* v___y_4938_; lean_object* v___y_4939_; lean_object* v___y_4940_; lean_object* v___y_4941_; lean_object* v___y_4942_; lean_object* v___y_4943_; lean_object* v_toCold_4955_; lean_object* v_options_4956_; uint8_t v_hasTrace_4957_; 
v_toCold_4955_ = lean_ctor_get(v_a_4928_, 0);
v_options_4956_ = lean_ctor_get(v_toCold_4955_, 2);
v_hasTrace_4957_ = lean_ctor_get_uint8(v_options_4956_, sizeof(void*)*1);
if (v_hasTrace_4957_ == 0)
{
lean_object* v_config_4958_; lean_object* v_lratPath_4959_; uint8_t v_trimProofs_4960_; lean_object* v___y_4961_; uint8_t v___y_4962_; 
v_config_4958_ = lean_ctor_get(v_ctx_4916_, 5);
v_lratPath_4959_ = lean_ctor_get(v_ctx_4916_, 4);
v_trimProofs_4960_ = lean_ctor_get_uint8(v_config_4958_, sizeof(void*)*3);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_LratCert_ofFile(v_lratPath_4959_, v_trimProofs_4960_, v_a_4928_, v_a_4929_);
v___y_4961_ = _res.v0;
v___y_4962_ = _res.v1;
}
if (v___y_4962_ == 0)
{
v_cert_4932_ = v___y_4961_;
v___y_4933_ = v_a_4919_;
v___y_4934_ = v_a_4920_;
v___y_4935_ = v_a_4921_;
v___y_4936_ = v_a_4922_;
v___y_4937_ = v_a_4923_;
v___y_4938_ = v_a_4924_;
v___y_4939_ = v_a_4925_;
v___y_4940_ = v_a_4926_;
v___y_4941_ = v_a_4927_;
v___y_4942_ = v_a_4928_;
v___y_4943_ = v_a_4929_;
goto v___jp_4931_;
}
else
{
uint8_t v_tag_4963_; 
lean_dec_ref(v_reflectionResult_4918_);
lean_dec(v_goal_4917_);
lean_dec_ref(v_ctx_4916_);
v_tag_4963_ = 1;
struct lean_results_1 _res = {v___y_4961_, v_tag_4963_};
return _res;
}
}
else
{
lean_object* v_config_4964_; lean_object* v_lratPath_4965_; uint8_t v_trimProofs_4966_; lean_object* v_inheritedTraceOptions_4967_; lean_object* v___f_4968_; lean_object* v___x_4969_; lean_object* v___x_4970_; lean_object* v___x_4971_; uint8_t v___x_4972_; lean_object* v___y_4974_; lean_object* v___y_4975_; lean_object* v_a_4976_; lean_object* v___y_4990_; lean_object* v___y_4991_; lean_object* v_a_4992_; lean_object* v___y_4995_; lean_object* v___y_4996_; lean_object* v_a_4997_; lean_object* v___y_5008_; lean_object* v___y_5009_; lean_object* v_a_5010_; 
v_config_4964_ = lean_ctor_get(v_ctx_4916_, 5);
v_lratPath_4965_ = lean_ctor_get(v_ctx_4916_, 4);
v_trimProofs_4966_ = lean_ctor_get_uint8(v_config_4964_, sizeof(void*)*3);
v_inheritedTraceOptions_4967_ = lean_ctor_get(v_toCold_4955_, 11);
v___f_4968_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_lratChecker___redArg___closed__1));
v___x_4969_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__3));
v___x_4970_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__11));
v___x_4971_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__23, &l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__23_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof___closed__23);
v___x_4972_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4967_, v_options_4956_, v___x_4971_);
if (v___x_4972_ == 0)
{
lean_object* v___x_5039_; uint8_t v___x_5040_; 
v___x_5039_ = l_Lean_trace_profiler;
v___x_5040_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__1(v_options_4956_, v___x_5039_);
if (v___x_5040_ == 0)
{
lean_object* v___y_5041_; uint8_t v___y_5042_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_LratCert_ofFile(v_lratPath_4965_, v_trimProofs_4966_, v_a_4928_, v_a_4929_);
v___y_5041_ = _res.v0;
v___y_5042_ = _res.v1;
}
if (v___y_5042_ == 0)
{
v_cert_4932_ = v___y_5041_;
v___y_4933_ = v_a_4919_;
v___y_4934_ = v_a_4920_;
v___y_4935_ = v_a_4921_;
v___y_4936_ = v_a_4922_;
v___y_4937_ = v_a_4923_;
v___y_4938_ = v_a_4924_;
v___y_4939_ = v_a_4925_;
v___y_4940_ = v_a_4926_;
v___y_4941_ = v_a_4927_;
v___y_4942_ = v_a_4928_;
v___y_4943_ = v_a_4929_;
goto v___jp_4931_;
}
else
{
uint8_t v_tag_5043_; 
lean_dec_ref(v_reflectionResult_4918_);
lean_dec(v_goal_4917_);
lean_dec_ref(v_ctx_4916_);
v_tag_5043_ = 1;
struct lean_results_1 _res = {v___y_5041_, v_tag_5043_};
return _res;
}
}
else
{
goto v___jp_5012_;
}
}
else
{
goto v___jp_5012_;
}
v___jp_4973_:
{
lean_object* v___x_4977_; double v___x_4978_; double v___x_4979_; double v___x_4980_; double v___x_4981_; double v___x_4982_; lean_object* v___x_4983_; lean_object* v___x_4984_; lean_object* v___x_4985_; lean_object* v___x_4986_; 
v___x_4977_ = lean_io_mono_nanos_now();
v___x_4978_ = lean_float_of_nat(v___y_4975_);
lean_dec(v___y_4975_);
v___x_4979_ = lean_float_of_bits(4741671816366391296ULL);
v___x_4980_ = lean_float_div(v___x_4978_, v___x_4979_);
v___x_4981_ = lean_float_of_nat(v___x_4977_);
lean_dec(v___x_4977_);
v___x_4982_ = lean_float_div(v___x_4981_, v___x_4979_);
v___x_4983_ = lean_box_float(v___x_4980_);
v___x_4984_ = lean_box_float(v___x_4982_);
v___x_4985_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4985_, 0, v___x_4983_);
lean_ctor_set(v___x_4985_, 1, v___x_4984_);
v___x_4986_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4986_, 0, v_a_4976_);
lean_ctor_set(v___x_4986_, 1, v___x_4985_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__2(v___x_4969_, v_hasTrace_4957_, v___x_4970_, v_options_4956_, v___x_4972_, v___y_4974_, v___f_4968_, v___x_4986_, v_a_4919_, v_a_4920_, v_a_4921_, v_a_4922_, v_a_4923_, v_a_4924_, v_a_4925_, v_a_4926_, v_a_4927_, v_a_4928_, v_a_4929_);
}
v___jp_4989_:
{
lean_object* v___x_4993_; 
v___x_4993_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4993_, 0, v_a_4992_);
v___y_4974_ = v___y_4990_;
v___y_4975_ = v___y_4991_;
v_a_4976_ = v___x_4993_;
goto v___jp_4973_;
}
v___jp_4994_:
{
lean_object* v___x_4998_; double v___x_4999_; double v___x_5000_; lean_object* v___x_5001_; lean_object* v___x_5002_; lean_object* v___x_5003_; lean_object* v___x_5004_; 
v___x_4998_ = lean_io_get_num_heartbeats();
v___x_4999_ = lean_float_of_nat(v___y_4996_);
lean_dec(v___y_4996_);
v___x_5000_ = lean_float_of_nat(v___x_4998_);
lean_dec(v___x_4998_);
v___x_5001_ = lean_box_float(v___x_4999_);
v___x_5002_ = lean_box_float(v___x_5000_);
v___x_5003_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5003_, 0, v___x_5001_);
lean_ctor_set(v___x_5003_, 1, v___x_5002_);
v___x_5004_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5004_, 0, v_a_4997_);
lean_ctor_set(v___x_5004_, 1, v___x_5003_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__2(v___x_4969_, v_hasTrace_4957_, v___x_4970_, v_options_4956_, v___x_4972_, v___y_4995_, v___f_4968_, v___x_5004_, v_a_4919_, v_a_4920_, v_a_4921_, v_a_4922_, v_a_4923_, v_a_4924_, v_a_4925_, v_a_4926_, v_a_4927_, v_a_4928_, v_a_4929_);
}
v___jp_5007_:
{
lean_object* v___x_5011_; 
v___x_5011_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5011_, 0, v_a_5010_);
v___y_4995_ = v___y_5008_;
v___y_4996_ = v___y_5009_;
v_a_4997_ = v___x_5011_;
goto v___jp_4994_;
}
v___jp_5012_:
{
lean_object* v___y_5013_; uint8_t v___y_5014_; lean_object* v___x_5015_; uint8_t v___x_5016_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__1___redArg(v_a_4929_);
v___y_5013_ = _res.v0;
v___y_5014_ = _res.v1;
}
v___x_5015_ = l_Lean_trace_profiler_useHeartbeats;
v___x_5016_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof_spec__1(v_options_4956_, v___x_5015_);
if (v___x_5016_ == 0)
{
lean_object* v___x_5017_; lean_object* v___y_5018_; uint8_t v___y_5019_; 
v___x_5017_ = lean_io_mono_nanos_now();
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_LratCert_ofFile(v_lratPath_4965_, v_trimProofs_4966_, v_a_4928_, v_a_4929_);
v___y_5018_ = _res.v0;
v___y_5019_ = _res.v1;
}
if (v___y_5019_ == 0)
{
lean_object* v___y_5020_; uint8_t v___y_5021_; 
lean_inc_ref(v_reflectionResult_4918_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof(v___y_5018_, v_ctx_4916_, v_reflectionResult_4918_, v_a_4926_, v_a_4927_, v_a_4928_, v_a_4929_);
v___y_5020_ = _res.v0;
v___y_5021_ = _res.v1;
}
if (v___y_5021_ == 0)
{
lean_object* v_satExpr_5022_; lean_object* v___y_5023_; uint8_t v___y_5024_; 
v_satExpr_5022_ = lean_ctor_get(v_reflectionResult_4918_, 0);
lean_inc_ref(v_satExpr_5022_);
lean_dec_ref(v_reflectionResult_4918_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_SatAtBVLogical_proveFalse(v_satExpr_5022_, v___y_5020_, v_a_4919_, v_a_4920_, v_a_4921_, v_a_4922_, v_a_4923_, v_a_4924_, v_a_4925_, v_a_4926_, v_a_4927_, v_a_4928_, v_a_4929_);
v___y_5023_ = _res.v0;
v___y_5024_ = _res.v1;
}
if (v___y_5024_ == 0)
{
lean_object* v___y_5025_; uint8_t v___y_5026_; lean_object* v___x_5027_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__0___redArg(v_goal_4917_, v___y_5023_, v_a_4927_);
v___y_5025_ = _res.v0;
v___y_5026_ = _res.v1;
}
lean_dec(v___y_5025_);
v___x_5027_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_lratChecker___redArg___closed__2));
v___y_4974_ = v___y_5013_;
v___y_4975_ = v___x_5017_;
v_a_4976_ = v___x_5027_;
goto v___jp_4973_;
}
else
{
lean_dec(v_goal_4917_);
v___y_4990_ = v___y_5013_;
v___y_4991_ = v___x_5017_;
v_a_4992_ = v___y_5023_;
goto v___jp_4989_;
}
}
else
{
lean_dec_ref(v_reflectionResult_4918_);
lean_dec(v_goal_4917_);
v___y_4990_ = v___y_5013_;
v___y_4991_ = v___x_5017_;
v_a_4992_ = v___y_5020_;
goto v___jp_4989_;
}
}
else
{
lean_dec_ref(v_reflectionResult_4918_);
lean_dec(v_goal_4917_);
lean_dec_ref(v_ctx_4916_);
v___y_4990_ = v___y_5013_;
v___y_4991_ = v___x_5017_;
v_a_4992_ = v___y_5018_;
goto v___jp_4989_;
}
}
else
{
lean_object* v___x_5028_; lean_object* v___y_5029_; uint8_t v___y_5030_; 
v___x_5028_ = lean_io_get_num_heartbeats();
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_LratCert_ofFile(v_lratPath_4965_, v_trimProofs_4966_, v_a_4928_, v_a_4929_);
v___y_5029_ = _res.v0;
v___y_5030_ = _res.v1;
}
if (v___y_5030_ == 0)
{
lean_object* v___y_5031_; uint8_t v___y_5032_; 
lean_inc_ref(v_reflectionResult_4918_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof(v___y_5029_, v_ctx_4916_, v_reflectionResult_4918_, v_a_4926_, v_a_4927_, v_a_4928_, v_a_4929_);
v___y_5031_ = _res.v0;
v___y_5032_ = _res.v1;
}
if (v___y_5032_ == 0)
{
lean_object* v_satExpr_5033_; lean_object* v___y_5034_; uint8_t v___y_5035_; 
v_satExpr_5033_ = lean_ctor_get(v_reflectionResult_4918_, 0);
lean_inc_ref(v_satExpr_5033_);
lean_dec_ref(v_reflectionResult_4918_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_SatAtBVLogical_proveFalse(v_satExpr_5033_, v___y_5031_, v_a_4919_, v_a_4920_, v_a_4921_, v_a_4922_, v_a_4923_, v_a_4924_, v_a_4925_, v_a_4926_, v_a_4927_, v_a_4928_, v_a_4929_);
v___y_5034_ = _res.v0;
v___y_5035_ = _res.v1;
}
if (v___y_5035_ == 0)
{
lean_object* v___y_5036_; uint8_t v___y_5037_; lean_object* v___x_5038_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__0___redArg(v_goal_4917_, v___y_5034_, v_a_4927_);
v___y_5036_ = _res.v0;
v___y_5037_ = _res.v1;
}
lean_dec(v___y_5036_);
v___x_5038_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_lratChecker___redArg___closed__2));
v___y_4995_ = v___y_5013_;
v___y_4996_ = v___x_5028_;
v_a_4997_ = v___x_5038_;
goto v___jp_4994_;
}
else
{
lean_dec(v_goal_4917_);
v___y_5008_ = v___y_5013_;
v___y_5009_ = v___x_5028_;
v_a_5010_ = v___y_5034_;
goto v___jp_5007_;
}
}
else
{
lean_dec_ref(v_reflectionResult_4918_);
lean_dec(v_goal_4917_);
v___y_5008_ = v___y_5013_;
v___y_5009_ = v___x_5028_;
v_a_5010_ = v___y_5031_;
goto v___jp_5007_;
}
}
else
{
lean_dec_ref(v_reflectionResult_4918_);
lean_dec(v_goal_4917_);
lean_dec_ref(v_ctx_4916_);
v___y_5008_ = v___y_5013_;
v___y_5009_ = v___x_5028_;
v_a_5010_ = v___y_5029_;
goto v___jp_5007_;
}
}
}
}
v___jp_4931_:
{
lean_object* v___y_4944_; uint8_t v___y_4945_; 
lean_inc_ref(v_reflectionResult_4918_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Prover_Bitblast_0__Lean_Meta_Tactic_BVDecide_LratCert_toReflectionProof(v_cert_4932_, v_ctx_4916_, v_reflectionResult_4918_, v___y_4940_, v___y_4941_, v___y_4942_, v___y_4943_);
v___y_4944_ = _res.v0;
v___y_4945_ = _res.v1;
}
if (v___y_4945_ == 0)
{
lean_object* v_satExpr_4946_; lean_object* v___y_4947_; uint8_t v___y_4948_; 
v_satExpr_4946_ = lean_ctor_get(v_reflectionResult_4918_, 0);
lean_inc_ref(v_satExpr_4946_);
lean_dec_ref(v_reflectionResult_4918_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_SatAtBVLogical_proveFalse(v_satExpr_4946_, v___y_4944_, v___y_4933_, v___y_4934_, v___y_4935_, v___y_4936_, v___y_4937_, v___y_4938_, v___y_4939_, v___y_4940_, v___y_4941_, v___y_4942_, v___y_4943_);
v___y_4947_ = _res.v0;
v___y_4948_ = _res.v1;
}
if (v___y_4948_ == 0)
{
lean_object* v___y_4949_; uint8_t v___y_4950_; lean_object* v___x_4951_; uint8_t v_tag_4952_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__0___redArg(v_goal_4917_, v___y_4947_, v___y_4941_);
v___y_4949_ = _res.v0;
v___y_4950_ = _res.v1;
}
lean_dec(v___y_4949_);
v___x_4951_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_lratChecker___redArg___closed__0));
v_tag_4952_ = 0;
struct lean_results_1 _res = {v___x_4951_, v_tag_4952_};
return _res;
}
else
{
uint8_t v_tag_4953_; 
lean_dec(v_goal_4917_);
v_tag_4953_ = 1;
struct lean_results_1 _res = {v___y_4947_, v_tag_4953_};
return _res;
}
}
else
{
uint8_t v_tag_4954_; 
lean_dec_ref(v_reflectionResult_4918_);
lean_dec(v_goal_4917_);
v_tag_4954_ = 1;
struct lean_results_1 _res = {v___y_4944_, v_tag_4954_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_lratChecker___redArg___boxed(lean_object* v_ctx_5044_, lean_object* v_goal_5045_, lean_object* v_reflectionResult_5046_, lean_object* v_a_5047_, lean_object* v_a_5048_, lean_object* v_a_5049_, lean_object* v_a_5050_, lean_object* v_a_5051_, lean_object* v_a_5052_, lean_object* v_a_5053_, lean_object* v_a_5054_, lean_object* v_a_5055_, lean_object* v_a_5056_, lean_object* v_a_5057_, lean_object* v_a_5058_){
_start:
{
lean_object* v_res_5059_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_lratChecker___redArg(v_ctx_5044_, v_goal_5045_, v_reflectionResult_5046_, v_a_5047_, v_a_5048_, v_a_5049_, v_a_5050_, v_a_5051_, v_a_5052_, v_a_5053_, v_a_5054_, v_a_5055_, v_a_5056_, v_a_5057_);
v_res_5059_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5059_, 0, _res.v0);
}
lean_dec(v_a_5057_);
lean_dec_ref(v_a_5056_);
lean_dec(v_a_5055_);
lean_dec_ref(v_a_5054_);
lean_dec(v_a_5053_);
lean_dec_ref(v_a_5052_);
lean_dec(v_a_5051_);
lean_dec_ref(v_a_5050_);
lean_dec(v_a_5049_);
lean_dec(v_a_5048_);
lean_dec_ref(v_a_5047_);
return v_res_5059_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_lratChecker(lean_object* v_ctx_5060_, lean_object* v_goal_5061_, lean_object* v_reflectionResult_5062_, lean_object* v_x_5063_, lean_object* v_a_5064_, lean_object* v_a_5065_, lean_object* v_a_5066_, lean_object* v_a_5067_, lean_object* v_a_5068_, lean_object* v_a_5069_, lean_object* v_a_5070_, lean_object* v_a_5071_, lean_object* v_a_5072_, lean_object* v_a_5073_, lean_object* v_a_5074_){
_start:
{
return l_Lean_Meta_Tactic_BVDecide_lratChecker___redArg(v_ctx_5060_, v_goal_5061_, v_reflectionResult_5062_, v_a_5064_, v_a_5065_, v_a_5066_, v_a_5067_, v_a_5068_, v_a_5069_, v_a_5070_, v_a_5071_, v_a_5072_, v_a_5073_, v_a_5074_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_lratChecker___boxed(lean_object* v_ctx_5078_, lean_object* v_goal_5079_, lean_object* v_reflectionResult_5080_, lean_object* v_x_5081_, lean_object* v_a_5082_, lean_object* v_a_5083_, lean_object* v_a_5084_, lean_object* v_a_5085_, lean_object* v_a_5086_, lean_object* v_a_5087_, lean_object* v_a_5088_, lean_object* v_a_5089_, lean_object* v_a_5090_, lean_object* v_a_5091_, lean_object* v_a_5092_, lean_object* v_a_5093_){
_start:
{
lean_object* v_res_5094_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_lratChecker(v_ctx_5078_, v_goal_5079_, v_reflectionResult_5080_, v_x_5081_, v_a_5082_, v_a_5083_, v_a_5084_, v_a_5085_, v_a_5086_, v_a_5087_, v_a_5088_, v_a_5089_, v_a_5090_, v_a_5091_, v_a_5092_);
v_res_5094_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5094_, 0, _res.v0);
}
lean_dec(v_a_5092_);
lean_dec_ref(v_a_5091_);
lean_dec(v_a_5090_);
lean_dec_ref(v_a_5089_);
lean_dec(v_a_5088_);
lean_dec_ref(v_a_5087_);
lean_dec(v_a_5086_);
lean_dec_ref(v_a_5085_);
lean_dec(v_a_5084_);
lean_dec(v_a_5083_);
lean_dec_ref(v_a_5082_);
lean_dec(v_x_5081_);
return v_res_5094_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__0(lean_object* v_mvarId_5095_, lean_object* v_val_5096_, lean_object* v___y_5097_, lean_object* v___y_5098_, lean_object* v___y_5099_, lean_object* v___y_5100_, lean_object* v___y_5101_, lean_object* v___y_5102_, lean_object* v___y_5103_, lean_object* v___y_5104_, lean_object* v___y_5105_, lean_object* v___y_5106_, lean_object* v___y_5107_){
_start:
{
return l_Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__0___redArg(v_mvarId_5095_, v_val_5096_, v___y_5105_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__0___boxed(lean_object* v_mvarId_5111_, lean_object* v_val_5112_, lean_object* v___y_5113_, lean_object* v___y_5114_, lean_object* v___y_5115_, lean_object* v___y_5116_, lean_object* v___y_5117_, lean_object* v___y_5118_, lean_object* v___y_5119_, lean_object* v___y_5120_, lean_object* v___y_5121_, lean_object* v___y_5122_, lean_object* v___y_5123_, lean_object* v___y_5124_){
_start:
{
lean_object* v_res_5125_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__0(v_mvarId_5111_, v_val_5112_, v___y_5113_, v___y_5114_, v___y_5115_, v___y_5116_, v___y_5117_, v___y_5118_, v___y_5119_, v___y_5120_, v___y_5121_, v___y_5122_, v___y_5123_);
v_res_5125_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5125_, 0, _res.v0);
}
lean_dec(v___y_5123_);
lean_dec_ref(v___y_5122_);
lean_dec(v___y_5121_);
lean_dec_ref(v___y_5120_);
lean_dec(v___y_5119_);
lean_dec_ref(v___y_5118_);
lean_dec(v___y_5117_);
lean_dec_ref(v___y_5116_);
lean_dec(v___y_5115_);
lean_dec(v___y_5114_);
lean_dec_ref(v___y_5113_);
return v_res_5125_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__2_spec__3(lean_object* v_00_u03b1_5126_, lean_object* v_x_5127_, lean_object* v___y_5128_, lean_object* v___y_5129_, lean_object* v___y_5130_, lean_object* v___y_5131_, lean_object* v___y_5132_, lean_object* v___y_5133_, lean_object* v___y_5134_, lean_object* v___y_5135_, lean_object* v___y_5136_, lean_object* v___y_5137_, lean_object* v___y_5138_){
_start:
{
return l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__2_spec__3___redArg(v_x_5127_);
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__2_spec__3___boxed(lean_object* v_00_u03b1_5142_, lean_object* v_x_5143_, lean_object* v___y_5144_, lean_object* v___y_5145_, lean_object* v___y_5146_, lean_object* v___y_5147_, lean_object* v___y_5148_, lean_object* v___y_5149_, lean_object* v___y_5150_, lean_object* v___y_5151_, lean_object* v___y_5152_, lean_object* v___y_5153_, lean_object* v___y_5154_, lean_object* v___y_5155_){
_start:
{
lean_object* v_res_5156_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__2_spec__3(v_00_u03b1_5142_, v_x_5143_, v___y_5144_, v___y_5145_, v___y_5146_, v___y_5147_, v___y_5148_, v___y_5149_, v___y_5150_, v___y_5151_, v___y_5152_, v___y_5153_, v___y_5154_);
v_res_5156_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5156_, 0, _res.v0);
}
lean_dec(v___y_5154_);
lean_dec_ref(v___y_5153_);
lean_dec(v___y_5152_);
lean_dec_ref(v___y_5151_);
lean_dec(v___y_5150_);
lean_dec_ref(v___y_5149_);
lean_dec(v___y_5148_);
lean_dec_ref(v___y_5147_);
lean_dec(v___y_5146_);
lean_dec(v___y_5145_);
lean_dec_ref(v___y_5144_);
lean_dec_ref(v_x_5143_);
return v_res_5156_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__2_spec__2(lean_object* v_oldTraces_5157_, lean_object* v_data_5158_, lean_object* v_ref_5159_, lean_object* v_msg_5160_, lean_object* v___y_5161_, lean_object* v___y_5162_, lean_object* v___y_5163_, lean_object* v___y_5164_, lean_object* v___y_5165_, lean_object* v___y_5166_, lean_object* v___y_5167_, lean_object* v___y_5168_, lean_object* v___y_5169_, lean_object* v___y_5170_, lean_object* v___y_5171_){
_start:
{
return l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__2_spec__2___redArg(v_oldTraces_5157_, v_data_5158_, v_ref_5159_, v_msg_5160_, v___y_5168_, v___y_5169_, v___y_5170_, v___y_5171_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__2_spec__2___boxed(lean_object* v_oldTraces_5175_, lean_object* v_data_5176_, lean_object* v_ref_5177_, lean_object* v_msg_5178_, lean_object* v___y_5179_, lean_object* v___y_5180_, lean_object* v___y_5181_, lean_object* v___y_5182_, lean_object* v___y_5183_, lean_object* v___y_5184_, lean_object* v___y_5185_, lean_object* v___y_5186_, lean_object* v___y_5187_, lean_object* v___y_5188_, lean_object* v___y_5189_, lean_object* v___y_5190_){
_start:
{
lean_object* v_res_5191_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_lratChecker_spec__2_spec__2(v_oldTraces_5175_, v_data_5176_, v_ref_5177_, v_msg_5178_, v___y_5179_, v___y_5180_, v___y_5181_, v___y_5182_, v___y_5183_, v___y_5184_, v___y_5185_, v___y_5186_, v___y_5187_, v___y_5188_, v___y_5189_);
v_res_5191_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5191_, 0, _res.v0);
}
lean_dec(v___y_5189_);
lean_dec_ref(v___y_5188_);
lean_dec(v___y_5187_);
lean_dec_ref(v___y_5186_);
lean_dec(v___y_5185_);
lean_dec_ref(v___y_5184_);
lean_dec(v___y_5183_);
lean_dec_ref(v___y_5182_);
lean_dec(v___y_5181_);
lean_dec(v___y_5180_);
lean_dec_ref(v___y_5179_);
return v_res_5191_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_Prover_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_TacticContext(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Native(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_Prover_Bitblast(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_Prover_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_TacticContext(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Native(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_BVDecide_Prover_Bitblast(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_BVDecide_Prover_Basic(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_BVDecide_TacticContext(uint8_t builtin);
lean_object* initialize_Lean_Meta_Native(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_BVDecide_Prover_Bitblast(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_BVDecide_Prover_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_BVDecide_TacticContext(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Native(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_Prover_Bitblast(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_BVDecide_Prover_Bitblast(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_BVDecide_Prover_Bitblast(builtin);
}
#ifdef __cplusplus
}
#endif
