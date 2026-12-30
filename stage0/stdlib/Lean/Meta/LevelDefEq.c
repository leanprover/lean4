// Lean compiler output
// Module: Lean.Meta.LevelDefEq
// Imports: public import Lean.Util.CollectMVars public import Lean.Meta.DecLevel public import Lean.Meta.HasAssignableMVar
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
uint8_t lean_level_eq(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
uint64_t l_Lean_instHashableLevelMVarId_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqLevelMVarId_beq(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_mkLevelMVar(lean_object*);
lean_object* l_Lean_MessageData_ofLevel(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Bool_toLBool(uint8_t);
lean_object* l_Lean_Level_mvarId_x21(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_LMVarId_isReadOnly(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_LMVarId_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Level_occurs(lean_object*, lean_object*);
uint8_t l_Lean_Level_isMax(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshLevelMVar(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkLevelMax_x27(lean_object*, lean_object*);
lean_object* lean_is_level_def_eq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_decLevel_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Level_isParam(lean_object*);
uint8_t l_Lean_Level_isMVar(lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* lean_io_get_num_heartbeats();
double lean_float_of_nat(lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_toArray___redArg(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
extern lean_object* l_Lean_trace_profiler;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_append___redArg(lean_object*, lean_object*);
double lean_float_sub(double, double);
uint8_t lean_float_decLt(double, double);
extern lean_object* l_Lean_trace_profiler_useHeartbeats;
extern lean_object* l_Lean_trace_profiler_threshold;
double lean_float_div(double, double);
lean_object* lean_io_mono_nanos_now();
extern lean_object* l_Lean_maxRecDepth;
lean_object* l_Lean_Kernel_enableDiag(lean_object*, uint8_t);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Name_isPrefixOf(lean_object*, lean_object*);
uint16_t l_Lean_OptionFlags_ofOptions(lean_object*);
uint8_t l_Lean_Kernel_isDiagnosticsEnabled(lean_object*);
uint16_t lean_uint16_land(uint16_t, uint16_t);
uint8_t lean_uint16_dec_eq(uint16_t, uint16_t);
lean_object* l_Lean_Level_getLevelOffset(lean_object*);
struct lean_results_1 l_Lean_Meta_throwIsDefEqStuck___redArg();
lean_object* lean_instantiate_level_mvars(lean_object*, lean_object*);
uint8_t l_Lean_instBEqLBool_beq(uint8_t, uint8_t);
struct lean_results_1 l_Lean_Meta_hasAssignableLevelMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
lean_object* l_Lean_Level_normalize(lean_object*);
uint8_t l_Lean_Level_hasMVar(lean_object*);
uint8_t lean_level_is_equiv(lean_object*, lean_object*);
lean_object* l_Lean_Level_getOffset(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_strictOccursMax_visit(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_strictOccursMax_visit___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_strictOccursMax(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_strictOccursMax___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_mkMaxArgsDiff(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_mkMaxArgsDiff___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_panic___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__0___closed__0 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1_spec__1_spec__2_spec__5_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1_spec__1_spec__2_spec__5___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1_spec__1_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1_spec__1_spec__2___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1_spec__1_spec__2___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1_spec__1_spec__2_spec__6___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1_spec__1_spec__2_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__2___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__2___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__2___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__2___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Lean.Meta.LevelDefEq"};
static const lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__0 = (const lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__0_value;
static const lean_string_object l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 55, .m_capacity = 55, .m_length = 54, .m_data = "_private.Lean.Meta.LevelDefEq.0.Lean.Meta.solveSelfMax"};
static const lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__1 = (const lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__1_value;
static const lean_string_object l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "assertion violation: v.isMax\n  "};
static const lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__2 = (const lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__3;
static const lean_string_object l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__4 = (const lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__4_value;
static const lean_string_object l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "isLevelDefEq"};
static const lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__5 = (const lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__5_value;
static const lean_string_object l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "step"};
static const lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__6 = (const lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__6_value;
static const lean_ctor_object l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__4_value),LEAN_SCALAR_PTR_LITERAL(211, 174, 49, 251, 64, 24, 251, 1)}};
static const lean_ctor_object l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__7_value_aux_0),((lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__5_value),LEAN_SCALAR_PTR_LITERAL(198, 68, 1, 201, 101, 121, 53, 108)}};
static const lean_ctor_object l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__7_value_aux_1),((lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__6_value),LEAN_SCALAR_PTR_LITERAL(214, 1, 100, 166, 77, 133, 145, 204)}};
static const lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__7 = (const lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__7_value;
static const lean_string_object l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__8 = (const lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__8_value;
static const lean_ctor_object l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__8_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__9 = (const lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__9_value;
static lean_once_cell_t l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__10;
static const lean_string_object l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "solveSelfMax: "};
static const lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__11 = (const lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__11_value;
static lean_once_cell_t l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__12;
static const lean_string_object l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " := "};
static const lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__13 = (const lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__13_value;
static lean_once_cell_t l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__14;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1_spec__1_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1_spec__1_spec__2_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1_spec__1_spec__2_spec__6(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1_spec__1_spec__2_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1_spec__1_spec__2_spec__5_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_tryApproxSelfMax_solve___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "tryApproxSelfMax "};
static const lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_tryApproxSelfMax_solve___closed__0 = (const lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_tryApproxSelfMax_solve___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_tryApproxSelfMax_solve___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_tryApproxSelfMax_solve___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_tryApproxSelfMax_solve(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_tryApproxSelfMax_solve___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_tryApproxSelfMax(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_tryApproxSelfMax___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_tryApproxMaxMax_solve___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "tryApproxMaxMax "};
static const lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_tryApproxMaxMax_solve___closed__0 = (const lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_tryApproxMaxMax_solve___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_tryApproxMaxMax_solve___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_tryApproxMaxMax_solve___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_tryApproxMaxMax_solve(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_tryApproxMaxMax_solve___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_tryApproxMaxMax(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_tryApproxMaxMax___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_postponeIsLevelDefEq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "stuck"};
static const lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_postponeIsLevelDefEq___closed__0 = (const lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_postponeIsLevelDefEq___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_postponeIsLevelDefEq___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__4_value),LEAN_SCALAR_PTR_LITERAL(211, 174, 49, 251, 64, 24, 251, 1)}};
static const lean_ctor_object l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_postponeIsLevelDefEq___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_postponeIsLevelDefEq___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__5_value),LEAN_SCALAR_PTR_LITERAL(198, 68, 1, 201, 101, 121, 53, 108)}};
static const lean_ctor_object l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_postponeIsLevelDefEq___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_postponeIsLevelDefEq___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_postponeIsLevelDefEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(91, 131, 35, 104, 114, 254, 231, 20)}};
static const lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_postponeIsLevelDefEq___closed__1 = (const lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_postponeIsLevelDefEq___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_postponeIsLevelDefEq___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_postponeIsLevelDefEq___closed__2;
static const lean_string_object l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_postponeIsLevelDefEq___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = " =\?= "};
static const lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_postponeIsLevelDefEq___closed__3 = (const lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_postponeIsLevelDefEq___closed__3_value;
static lean_once_cell_t l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_postponeIsLevelDefEq___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_postponeIsLevelDefEq___closed__4;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_postponeIsLevelDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_postponeIsLevelDefEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_isMVarWithGreaterDepth(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_isMVarWithGreaterDepth___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solve(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solve___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateLevelMVars___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateLevelMVars___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateLevelMVars___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateLevelMVars___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__1___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__1___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__2(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__4___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_isLevelDefEqAuxImpl___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isLevelDefEqAuxImpl___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__5_spec__7(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__5_spec__7___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__5_spec__6___redArg(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__5_spec__6___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__5_spec__5_spec__6(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__5_spec__5_spec__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__5_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__5_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__5(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_isLevelDefEqAuxImpl___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_isLevelDefEqAuxImpl___closed__0;
static lean_once_cell_t l_Lean_Meta_isLevelDefEqAuxImpl___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_isLevelDefEqAuxImpl___closed__1;
static lean_once_cell_t l_Lean_Meta_isLevelDefEqAuxImpl___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_isLevelDefEqAuxImpl___closed__2;
static const lean_string_object l_Lean_Meta_isLevelDefEqAuxImpl___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "pp"};
static const lean_object* l_Lean_Meta_isLevelDefEqAuxImpl___closed__3 = (const lean_object*)&l_Lean_Meta_isLevelDefEqAuxImpl___closed__3_value;
static const lean_string_object l_Lean_Meta_isLevelDefEqAuxImpl___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "instantiateMVars"};
static const lean_object* l_Lean_Meta_isLevelDefEqAuxImpl___closed__4 = (const lean_object*)&l_Lean_Meta_isLevelDefEqAuxImpl___closed__4_value;
static const lean_ctor_object l_Lean_Meta_isLevelDefEqAuxImpl___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_isLevelDefEqAuxImpl___closed__3_value),LEAN_SCALAR_PTR_LITERAL(249, 51, 192, 169, 230, 180, 160, 93)}};
static const lean_ctor_object l_Lean_Meta_isLevelDefEqAuxImpl___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_isLevelDefEqAuxImpl___closed__5_value_aux_0),((lean_object*)&l_Lean_Meta_isLevelDefEqAuxImpl___closed__4_value),LEAN_SCALAR_PTR_LITERAL(249, 167, 243, 240, 112, 42, 66, 234)}};
static const lean_object* l_Lean_Meta_isLevelDefEqAuxImpl___closed__5 = (const lean_object*)&l_Lean_Meta_isLevelDefEqAuxImpl___closed__5_value;
static const lean_ctor_object l_Lean_Meta_isLevelDefEqAuxImpl___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__4_value),LEAN_SCALAR_PTR_LITERAL(211, 174, 49, 251, 64, 24, 251, 1)}};
static const lean_ctor_object l_Lean_Meta_isLevelDefEqAuxImpl___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_isLevelDefEqAuxImpl___closed__6_value_aux_0),((lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__5_value),LEAN_SCALAR_PTR_LITERAL(198, 68, 1, 201, 101, 121, 53, 108)}};
static const lean_object* l_Lean_Meta_isLevelDefEqAuxImpl___closed__6 = (const lean_object*)&l_Lean_Meta_isLevelDefEqAuxImpl___closed__6_value;
static lean_once_cell_t l_Lean_Meta_isLevelDefEqAuxImpl___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_isLevelDefEqAuxImpl___closed__7;
LEAN_EXPORT lean_object* lean_is_level_def_eq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isLevelDefEqAuxImpl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__5_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__5_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__4_value),LEAN_SCALAR_PTR_LITERAL(30, 196, 118, 96, 111, 225, 34, 188)}};
static const lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "LevelDefEq"};
static const lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(179, 184, 81, 18, 195, 210, 152, 110)}};
static const lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(30, 209, 144, 83, 13, 92, 153, 140)}};
static const lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 46, 128, 72, 56, 107, 184, 50)}};
static const lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__4_value),LEAN_SCALAR_PTR_LITERAL(183, 118, 41, 27, 129, 22, 6, 162)}};
static const lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(134, 140, 12, 137, 237, 91, 220, 23)}};
static const lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(55, 22, 128, 151, 69, 154, 194, 107)}};
static const lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__14_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(202, 83, 161, 161, 122, 158, 1, 20)}};
static const lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__14_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__14_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__15_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__14_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__4_value),LEAN_SCALAR_PTR_LITERAL(238, 252, 13, 249, 138, 174, 25, 171)}};
static const lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__15_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__15_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__15_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(35, 71, 113, 221, 79, 59, 169, 47)}};
static const lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__17_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value),((lean_object*)(((size_t)(1935786688) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(14, 8, 214, 23, 23, 5, 229, 17)}};
static const lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__17_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__17_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__17_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(89, 132, 61, 103, 235, 209, 75, 200)}};
static const lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(145, 197, 4, 86, 142, 168, 54, 111)}};
static const lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__22_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value),((lean_object*)(((size_t)(2) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(108, 210, 92, 10, 251, 40, 69, 139)}};
static const lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__22_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__22_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_strictOccursMax_visit(lean_object* v_lvl_1_, lean_object* v_a_2_){
_start:
{
if (lean_obj_tag(v_a_2_) == 2)
{
lean_object* v_a_3_; lean_object* v_a_4_; uint8_t v___x_5_; 
v_a_3_ = lean_ctor_get(v_a_2_, 0);
v_a_4_ = lean_ctor_get(v_a_2_, 1);
v___x_5_ = l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_strictOccursMax_visit(v_lvl_1_, v_a_3_);
if (v___x_5_ == 0)
{
v_a_2_ = v_a_4_;
goto _start;
}
else
{
return v___x_5_;
}
}
else
{
uint8_t v___x_7_; 
v___x_7_ = lean_level_eq(v_a_2_, v_lvl_1_);
if (v___x_7_ == 0)
{
uint8_t v___x_8_; 
v___x_8_ = l_Lean_Level_occurs(v_lvl_1_, v_a_2_);
return v___x_8_;
}
else
{
uint8_t v___x_9_; 
v___x_9_ = 0;
return v___x_9_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_strictOccursMax_visit___boxed(lean_object* v_lvl_10_, lean_object* v_a_11_){
_start:
{
uint8_t v_res_12_; lean_object* v_r_13_; 
v_res_12_ = l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_strictOccursMax_visit(v_lvl_10_, v_a_11_);
lean_dec(v_a_11_);
lean_dec(v_lvl_10_);
v_r_13_ = lean_box(v_res_12_);
return v_r_13_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_strictOccursMax(lean_object* v_lvl_14_, lean_object* v_x_15_){
_start:
{
if (lean_obj_tag(v_x_15_) == 2)
{
lean_object* v_a_16_; lean_object* v_a_17_; uint8_t v___x_18_; 
v_a_16_ = lean_ctor_get(v_x_15_, 0);
v_a_17_ = lean_ctor_get(v_x_15_, 1);
v___x_18_ = l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_strictOccursMax_visit(v_lvl_14_, v_a_16_);
if (v___x_18_ == 0)
{
uint8_t v___x_19_; 
v___x_19_ = l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_strictOccursMax_visit(v_lvl_14_, v_a_17_);
return v___x_19_;
}
else
{
return v___x_18_;
}
}
else
{
uint8_t v___x_20_; 
v___x_20_ = 0;
return v___x_20_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_strictOccursMax___boxed(lean_object* v_lvl_21_, lean_object* v_x_22_){
_start:
{
uint8_t v_res_23_; lean_object* v_r_24_; 
v_res_23_ = l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_strictOccursMax(v_lvl_21_, v_x_22_);
lean_dec(v_x_22_);
lean_dec(v_lvl_21_);
v_r_24_ = lean_box(v_res_23_);
return v_r_24_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_mkMaxArgsDiff(lean_object* v_mvarId_25_, lean_object* v_x_26_, lean_object* v_x_27_){
_start:
{
switch(lean_obj_tag(v_x_26_))
{
case 2:
{
lean_object* v_a_28_; lean_object* v_a_29_; lean_object* v___x_30_; 
v_a_28_ = lean_ctor_get(v_x_26_, 0);
lean_inc(v_a_28_);
v_a_29_ = lean_ctor_get(v_x_26_, 1);
lean_inc(v_a_29_);
lean_dec_ref_known(v_x_26_, 2);
v___x_30_ = l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_mkMaxArgsDiff(v_mvarId_25_, v_a_28_, v_x_27_);
v_x_26_ = v_a_29_;
v_x_27_ = v___x_30_;
goto _start;
}
case 5:
{
lean_object* v_a_32_; uint8_t v___x_33_; 
v_a_32_ = lean_ctor_get(v_x_26_, 0);
v___x_33_ = l_Lean_instBEqLevelMVarId_beq(v_a_32_, v_mvarId_25_);
if (v___x_33_ == 0)
{
lean_object* v___x_34_; 
v___x_34_ = l_Lean_mkLevelMax_x27(v_x_27_, v_x_26_);
return v___x_34_;
}
else
{
lean_dec_ref_known(v_x_26_, 1);
return v_x_27_;
}
}
default: 
{
lean_object* v___x_35_; 
v___x_35_ = l_Lean_mkLevelMax_x27(v_x_27_, v_x_26_);
return v___x_35_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_mkMaxArgsDiff___boxed(lean_object* v_mvarId_36_, lean_object* v_x_37_, lean_object* v_x_38_){
_start:
{
lean_object* v_res_39_; 
v_res_39_ = l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_mkMaxArgsDiff(v_mvarId_36_, v_x_37_, v_x_38_);
lean_dec(v_mvarId_36_);
return v_res_39_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__0(lean_object* v_msg_41_, lean_object* v___y_42_, lean_object* v___y_43_, lean_object* v___y_44_, lean_object* v___y_45_){
_start:
{
lean_object* v___f_47_; lean_object* v___x_828__overap_48_; lean_object* v___x_49_; 
v___f_47_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__0___closed__0));
v___x_828__overap_48_ = lean_panic_fn_borrowed(v___f_47_, v_msg_41_);
lean_inc(v___y_45_);
lean_inc_ref(v___y_44_);
lean_inc(v___y_43_);
lean_inc_ref(v___y_42_);
v___x_49_ = lean_apply_5(v___x_828__overap_48_, v___y_42_, v___y_43_, v___y_44_, v___y_45_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_49_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_49_);
lean_dec_ref(v___x_49_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__0___boxed(lean_object* v_msg_50_, lean_object* v___y_51_, lean_object* v___y_52_, lean_object* v___y_53_, lean_object* v___y_54_, lean_object* v___y_55_){
_start:
{
lean_object* v_res_56_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__0(v_msg_50_, v___y_51_, v___y_52_, v___y_53_, v___y_54_);
v_res_56_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_56_, 0, _res.v0);
}
lean_dec(v___y_54_);
lean_dec_ref(v___y_53_);
lean_dec(v___y_52_);
lean_dec_ref(v___y_51_);
return v_res_56_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1_spec__1_spec__2_spec__5_spec__6___redArg(lean_object* v_x_57_, lean_object* v_x_58_, lean_object* v_x_59_, lean_object* v_x_60_){
_start:
{
lean_object* v_ks_61_; lean_object* v_vs_62_; lean_object* v___x_64_; uint8_t v_isShared_65_; uint8_t v_isSharedCheck_86_; 
v_ks_61_ = lean_ctor_get(v_x_57_, 0);
v_vs_62_ = lean_ctor_get(v_x_57_, 1);
v_isSharedCheck_86_ = !lean_is_exclusive(v_x_57_);
if (v_isSharedCheck_86_ == 0)
{
v___x_64_ = v_x_57_;
v_isShared_65_ = v_isSharedCheck_86_;
goto v_resetjp_63_;
}
else
{
lean_inc(v_vs_62_);
lean_inc(v_ks_61_);
lean_dec(v_x_57_);
v___x_64_ = lean_box(0);
v_isShared_65_ = v_isSharedCheck_86_;
goto v_resetjp_63_;
}
v_resetjp_63_:
{
lean_object* v___x_66_; uint8_t v___x_67_; 
v___x_66_ = lean_array_get_size(v_ks_61_);
v___x_67_ = lean_nat_dec_lt(v_x_58_, v___x_66_);
if (v___x_67_ == 0)
{
lean_object* v___x_68_; lean_object* v___x_69_; lean_object* v___x_71_; 
lean_dec(v_x_58_);
v___x_68_ = lean_array_push(v_ks_61_, v_x_59_);
v___x_69_ = lean_array_push(v_vs_62_, v_x_60_);
if (v_isShared_65_ == 0)
{
lean_ctor_set(v___x_64_, 1, v___x_69_);
lean_ctor_set(v___x_64_, 0, v___x_68_);
v___x_71_ = v___x_64_;
goto v_reusejp_70_;
}
else
{
lean_object* v_reuseFailAlloc_72_; 
v_reuseFailAlloc_72_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_72_, 0, v___x_68_);
lean_ctor_set(v_reuseFailAlloc_72_, 1, v___x_69_);
v___x_71_ = v_reuseFailAlloc_72_;
goto v_reusejp_70_;
}
v_reusejp_70_:
{
return v___x_71_;
}
}
else
{
lean_object* v_k_x27_73_; uint8_t v___x_74_; 
v_k_x27_73_ = lean_array_fget_borrowed(v_ks_61_, v_x_58_);
v___x_74_ = l_Lean_instBEqLevelMVarId_beq(v_x_59_, v_k_x27_73_);
if (v___x_74_ == 0)
{
lean_object* v___x_76_; 
if (v_isShared_65_ == 0)
{
v___x_76_ = v___x_64_;
goto v_reusejp_75_;
}
else
{
lean_object* v_reuseFailAlloc_80_; 
v_reuseFailAlloc_80_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_80_, 0, v_ks_61_);
lean_ctor_set(v_reuseFailAlloc_80_, 1, v_vs_62_);
v___x_76_ = v_reuseFailAlloc_80_;
goto v_reusejp_75_;
}
v_reusejp_75_:
{
lean_object* v___x_77_; lean_object* v___x_78_; 
v___x_77_ = lean_unsigned_to_nat(1u);
v___x_78_ = lean_nat_add(v_x_58_, v___x_77_);
lean_dec(v_x_58_);
v_x_57_ = v___x_76_;
v_x_58_ = v___x_78_;
goto _start;
}
}
else
{
lean_object* v___x_81_; lean_object* v___x_82_; lean_object* v___x_84_; 
v___x_81_ = lean_array_fset(v_ks_61_, v_x_58_, v_x_59_);
v___x_82_ = lean_array_fset(v_vs_62_, v_x_58_, v_x_60_);
lean_dec(v_x_58_);
if (v_isShared_65_ == 0)
{
lean_ctor_set(v___x_64_, 1, v___x_82_);
lean_ctor_set(v___x_64_, 0, v___x_81_);
v___x_84_ = v___x_64_;
goto v_reusejp_83_;
}
else
{
lean_object* v_reuseFailAlloc_85_; 
v_reuseFailAlloc_85_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_85_, 0, v___x_81_);
lean_ctor_set(v_reuseFailAlloc_85_, 1, v___x_82_);
v___x_84_ = v_reuseFailAlloc_85_;
goto v_reusejp_83_;
}
v_reusejp_83_:
{
return v___x_84_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1_spec__1_spec__2_spec__5___redArg(lean_object* v_n_87_, lean_object* v_k_88_, lean_object* v_v_89_){
_start:
{
lean_object* v___x_90_; lean_object* v___x_91_; 
v___x_90_ = lean_unsigned_to_nat(0u);
v___x_91_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1_spec__1_spec__2_spec__5_spec__6___redArg(v_n_87_, v___x_90_, v_k_88_, v_v_89_);
return v___x_91_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1_spec__1_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_92_; 
v___x_92_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_92_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1_spec__1_spec__2___redArg(lean_object* v_x_93_, size_t v_x_94_, size_t v_x_95_, lean_object* v_x_96_, lean_object* v_x_97_){
_start:
{
if (lean_ptr_tag(v_x_93_) == 0)
{
lean_object* v_es_98_; size_t v___x_99_; size_t v___x_100_; lean_object* v_j_101_; lean_object* v___x_102_; uint8_t v___x_103_; 
v_es_98_ = lean_ctor_get(v_x_93_, 0);
v___x_99_ = ((size_t)31ULL);
v___x_100_ = lean_usize_land(v_x_94_, v___x_99_);
v_j_101_ = lean_usize_to_nat(v___x_100_);
v___x_102_ = lean_array_get_size(v_es_98_);
v___x_103_ = lean_nat_dec_lt(v_j_101_, v___x_102_);
if (v___x_103_ == 0)
{
lean_dec(v_j_101_);
lean_dec(v_x_97_);
lean_dec(v_x_96_);
return v_x_93_;
}
else
{
lean_object* v___x_105_; uint8_t v_isShared_106_; uint8_t v_isSharedCheck_143_; 
lean_inc_ref(v_es_98_);
v_isSharedCheck_143_ = !lean_is_exclusive(v_x_93_);
if (v_isSharedCheck_143_ == 0)
{
lean_object* v_unused_144_; 
v_unused_144_ = lean_ctor_get(v_x_93_, 0);
lean_dec(v_unused_144_);
v___x_105_ = v_x_93_;
v_isShared_106_ = v_isSharedCheck_143_;
goto v_resetjp_104_;
}
else
{
lean_dec(v_x_93_);
v___x_105_ = lean_box(0);
v_isShared_106_ = v_isSharedCheck_143_;
goto v_resetjp_104_;
}
v_resetjp_104_:
{
lean_object* v_xs_107_; lean_object* v_v_108_; lean_object* v___x_109_; lean_object* v_xs_x27_110_; lean_object* v___y_112_; 
v_xs_107_ = lean_ensure_exclusive_array(v_es_98_);
v_v_108_ = lean_array_fget_borrowed(v_xs_107_, v_j_101_);
v___x_109_ = lean_box(0);
v_xs_x27_110_ = lean_array_fset_exclusive_no_dec(v_xs_107_, v_j_101_, v___x_109_);
switch(lean_obj_tag(v_v_108_))
{
case 0:
{
lean_object* v_key_117_; lean_object* v_val_118_; lean_object* v___x_120_; uint8_t v_isShared_121_; uint8_t v_isSharedCheck_128_; 
v_key_117_ = lean_ctor_get(v_v_108_, 0);
v_val_118_ = lean_ctor_get(v_v_108_, 1);
v_isSharedCheck_128_ = !lean_is_exclusive(v_v_108_);
if (v_isSharedCheck_128_ == 0)
{
v___x_120_ = v_v_108_;
v_isShared_121_ = v_isSharedCheck_128_;
goto v_resetjp_119_;
}
else
{
lean_inc(v_val_118_);
lean_inc(v_key_117_);
lean_dec(v_v_108_);
v___x_120_ = lean_box(0);
v_isShared_121_ = v_isSharedCheck_128_;
goto v_resetjp_119_;
}
v_resetjp_119_:
{
uint8_t v___x_122_; 
v___x_122_ = l_Lean_instBEqLevelMVarId_beq(v_x_96_, v_key_117_);
if (v___x_122_ == 0)
{
lean_object* v___x_123_; lean_object* v___x_124_; 
lean_del_object(v___x_120_);
v___x_123_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_117_, v_val_118_, v_x_96_, v_x_97_);
v___x_124_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_124_, 0, v___x_123_);
v___y_112_ = v___x_124_;
goto v___jp_111_;
}
else
{
lean_object* v___x_126_; 
lean_dec(v_val_118_);
lean_dec(v_key_117_);
if (v_isShared_121_ == 0)
{
lean_ctor_set(v___x_120_, 1, v_x_97_);
lean_ctor_set(v___x_120_, 0, v_x_96_);
v___x_126_ = v___x_120_;
goto v_reusejp_125_;
}
else
{
lean_object* v_reuseFailAlloc_127_; 
v_reuseFailAlloc_127_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_127_, 0, v_x_96_);
lean_ctor_set(v_reuseFailAlloc_127_, 1, v_x_97_);
v___x_126_ = v_reuseFailAlloc_127_;
goto v_reusejp_125_;
}
v_reusejp_125_:
{
v___y_112_ = v___x_126_;
goto v___jp_111_;
}
}
}
}
case 1:
{
lean_object* v_node_129_; lean_object* v___x_131_; uint8_t v_isShared_132_; uint8_t v_isSharedCheck_141_; 
v_node_129_ = lean_ctor_get(v_v_108_, 0);
v_isSharedCheck_141_ = !lean_is_exclusive(v_v_108_);
if (v_isSharedCheck_141_ == 0)
{
v___x_131_ = v_v_108_;
v_isShared_132_ = v_isSharedCheck_141_;
goto v_resetjp_130_;
}
else
{
lean_inc(v_node_129_);
lean_dec(v_v_108_);
v___x_131_ = lean_box(0);
v_isShared_132_ = v_isSharedCheck_141_;
goto v_resetjp_130_;
}
v_resetjp_130_:
{
size_t v___x_133_; size_t v___x_134_; size_t v___x_135_; size_t v___x_136_; lean_object* v___x_137_; lean_object* v___x_139_; 
v___x_133_ = ((size_t)5ULL);
v___x_134_ = lean_usize_shift_right(v_x_94_, v___x_133_);
v___x_135_ = ((size_t)1ULL);
v___x_136_ = lean_usize_add(v_x_95_, v___x_135_);
v___x_137_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1_spec__1_spec__2___redArg(v_node_129_, v___x_134_, v___x_136_, v_x_96_, v_x_97_);
if (v_isShared_132_ == 0)
{
lean_ctor_set(v___x_131_, 0, v___x_137_);
v___x_139_ = v___x_131_;
goto v_reusejp_138_;
}
else
{
lean_object* v_reuseFailAlloc_140_; 
v_reuseFailAlloc_140_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_140_, 0, v___x_137_);
v___x_139_ = v_reuseFailAlloc_140_;
goto v_reusejp_138_;
}
v_reusejp_138_:
{
v___y_112_ = v___x_139_;
goto v___jp_111_;
}
}
}
case 2:
{
lean_object* v___x_142_; 
v___x_142_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_142_, 0, v_x_96_);
lean_ctor_set(v___x_142_, 1, v_x_97_);
v___y_112_ = v___x_142_;
goto v___jp_111_;
}
default: LEAN_UNREACHABLE();
}
v___jp_111_:
{
lean_object* v___x_113_; lean_object* v___x_115_; 
v___x_113_ = lean_array_fset(v_xs_x27_110_, v_j_101_, v___y_112_);
lean_dec(v_j_101_);
if (v_isShared_106_ == 0)
{
lean_ctor_set(v___x_105_, 0, v___x_113_);
v___x_115_ = v___x_105_;
goto v_reusejp_114_;
}
else
{
lean_object* v_reuseFailAlloc_116_; 
v_reuseFailAlloc_116_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_116_, 0, v___x_113_);
v___x_115_ = v_reuseFailAlloc_116_;
goto v_reusejp_114_;
}
v_reusejp_114_:
{
return v___x_115_;
}
}
}
}
}
else
{
lean_object* v_ks_145_; lean_object* v_vs_146_; lean_object* v___x_148_; uint8_t v_isShared_149_; uint8_t v_isSharedCheck_164_; 
v_ks_145_ = lean_ctor_get(v_x_93_, 0);
v_vs_146_ = lean_ctor_get(v_x_93_, 1);
v_isSharedCheck_164_ = !lean_is_exclusive(v_x_93_);
if (v_isSharedCheck_164_ == 0)
{
v___x_148_ = v_x_93_;
v_isShared_149_ = v_isSharedCheck_164_;
goto v_resetjp_147_;
}
else
{
lean_inc(v_vs_146_);
lean_inc(v_ks_145_);
lean_dec(v_x_93_);
v___x_148_ = lean_box(0);
v_isShared_149_ = v_isSharedCheck_164_;
goto v_resetjp_147_;
}
v_resetjp_147_:
{
lean_object* v___x_151_; 
if (v_isShared_149_ == 0)
{
v___x_151_ = v___x_148_;
goto v_reusejp_150_;
}
else
{
lean_object* v_reuseFailAlloc_163_; 
v_reuseFailAlloc_163_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_163_, 0, v_ks_145_);
lean_ctor_set(v_reuseFailAlloc_163_, 1, v_vs_146_);
v___x_151_ = v_reuseFailAlloc_163_;
goto v_reusejp_150_;
}
v_reusejp_150_:
{
lean_object* v_newNode_152_; size_t v___x_153_; uint8_t v___x_154_; 
v_newNode_152_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1_spec__1_spec__2_spec__5___redArg(v___x_151_, v_x_96_, v_x_97_);
v___x_153_ = ((size_t)7ULL);
v___x_154_ = lean_usize_dec_le(v___x_153_, v_x_95_);
if (v___x_154_ == 0)
{
lean_object* v___x_155_; lean_object* v___x_156_; uint8_t v___x_157_; 
v___x_155_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_152_);
v___x_156_ = lean_unsigned_to_nat(4u);
v___x_157_ = lean_nat_dec_lt(v___x_155_, v___x_156_);
lean_dec(v___x_155_);
if (v___x_157_ == 0)
{
lean_object* v_ks_158_; lean_object* v_vs_159_; lean_object* v___x_160_; lean_object* v___x_161_; lean_object* v___x_162_; 
v_ks_158_ = lean_ctor_get(v_newNode_152_, 0);
lean_inc_ref(v_ks_158_);
v_vs_159_ = lean_ctor_get(v_newNode_152_, 1);
lean_inc_ref(v_vs_159_);
lean_dec_ref(v_newNode_152_);
v___x_160_ = lean_unsigned_to_nat(0u);
v___x_161_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1_spec__1_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1_spec__1_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1_spec__1_spec__2___redArg___closed__0);
v___x_162_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1_spec__1_spec__2_spec__6___redArg(v_x_95_, v_ks_158_, v_vs_159_, v___x_160_, v___x_161_);
lean_dec_ref(v_vs_159_);
lean_dec_ref(v_ks_158_);
return v___x_162_;
}
else
{
return v_newNode_152_;
}
}
else
{
return v_newNode_152_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1_spec__1_spec__2_spec__6___redArg(size_t v_depth_165_, lean_object* v_keys_166_, lean_object* v_vals_167_, lean_object* v_i_168_, lean_object* v_entries_169_){
_start:
{
lean_object* v___x_170_; uint8_t v___x_171_; 
v___x_170_ = lean_array_get_size(v_keys_166_);
v___x_171_ = lean_nat_dec_lt(v_i_168_, v___x_170_);
if (v___x_171_ == 0)
{
lean_dec(v_i_168_);
return v_entries_169_;
}
else
{
lean_object* v_k_172_; lean_object* v_v_173_; uint64_t v___x_174_; size_t v_h_175_; size_t v___x_176_; lean_object* v___x_177_; size_t v___x_178_; size_t v___x_179_; size_t v___x_180_; size_t v_h_181_; lean_object* v___x_182_; lean_object* v___x_183_; 
v_k_172_ = lean_array_fget_borrowed(v_keys_166_, v_i_168_);
v_v_173_ = lean_array_fget_borrowed(v_vals_167_, v_i_168_);
v___x_174_ = l_Lean_instHashableLevelMVarId_hash(v_k_172_);
v_h_175_ = lean_uint64_to_usize(v___x_174_);
v___x_176_ = ((size_t)5ULL);
v___x_177_ = lean_unsigned_to_nat(1u);
v___x_178_ = ((size_t)1ULL);
v___x_179_ = lean_usize_sub(v_depth_165_, v___x_178_);
v___x_180_ = lean_usize_mul(v___x_176_, v___x_179_);
v_h_181_ = lean_usize_shift_right(v_h_175_, v___x_180_);
v___x_182_ = lean_nat_add(v_i_168_, v___x_177_);
lean_dec(v_i_168_);
lean_inc(v_v_173_);
lean_inc(v_k_172_);
v___x_183_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1_spec__1_spec__2___redArg(v_entries_169_, v_h_181_, v_depth_165_, v_k_172_, v_v_173_);
v_i_168_ = v___x_182_;
v_entries_169_ = v___x_183_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1_spec__1_spec__2_spec__6___redArg___boxed(lean_object* v_depth_185_, lean_object* v_keys_186_, lean_object* v_vals_187_, lean_object* v_i_188_, lean_object* v_entries_189_){
_start:
{
size_t v_depth_boxed_190_; lean_object* v_res_191_; 
v_depth_boxed_190_ = lean_unbox_usize(v_depth_185_);
lean_dec(v_depth_185_);
v_res_191_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1_spec__1_spec__2_spec__6___redArg(v_depth_boxed_190_, v_keys_186_, v_vals_187_, v_i_188_, v_entries_189_);
lean_dec_ref(v_vals_187_);
lean_dec_ref(v_keys_186_);
return v_res_191_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1_spec__1_spec__2___redArg___boxed(lean_object* v_x_192_, lean_object* v_x_193_, lean_object* v_x_194_, lean_object* v_x_195_, lean_object* v_x_196_){
_start:
{
size_t v_x_2306__boxed_197_; size_t v_x_2307__boxed_198_; lean_object* v_res_199_; 
v_x_2306__boxed_197_ = lean_unbox_usize(v_x_193_);
lean_dec(v_x_193_);
v_x_2307__boxed_198_ = lean_unbox_usize(v_x_194_);
lean_dec(v_x_194_);
v_res_199_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1_spec__1_spec__2___redArg(v_x_192_, v_x_2306__boxed_197_, v_x_2307__boxed_198_, v_x_195_, v_x_196_);
return v_res_199_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1_spec__1___redArg(lean_object* v_x_200_, lean_object* v_x_201_, lean_object* v_x_202_){
_start:
{
uint64_t v___x_203_; size_t v___x_204_; size_t v___x_205_; lean_object* v___x_206_; 
v___x_203_ = l_Lean_instHashableLevelMVarId_hash(v_x_201_);
v___x_204_ = lean_uint64_to_usize(v___x_203_);
v___x_205_ = ((size_t)1ULL);
v___x_206_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1_spec__1_spec__2___redArg(v_x_200_, v___x_204_, v___x_205_, v_x_201_, v_x_202_);
return v___x_206_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1___redArg(lean_object* v_mvarId_207_, lean_object* v_val_208_, lean_object* v___y_209_){
_start:
{
lean_object* v___x_211_; lean_object* v_mctx_212_; lean_object* v_cache_213_; lean_object* v_zetaDeltaFVarIds_214_; lean_object* v_postponed_215_; lean_object* v_diag_216_; lean_object* v___x_218_; uint8_t v_isShared_219_; uint8_t v_isSharedCheck_245_; 
v___x_211_ = lean_st_ref_take(v___y_209_);
v_mctx_212_ = lean_ctor_get(v___x_211_, 0);
v_cache_213_ = lean_ctor_get(v___x_211_, 1);
v_zetaDeltaFVarIds_214_ = lean_ctor_get(v___x_211_, 2);
v_postponed_215_ = lean_ctor_get(v___x_211_, 3);
v_diag_216_ = lean_ctor_get(v___x_211_, 4);
v_isSharedCheck_245_ = !lean_is_exclusive(v___x_211_);
if (v_isSharedCheck_245_ == 0)
{
v___x_218_ = v___x_211_;
v_isShared_219_ = v_isSharedCheck_245_;
goto v_resetjp_217_;
}
else
{
lean_inc(v_diag_216_);
lean_inc(v_postponed_215_);
lean_inc(v_zetaDeltaFVarIds_214_);
lean_inc(v_cache_213_);
lean_inc(v_mctx_212_);
lean_dec(v___x_211_);
v___x_218_ = lean_box(0);
v_isShared_219_ = v_isSharedCheck_245_;
goto v_resetjp_217_;
}
v_resetjp_217_:
{
lean_object* v_depth_220_; lean_object* v_levelAssignDepth_221_; lean_object* v_lmvarCounter_222_; lean_object* v_mvarCounter_223_; lean_object* v_lDecls_224_; lean_object* v_decls_225_; lean_object* v_userNames_226_; lean_object* v_lAssignment_227_; lean_object* v_eAssignment_228_; lean_object* v_dAssignment_229_; lean_object* v_instanceTypedMVars_230_; lean_object* v___x_232_; uint8_t v_isShared_233_; uint8_t v_isSharedCheck_244_; 
v_depth_220_ = lean_ctor_get(v_mctx_212_, 0);
v_levelAssignDepth_221_ = lean_ctor_get(v_mctx_212_, 1);
v_lmvarCounter_222_ = lean_ctor_get(v_mctx_212_, 2);
v_mvarCounter_223_ = lean_ctor_get(v_mctx_212_, 3);
v_lDecls_224_ = lean_ctor_get(v_mctx_212_, 4);
v_decls_225_ = lean_ctor_get(v_mctx_212_, 5);
v_userNames_226_ = lean_ctor_get(v_mctx_212_, 6);
v_lAssignment_227_ = lean_ctor_get(v_mctx_212_, 7);
v_eAssignment_228_ = lean_ctor_get(v_mctx_212_, 8);
v_dAssignment_229_ = lean_ctor_get(v_mctx_212_, 9);
v_instanceTypedMVars_230_ = lean_ctor_get(v_mctx_212_, 10);
v_isSharedCheck_244_ = !lean_is_exclusive(v_mctx_212_);
if (v_isSharedCheck_244_ == 0)
{
v___x_232_ = v_mctx_212_;
v_isShared_233_ = v_isSharedCheck_244_;
goto v_resetjp_231_;
}
else
{
lean_inc(v_instanceTypedMVars_230_);
lean_inc(v_dAssignment_229_);
lean_inc(v_eAssignment_228_);
lean_inc(v_lAssignment_227_);
lean_inc(v_userNames_226_);
lean_inc(v_decls_225_);
lean_inc(v_lDecls_224_);
lean_inc(v_mvarCounter_223_);
lean_inc(v_lmvarCounter_222_);
lean_inc(v_levelAssignDepth_221_);
lean_inc(v_depth_220_);
lean_dec(v_mctx_212_);
v___x_232_ = lean_box(0);
v_isShared_233_ = v_isSharedCheck_244_;
goto v_resetjp_231_;
}
v_resetjp_231_:
{
lean_object* v___x_234_; lean_object* v___x_235_; lean_object* v___x_237_; 
v___x_234_ = lean_box(0);
v___x_235_ = l_Lean_PersistentHashMap_insert___at___00Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1_spec__1___redArg(v_lAssignment_227_, v_mvarId_207_, v_val_208_);
if (v_isShared_233_ == 0)
{
lean_ctor_set(v___x_232_, 7, v___x_235_);
v___x_237_ = v___x_232_;
goto v_reusejp_236_;
}
else
{
lean_object* v_reuseFailAlloc_243_; 
v_reuseFailAlloc_243_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_243_, 0, v_depth_220_);
lean_ctor_set(v_reuseFailAlloc_243_, 1, v_levelAssignDepth_221_);
lean_ctor_set(v_reuseFailAlloc_243_, 2, v_lmvarCounter_222_);
lean_ctor_set(v_reuseFailAlloc_243_, 3, v_mvarCounter_223_);
lean_ctor_set(v_reuseFailAlloc_243_, 4, v_lDecls_224_);
lean_ctor_set(v_reuseFailAlloc_243_, 5, v_decls_225_);
lean_ctor_set(v_reuseFailAlloc_243_, 6, v_userNames_226_);
lean_ctor_set(v_reuseFailAlloc_243_, 7, v___x_235_);
lean_ctor_set(v_reuseFailAlloc_243_, 8, v_eAssignment_228_);
lean_ctor_set(v_reuseFailAlloc_243_, 9, v_dAssignment_229_);
lean_ctor_set(v_reuseFailAlloc_243_, 10, v_instanceTypedMVars_230_);
v___x_237_ = v_reuseFailAlloc_243_;
goto v_reusejp_236_;
}
v_reusejp_236_:
{
lean_object* v___x_239_; 
if (v_isShared_219_ == 0)
{
lean_ctor_set(v___x_218_, 0, v___x_237_);
v___x_239_ = v___x_218_;
goto v_reusejp_238_;
}
else
{
lean_object* v_reuseFailAlloc_242_; 
v_reuseFailAlloc_242_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_242_, 0, v___x_237_);
lean_ctor_set(v_reuseFailAlloc_242_, 1, v_cache_213_);
lean_ctor_set(v_reuseFailAlloc_242_, 2, v_zetaDeltaFVarIds_214_);
lean_ctor_set(v_reuseFailAlloc_242_, 3, v_postponed_215_);
lean_ctor_set(v_reuseFailAlloc_242_, 4, v_diag_216_);
v___x_239_ = v_reuseFailAlloc_242_;
goto v_reusejp_238_;
}
v_reusejp_238_:
{
lean_object* v___x_240_; uint8_t v_tag_241_; 
v___x_240_ = lean_st_ref_put(v___y_209_, v___x_239_);
v_tag_241_ = 0;
struct lean_results_1 _res = {v___x_234_, v_tag_241_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1___redArg___boxed(lean_object* v_mvarId_246_, lean_object* v_val_247_, lean_object* v___y_248_, lean_object* v___y_249_){
_start:
{
lean_object* v_res_250_; 
{
struct lean_results_1 _res = l_Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1___redArg(v_mvarId_246_, v_val_247_, v___y_248_);
v_res_250_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_250_, 0, _res.v0);
}
lean_dec(v___y_248_);
return v_res_250_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__2_spec__3(lean_object* v_msgData_251_, lean_object* v___y_252_, lean_object* v___y_253_, lean_object* v___y_254_, lean_object* v___y_255_){
_start:
{
lean_object* v___x_257_; lean_object* v_env_258_; uint8_t v___x_259_; lean_object* v_env_260_; lean_object* v___x_261_; lean_object* v_toCold_262_; lean_object* v_mctx_263_; lean_object* v_lctx_264_; lean_object* v_options_265_; lean_object* v___x_266_; lean_object* v___x_267_; uint8_t v_tag_268_; 
v___x_257_ = lean_st_ref_get(v___y_255_);
v_env_258_ = lean_ctor_get(v___x_257_, 0);
lean_inc_ref(v_env_258_);
lean_dec(v___x_257_);
v___x_259_ = 0;
v_env_260_ = l_Lean_Environment_setRecordingDeps(v_env_258_, v___x_259_);
v___x_261_ = lean_st_ref_get(v___y_253_);
v_toCold_262_ = lean_ctor_get(v___y_254_, 0);
v_mctx_263_ = lean_ctor_get(v___x_261_, 0);
lean_inc_ref(v_mctx_263_);
lean_dec(v___x_261_);
v_lctx_264_ = lean_ctor_get(v___y_252_, 2);
v_options_265_ = lean_ctor_get(v_toCold_262_, 2);
lean_inc_ref(v_options_265_);
lean_inc_ref(v_lctx_264_);
v___x_266_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_266_, 0, v_env_260_);
lean_ctor_set(v___x_266_, 1, v_mctx_263_);
lean_ctor_set(v___x_266_, 2, v_lctx_264_);
lean_ctor_set(v___x_266_, 3, v_options_265_);
v___x_267_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_267_, 0, v___x_266_);
lean_ctor_set(v___x_267_, 1, v_msgData_251_);
v_tag_268_ = 0;
struct lean_results_1 _res = {v___x_267_, v_tag_268_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__2_spec__3___boxed(lean_object* v_msgData_269_, lean_object* v___y_270_, lean_object* v___y_271_, lean_object* v___y_272_, lean_object* v___y_273_, lean_object* v___y_274_){
_start:
{
lean_object* v_res_275_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__2_spec__3(v_msgData_269_, v___y_270_, v___y_271_, v___y_272_, v___y_273_);
v_res_275_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_275_, 0, _res.v0);
}
lean_dec(v___y_273_);
lean_dec_ref(v___y_272_);
lean_dec(v___y_271_);
lean_dec_ref(v___y_270_);
return v_res_275_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__2(lean_object* v_cls_279_, lean_object* v_msg_280_, lean_object* v___y_281_, lean_object* v___y_282_, lean_object* v___y_283_, lean_object* v___y_284_){
_start:
{
lean_object* v_ref_286_; lean_object* v___y_287_; uint8_t v___y_288_; lean_object* v___x_289_; lean_object* v_traceState_290_; lean_object* v_env_291_; lean_object* v_nextMacroScope_292_; lean_object* v_ngen_293_; lean_object* v_auxDeclNGen_294_; lean_object* v_cache_295_; lean_object* v_recordedDeps_296_; lean_object* v_messages_297_; lean_object* v_infoState_298_; lean_object* v_snapshotTasks_299_; lean_object* v___x_301_; uint8_t v_isShared_302_; uint8_t v_isSharedCheck_327_; 
v_ref_286_ = lean_ctor_get(v___y_283_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__2_spec__3(v_msg_280_, v___y_281_, v___y_282_, v___y_283_, v___y_284_);
v___y_287_ = _res.v0;
v___y_288_ = _res.v1;
}
v___x_289_ = lean_st_ref_take(v___y_284_);
v_traceState_290_ = lean_ctor_get(v___x_289_, 4);
v_env_291_ = lean_ctor_get(v___x_289_, 0);
v_nextMacroScope_292_ = lean_ctor_get(v___x_289_, 1);
v_ngen_293_ = lean_ctor_get(v___x_289_, 2);
v_auxDeclNGen_294_ = lean_ctor_get(v___x_289_, 3);
v_cache_295_ = lean_ctor_get(v___x_289_, 5);
v_recordedDeps_296_ = lean_ctor_get(v___x_289_, 6);
v_messages_297_ = lean_ctor_get(v___x_289_, 7);
v_infoState_298_ = lean_ctor_get(v___x_289_, 8);
v_snapshotTasks_299_ = lean_ctor_get(v___x_289_, 9);
v_isSharedCheck_327_ = !lean_is_exclusive(v___x_289_);
if (v_isSharedCheck_327_ == 0)
{
v___x_301_ = v___x_289_;
v_isShared_302_ = v_isSharedCheck_327_;
goto v_resetjp_300_;
}
else
{
lean_inc(v_snapshotTasks_299_);
lean_inc(v_infoState_298_);
lean_inc(v_messages_297_);
lean_inc(v_recordedDeps_296_);
lean_inc(v_cache_295_);
lean_inc(v_traceState_290_);
lean_inc(v_auxDeclNGen_294_);
lean_inc(v_ngen_293_);
lean_inc(v_nextMacroScope_292_);
lean_inc(v_env_291_);
lean_dec(v___x_289_);
v___x_301_ = lean_box(0);
v_isShared_302_ = v_isSharedCheck_327_;
goto v_resetjp_300_;
}
v_resetjp_300_:
{
uint64_t v_tid_303_; lean_object* v_traces_304_; lean_object* v___x_306_; uint8_t v_isShared_307_; uint8_t v_isSharedCheck_326_; 
v_tid_303_ = lean_ctor_get_uint64(v_traceState_290_, sizeof(void*)*1);
v_traces_304_ = lean_ctor_get(v_traceState_290_, 0);
v_isSharedCheck_326_ = !lean_is_exclusive(v_traceState_290_);
if (v_isSharedCheck_326_ == 0)
{
v___x_306_ = v_traceState_290_;
v_isShared_307_ = v_isSharedCheck_326_;
goto v_resetjp_305_;
}
else
{
lean_inc(v_traces_304_);
lean_dec(v_traceState_290_);
v___x_306_ = lean_box(0);
v_isShared_307_ = v_isSharedCheck_326_;
goto v_resetjp_305_;
}
v_resetjp_305_:
{
lean_object* v___x_308_; lean_object* v___x_309_; double v___x_310_; uint8_t v___x_311_; lean_object* v___x_312_; lean_object* v___x_313_; lean_object* v___x_314_; lean_object* v___x_315_; lean_object* v___x_316_; lean_object* v___x_317_; lean_object* v___x_319_; 
v___x_308_ = lean_box(0);
v___x_309_ = lean_box(0);
v___x_310_ = lean_float_of_bits(0ULL);
v___x_311_ = 0;
v___x_312_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__2___closed__0));
v___x_313_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_313_, 0, v_cls_279_);
lean_ctor_set(v___x_313_, 1, v___x_309_);
lean_ctor_set(v___x_313_, 2, v___x_312_);
lean_ctor_set_float(v___x_313_, sizeof(void*)*3, v___x_310_);
lean_ctor_set_float(v___x_313_, sizeof(void*)*3 + 8, v___x_310_);
lean_ctor_set_uint8(v___x_313_, sizeof(void*)*3 + 16, v___x_311_);
v___x_314_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__2___closed__1));
v___x_315_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_315_, 0, v___x_313_);
lean_ctor_set(v___x_315_, 1, v___y_287_);
lean_ctor_set(v___x_315_, 2, v___x_314_);
lean_inc(v_ref_286_);
v___x_316_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_316_, 0, v_ref_286_);
lean_ctor_set(v___x_316_, 1, v___x_315_);
v___x_317_ = l_Lean_PersistentArray_push___redArg(v_traces_304_, v___x_316_);
if (v_isShared_307_ == 0)
{
lean_ctor_set(v___x_306_, 0, v___x_317_);
v___x_319_ = v___x_306_;
goto v_reusejp_318_;
}
else
{
lean_object* v_reuseFailAlloc_325_; 
v_reuseFailAlloc_325_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_325_, 0, v___x_317_);
lean_ctor_set_uint64(v_reuseFailAlloc_325_, sizeof(void*)*1, v_tid_303_);
v___x_319_ = v_reuseFailAlloc_325_;
goto v_reusejp_318_;
}
v_reusejp_318_:
{
lean_object* v___x_321_; 
if (v_isShared_302_ == 0)
{
lean_ctor_set(v___x_301_, 4, v___x_319_);
v___x_321_ = v___x_301_;
goto v_reusejp_320_;
}
else
{
lean_object* v_reuseFailAlloc_324_; 
v_reuseFailAlloc_324_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_324_, 0, v_env_291_);
lean_ctor_set(v_reuseFailAlloc_324_, 1, v_nextMacroScope_292_);
lean_ctor_set(v_reuseFailAlloc_324_, 2, v_ngen_293_);
lean_ctor_set(v_reuseFailAlloc_324_, 3, v_auxDeclNGen_294_);
lean_ctor_set(v_reuseFailAlloc_324_, 4, v___x_319_);
lean_ctor_set(v_reuseFailAlloc_324_, 5, v_cache_295_);
lean_ctor_set(v_reuseFailAlloc_324_, 6, v_recordedDeps_296_);
lean_ctor_set(v_reuseFailAlloc_324_, 7, v_messages_297_);
lean_ctor_set(v_reuseFailAlloc_324_, 8, v_infoState_298_);
lean_ctor_set(v_reuseFailAlloc_324_, 9, v_snapshotTasks_299_);
v___x_321_ = v_reuseFailAlloc_324_;
goto v_reusejp_320_;
}
v_reusejp_320_:
{
lean_object* v___x_322_; uint8_t v_tag_323_; 
v___x_322_ = lean_st_ref_put(v___y_284_, v___x_321_);
v_tag_323_ = 0;
struct lean_results_1 _res = {v___x_308_, v_tag_323_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__2___boxed(lean_object* v_cls_328_, lean_object* v_msg_329_, lean_object* v___y_330_, lean_object* v___y_331_, lean_object* v___y_332_, lean_object* v___y_333_, lean_object* v___y_334_){
_start:
{
lean_object* v_res_335_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__2(v_cls_328_, v_msg_329_, v___y_330_, v___y_331_, v___y_332_, v___y_333_);
v_res_335_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_335_, 0, _res.v0);
}
lean_dec(v___y_333_);
lean_dec_ref(v___y_332_);
lean_dec(v___y_331_);
lean_dec_ref(v___y_330_);
return v_res_335_;
}
}
static lean_object* _init_l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__3(void){
_start:
{
lean_object* v___x_339_; lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_342_; lean_object* v___x_343_; lean_object* v___x_344_; 
v___x_339_ = ((lean_object*)(l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__2));
v___x_340_ = lean_unsigned_to_nat(2u);
v___x_341_ = lean_unsigned_to_nat(39u);
v___x_342_ = ((lean_object*)(l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__1));
v___x_343_ = ((lean_object*)(l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__0));
v___x_344_ = l_mkPanicMessageWithDecl(v___x_343_, v___x_342_, v___x_341_, v___x_340_, v___x_339_);
return v___x_344_;
}
}
static lean_object* _init_l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__10(void){
_start:
{
lean_object* v___x_355_; lean_object* v___x_356_; lean_object* v___x_357_; 
v___x_355_ = ((lean_object*)(l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__7));
v___x_356_ = ((lean_object*)(l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__9));
v___x_357_ = l_Lean_Name_append(v___x_356_, v___x_355_);
return v___x_357_;
}
}
static lean_object* _init_l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__12(void){
_start:
{
lean_object* v___x_359_; lean_object* v___x_360_; 
v___x_359_ = ((lean_object*)(l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__11));
v___x_360_ = l_Lean_stringToMessageData(v___x_359_);
return v___x_360_;
}
}
static lean_object* _init_l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__14(void){
_start:
{
lean_object* v___x_362_; lean_object* v___x_363_; 
v___x_362_ = ((lean_object*)(l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__13));
v___x_363_ = l_Lean_stringToMessageData(v___x_362_);
return v___x_363_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax(lean_object* v_mvarId_364_, lean_object* v_v_365_, lean_object* v_a_366_, lean_object* v_a_367_, lean_object* v_a_368_, lean_object* v_a_369_){
_start:
{
uint8_t v___x_371_; 
v___x_371_ = l_Lean_Level_isMax(v_v_365_);
if (v___x_371_ == 0)
{
lean_object* v___x_372_; 
lean_dec(v_v_365_);
lean_dec(v_mvarId_364_);
v___x_372_ = lean_obj_once(&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__3, &l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__3_once, _init_l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__3);
return l_panic___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__0(v___x_372_, v_a_366_, v_a_367_, v_a_368_, v_a_369_);
}
else
{
lean_object* v___y_375_; uint8_t v___y_376_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshLevelMVar(v_a_366_, v_a_367_, v_a_368_, v_a_369_);
v___y_375_ = _res.v0;
v___y_376_ = _res.v1;
}
if (v___y_376_ == 0)
{
lean_object* v_toCold_377_; lean_object* v_options_378_; lean_object* v_inheritedTraceOptions_379_; uint8_t v_hasTrace_380_; lean_object* v___x_381_; 
v_toCold_377_ = lean_ctor_get(v_a_368_, 0);
v_options_378_ = lean_ctor_get(v_toCold_377_, 2);
v_inheritedTraceOptions_379_ = lean_ctor_get(v_toCold_377_, 11);
v_hasTrace_380_ = lean_ctor_get_uint8(v_options_378_, sizeof(void*)*1);
v___x_381_ = l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_mkMaxArgsDiff(v_mvarId_364_, v_v_365_, v___y_375_);
if (v_hasTrace_380_ == 0)
{
return l_Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1___redArg(v_mvarId_364_, v___x_381_, v_a_367_);
}
else
{
lean_object* v___x_384_; lean_object* v___x_385_; uint8_t v___x_386_; 
v___x_384_ = ((lean_object*)(l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__7));
v___x_385_ = lean_obj_once(&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__10, &l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__10_once, _init_l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__10);
v___x_386_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_379_, v_options_378_, v___x_385_);
if (v___x_386_ == 0)
{
return l_Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1___redArg(v_mvarId_364_, v___x_381_, v_a_367_);
}
else
{
lean_object* v___x_389_; lean_object* v___x_390_; lean_object* v___x_391_; lean_object* v___x_392_; lean_object* v___x_393_; lean_object* v___x_394_; lean_object* v___x_395_; lean_object* v___x_396_; lean_object* v___y_397_; uint8_t v___y_398_; 
v___x_389_ = lean_obj_once(&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__12, &l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__12_once, _init_l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__12);
lean_inc(v_mvarId_364_);
v___x_390_ = l_Lean_mkLevelMVar(v_mvarId_364_);
v___x_391_ = l_Lean_MessageData_ofLevel(v___x_390_);
v___x_392_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_392_, 0, v___x_389_);
lean_ctor_set(v___x_392_, 1, v___x_391_);
v___x_393_ = lean_obj_once(&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__14, &l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__14_once, _init_l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__14);
v___x_394_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_394_, 0, v___x_392_);
lean_ctor_set(v___x_394_, 1, v___x_393_);
lean_inc(v___x_381_);
v___x_395_ = l_Lean_MessageData_ofLevel(v___x_381_);
v___x_396_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_396_, 0, v___x_394_);
lean_ctor_set(v___x_396_, 1, v___x_395_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__2(v___x_384_, v___x_396_, v_a_366_, v_a_367_, v_a_368_, v_a_369_);
v___y_397_ = _res.v0;
v___y_398_ = _res.v1;
}
if (v___y_398_ == 0)
{
lean_dec(v___y_397_);
return l_Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1___redArg(v_mvarId_364_, v___x_381_, v_a_367_);
}
else
{
lean_dec(v___x_381_);
lean_dec(v_mvarId_364_);
struct lean_results_1 _res = {v___y_397_, v___y_398_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_401_; 
lean_dec(v_v_365_);
lean_dec(v_mvarId_364_);
v_tag_401_ = 1;
struct lean_results_1 _res = {v___y_375_, v_tag_401_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___boxed(lean_object* v_mvarId_402_, lean_object* v_v_403_, lean_object* v_a_404_, lean_object* v_a_405_, lean_object* v_a_406_, lean_object* v_a_407_, lean_object* v_a_408_){
_start:
{
lean_object* v_res_409_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax(v_mvarId_402_, v_v_403_, v_a_404_, v_a_405_, v_a_406_, v_a_407_);
v_res_409_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_409_, 0, _res.v0);
}
lean_dec(v_a_407_);
lean_dec_ref(v_a_406_);
lean_dec(v_a_405_);
lean_dec_ref(v_a_404_);
return v_res_409_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1(lean_object* v_mvarId_410_, lean_object* v_val_411_, lean_object* v___y_412_, lean_object* v___y_413_, lean_object* v___y_414_, lean_object* v___y_415_){
_start:
{
return l_Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1___redArg(v_mvarId_410_, v_val_411_, v___y_413_);
}
}
LEAN_EXPORT lean_object* l_Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1___boxed(lean_object* v_mvarId_419_, lean_object* v_val_420_, lean_object* v___y_421_, lean_object* v___y_422_, lean_object* v___y_423_, lean_object* v___y_424_, lean_object* v___y_425_){
_start:
{
lean_object* v_res_426_; 
{
struct lean_results_1 _res = l_Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1(v_mvarId_419_, v_val_420_, v___y_421_, v___y_422_, v___y_423_, v___y_424_);
v_res_426_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_426_, 0, _res.v0);
}
lean_dec(v___y_424_);
lean_dec_ref(v___y_423_);
lean_dec(v___y_422_);
lean_dec_ref(v___y_421_);
return v_res_426_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1_spec__1(lean_object* v_00_u03b2_427_, lean_object* v_x_428_, lean_object* v_x_429_, lean_object* v_x_430_){
_start:
{
lean_object* v___x_431_; 
v___x_431_ = l_Lean_PersistentHashMap_insert___at___00Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1_spec__1___redArg(v_x_428_, v_x_429_, v_x_430_);
return v___x_431_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1_spec__1_spec__2(lean_object* v_00_u03b2_432_, lean_object* v_x_433_, size_t v_x_434_, size_t v_x_435_, lean_object* v_x_436_, lean_object* v_x_437_){
_start:
{
lean_object* v___x_438_; 
v___x_438_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1_spec__1_spec__2___redArg(v_x_433_, v_x_434_, v_x_435_, v_x_436_, v_x_437_);
return v___x_438_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1_spec__1_spec__2___boxed(lean_object* v_00_u03b2_439_, lean_object* v_x_440_, lean_object* v_x_441_, lean_object* v_x_442_, lean_object* v_x_443_, lean_object* v_x_444_){
_start:
{
size_t v_x_2815__boxed_445_; size_t v_x_2816__boxed_446_; lean_object* v_res_447_; 
v_x_2815__boxed_445_ = lean_unbox_usize(v_x_441_);
lean_dec(v_x_441_);
v_x_2816__boxed_446_ = lean_unbox_usize(v_x_442_);
lean_dec(v_x_442_);
v_res_447_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1_spec__1_spec__2(v_00_u03b2_439_, v_x_440_, v_x_2815__boxed_445_, v_x_2816__boxed_446_, v_x_443_, v_x_444_);
return v_res_447_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1_spec__1_spec__2_spec__5(lean_object* v_00_u03b2_448_, lean_object* v_n_449_, lean_object* v_k_450_, lean_object* v_v_451_){
_start:
{
lean_object* v___x_452_; 
v___x_452_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1_spec__1_spec__2_spec__5___redArg(v_n_449_, v_k_450_, v_v_451_);
return v___x_452_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1_spec__1_spec__2_spec__6(lean_object* v_00_u03b2_453_, size_t v_depth_454_, lean_object* v_keys_455_, lean_object* v_vals_456_, lean_object* v_heq_457_, lean_object* v_i_458_, lean_object* v_entries_459_){
_start:
{
lean_object* v___x_460_; 
v___x_460_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1_spec__1_spec__2_spec__6___redArg(v_depth_454_, v_keys_455_, v_vals_456_, v_i_458_, v_entries_459_);
return v___x_460_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1_spec__1_spec__2_spec__6___boxed(lean_object* v_00_u03b2_461_, lean_object* v_depth_462_, lean_object* v_keys_463_, lean_object* v_vals_464_, lean_object* v_heq_465_, lean_object* v_i_466_, lean_object* v_entries_467_){
_start:
{
size_t v_depth_boxed_468_; lean_object* v_res_469_; 
v_depth_boxed_468_ = lean_unbox_usize(v_depth_462_);
lean_dec(v_depth_462_);
v_res_469_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1_spec__1_spec__2_spec__6(v_00_u03b2_461_, v_depth_boxed_468_, v_keys_463_, v_vals_464_, v_heq_465_, v_i_466_, v_entries_467_);
lean_dec_ref(v_vals_464_);
lean_dec_ref(v_keys_463_);
return v_res_469_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1_spec__1_spec__2_spec__5_spec__6(lean_object* v_00_u03b2_470_, lean_object* v_x_471_, lean_object* v_x_472_, lean_object* v_x_473_, lean_object* v_x_474_){
_start:
{
lean_object* v___x_475_; 
v___x_475_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1_spec__1_spec__2_spec__5_spec__6___redArg(v_x_471_, v_x_472_, v_x_473_, v_x_474_);
return v___x_475_;
}
}
static lean_object* _init_l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_tryApproxSelfMax_solve___closed__1(void){
_start:
{
lean_object* v___x_477_; lean_object* v___x_478_; 
v___x_477_ = ((lean_object*)(l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_tryApproxSelfMax_solve___closed__0));
v___x_478_ = l_Lean_stringToMessageData(v___x_477_);
return v___x_478_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_tryApproxSelfMax_solve(lean_object* v_u_479_, lean_object* v_v_x27_480_, lean_object* v_mvarId_481_, lean_object* v_a_482_, lean_object* v_a_483_, lean_object* v_a_484_, lean_object* v_a_485_){
_start:
{
uint8_t v___x_487_; lean_object* v___y_489_; 
v___x_487_ = lean_level_eq(v_u_479_, v_v_x27_480_);
if (v___x_487_ == 0)
{
uint8_t v_tag_494_; lean_object* v___x_495_; 
lean_dec(v_mvarId_481_);
lean_dec(v_u_479_);
v_tag_494_ = 0;
v___x_495_ = lean_box(v___x_487_);
struct lean_results_1 _res = {v___x_495_, v_tag_494_};
return _res;
}
else
{
lean_object* v_toCold_496_; lean_object* v_options_497_; uint8_t v_hasTrace_498_; 
v_toCold_496_ = lean_ctor_get(v_a_484_, 0);
v_options_497_ = lean_ctor_get(v_toCold_496_, 2);
v_hasTrace_498_ = lean_ctor_get_uint8(v_options_497_, sizeof(void*)*1);
if (v_hasTrace_498_ == 0)
{
v___y_489_ = v_a_483_;
goto v___jp_488_;
}
else
{
lean_object* v_inheritedTraceOptions_499_; lean_object* v_cls_500_; lean_object* v___x_501_; uint8_t v___x_502_; 
v_inheritedTraceOptions_499_ = lean_ctor_get(v_toCold_496_, 11);
v_cls_500_ = ((lean_object*)(l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__7));
v___x_501_ = lean_obj_once(&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__10, &l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__10_once, _init_l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__10);
v___x_502_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_499_, v_options_497_, v___x_501_);
if (v___x_502_ == 0)
{
v___y_489_ = v_a_483_;
goto v___jp_488_;
}
else
{
lean_object* v___x_503_; lean_object* v___x_504_; lean_object* v___x_505_; lean_object* v___x_506_; lean_object* v___x_507_; lean_object* v___x_508_; lean_object* v___x_509_; lean_object* v___x_510_; lean_object* v___y_511_; uint8_t v___y_512_; 
v___x_503_ = lean_obj_once(&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_tryApproxSelfMax_solve___closed__1, &l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_tryApproxSelfMax_solve___closed__1_once, _init_l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_tryApproxSelfMax_solve___closed__1);
lean_inc(v_mvarId_481_);
v___x_504_ = l_Lean_mkLevelMVar(v_mvarId_481_);
v___x_505_ = l_Lean_MessageData_ofLevel(v___x_504_);
v___x_506_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_506_, 0, v___x_503_);
lean_ctor_set(v___x_506_, 1, v___x_505_);
v___x_507_ = lean_obj_once(&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__14, &l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__14_once, _init_l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__14);
v___x_508_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_508_, 0, v___x_506_);
lean_ctor_set(v___x_508_, 1, v___x_507_);
lean_inc(v_u_479_);
v___x_509_ = l_Lean_MessageData_ofLevel(v_u_479_);
v___x_510_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_510_, 0, v___x_508_);
lean_ctor_set(v___x_510_, 1, v___x_509_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__2(v_cls_500_, v___x_510_, v_a_482_, v_a_483_, v_a_484_, v_a_485_);
v___y_511_ = _res.v0;
v___y_512_ = _res.v1;
}
if (v___y_512_ == 0)
{
lean_dec(v___y_511_);
v___y_489_ = v_a_483_;
goto v___jp_488_;
}
else
{
uint8_t v_tag_513_; 
lean_dec(v_mvarId_481_);
lean_dec(v_u_479_);
v_tag_513_ = 1;
struct lean_results_1 _res = {v___y_511_, v_tag_513_};
return _res;
}
}
}
}
v___jp_488_:
{
lean_object* v___y_490_; uint8_t v___y_491_; uint8_t v_tag_492_; lean_object* v___x_493_; 
{
struct lean_results_1 _res = l_Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1___redArg(v_mvarId_481_, v_u_479_, v___y_489_);
v___y_490_ = _res.v0;
v___y_491_ = _res.v1;
}
lean_dec(v___y_490_);
v_tag_492_ = 0;
v___x_493_ = lean_box(v___x_487_);
struct lean_results_1 _res = {v___x_493_, v_tag_492_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_tryApproxSelfMax_solve___boxed(lean_object* v_u_514_, lean_object* v_v_x27_515_, lean_object* v_mvarId_516_, lean_object* v_a_517_, lean_object* v_a_518_, lean_object* v_a_519_, lean_object* v_a_520_, lean_object* v_a_521_){
_start:
{
lean_object* v_res_522_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_tryApproxSelfMax_solve(v_u_514_, v_v_x27_515_, v_mvarId_516_, v_a_517_, v_a_518_, v_a_519_, v_a_520_);
v_res_522_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_522_, 0, _res.v0);
}
lean_dec(v_a_520_);
lean_dec_ref(v_a_519_);
lean_dec(v_a_518_);
lean_dec_ref(v_a_517_);
lean_dec(v_v_x27_515_);
return v_res_522_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_tryApproxSelfMax(lean_object* v_u_523_, lean_object* v_v_524_, lean_object* v_a_525_, lean_object* v_a_526_, lean_object* v_a_527_, lean_object* v_a_528_){
_start:
{
if (lean_obj_tag(v_v_524_) == 2)
{
lean_object* v_a_534_; 
v_a_534_ = lean_ctor_get(v_v_524_, 1);
lean_inc(v_a_534_);
if (lean_obj_tag(v_a_534_) == 5)
{
lean_object* v_a_535_; lean_object* v_a_536_; lean_object* v___y_537_; uint8_t v___y_538_; 
v_a_535_ = lean_ctor_get(v_v_524_, 0);
lean_inc(v_a_535_);
lean_dec_ref_known(v_v_524_, 2);
v_a_536_ = lean_ctor_get(v_a_534_, 0);
lean_inc(v_a_536_);
lean_dec_ref_known(v_a_534_, 1);
{
struct lean_results_1 _res = l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_tryApproxSelfMax_solve(v_u_523_, v_a_535_, v_a_536_, v_a_525_, v_a_526_, v_a_527_, v_a_528_);
v___y_537_ = _res.v0;
v___y_538_ = _res.v1;
}
lean_dec(v_a_535_);
struct lean_results_1 _res = {v___y_537_, v___y_538_};
return _res;
}
else
{
lean_object* v_a_539_; 
v_a_539_ = lean_ctor_get(v_v_524_, 0);
lean_inc(v_a_539_);
lean_dec_ref_known(v_v_524_, 2);
if (lean_obj_tag(v_a_539_) == 5)
{
lean_object* v_a_540_; lean_object* v___y_541_; uint8_t v___y_542_; 
v_a_540_ = lean_ctor_get(v_a_539_, 0);
lean_inc(v_a_540_);
lean_dec_ref_known(v_a_539_, 1);
{
struct lean_results_1 _res = l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_tryApproxSelfMax_solve(v_u_523_, v_a_534_, v_a_540_, v_a_525_, v_a_526_, v_a_527_, v_a_528_);
v___y_541_ = _res.v0;
v___y_542_ = _res.v1;
}
lean_dec(v_a_534_);
struct lean_results_1 _res = {v___y_541_, v___y_542_};
return _res;
}
else
{
lean_dec(v_a_539_);
lean_dec(v_a_534_);
lean_dec(v_u_523_);
goto v___jp_530_;
}
}
}
else
{
lean_dec(v_v_524_);
lean_dec(v_u_523_);
goto v___jp_530_;
}
v___jp_530_:
{
uint8_t v___x_531_; uint8_t v_tag_532_; lean_object* v___x_533_; 
v___x_531_ = 0;
v_tag_532_ = 0;
v___x_533_ = lean_box(v___x_531_);
struct lean_results_1 _res = {v___x_533_, v_tag_532_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_tryApproxSelfMax___boxed(lean_object* v_u_543_, lean_object* v_v_544_, lean_object* v_a_545_, lean_object* v_a_546_, lean_object* v_a_547_, lean_object* v_a_548_, lean_object* v_a_549_){
_start:
{
lean_object* v_res_550_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_tryApproxSelfMax(v_u_543_, v_v_544_, v_a_545_, v_a_546_, v_a_547_, v_a_548_);
v_res_550_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_550_, 0, _res.v0);
}
lean_dec(v_a_548_);
lean_dec_ref(v_a_547_);
lean_dec(v_a_546_);
lean_dec_ref(v_a_545_);
return v_res_550_;
}
}
static lean_object* _init_l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_tryApproxMaxMax_solve___closed__1(void){
_start:
{
lean_object* v___x_552_; lean_object* v___x_553_; 
v___x_552_ = ((lean_object*)(l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_tryApproxMaxMax_solve___closed__0));
v___x_553_ = l_Lean_stringToMessageData(v___x_552_);
return v___x_553_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_tryApproxMaxMax_solve(lean_object* v_u_u2081_554_, lean_object* v_u_u2082_555_, lean_object* v_v_x27_556_, lean_object* v_mvarId_557_, lean_object* v_a_558_, lean_object* v_a_559_, lean_object* v_a_560_, lean_object* v_a_561_){
_start:
{
uint8_t v___x_563_; uint8_t v___x_564_; lean_object* v___y_566_; lean_object* v___y_572_; 
v___x_563_ = lean_level_eq(v_u_u2081_554_, v_v_x27_556_);
v___x_564_ = 1;
if (v___x_563_ == 0)
{
uint8_t v___x_577_; 
v___x_577_ = lean_level_eq(v_u_u2082_555_, v_v_x27_556_);
lean_dec(v_u_u2082_555_);
if (v___x_577_ == 0)
{
uint8_t v_tag_578_; lean_object* v___x_579_; 
lean_dec(v_mvarId_557_);
lean_dec(v_u_u2081_554_);
v_tag_578_ = 0;
v___x_579_ = lean_box(v___x_577_);
struct lean_results_1 _res = {v___x_579_, v_tag_578_};
return _res;
}
else
{
lean_object* v_toCold_580_; lean_object* v_options_581_; uint8_t v_hasTrace_582_; 
v_toCold_580_ = lean_ctor_get(v_a_560_, 0);
v_options_581_ = lean_ctor_get(v_toCold_580_, 2);
v_hasTrace_582_ = lean_ctor_get_uint8(v_options_581_, sizeof(void*)*1);
if (v_hasTrace_582_ == 0)
{
v___y_572_ = v_a_559_;
goto v___jp_571_;
}
else
{
lean_object* v_inheritedTraceOptions_583_; lean_object* v_cls_584_; lean_object* v___x_585_; uint8_t v___x_586_; 
v_inheritedTraceOptions_583_ = lean_ctor_get(v_toCold_580_, 11);
v_cls_584_ = ((lean_object*)(l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__7));
v___x_585_ = lean_obj_once(&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__10, &l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__10_once, _init_l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__10);
v___x_586_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_583_, v_options_581_, v___x_585_);
if (v___x_586_ == 0)
{
v___y_572_ = v_a_559_;
goto v___jp_571_;
}
else
{
lean_object* v___x_587_; lean_object* v___x_588_; lean_object* v___x_589_; lean_object* v___x_590_; lean_object* v___x_591_; lean_object* v___x_592_; lean_object* v___x_593_; lean_object* v___x_594_; lean_object* v___y_595_; uint8_t v___y_596_; 
v___x_587_ = lean_obj_once(&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_tryApproxMaxMax_solve___closed__1, &l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_tryApproxMaxMax_solve___closed__1_once, _init_l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_tryApproxMaxMax_solve___closed__1);
lean_inc(v_mvarId_557_);
v___x_588_ = l_Lean_mkLevelMVar(v_mvarId_557_);
v___x_589_ = l_Lean_MessageData_ofLevel(v___x_588_);
v___x_590_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_590_, 0, v___x_587_);
lean_ctor_set(v___x_590_, 1, v___x_589_);
v___x_591_ = lean_obj_once(&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__14, &l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__14_once, _init_l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__14);
v___x_592_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_592_, 0, v___x_590_);
lean_ctor_set(v___x_592_, 1, v___x_591_);
lean_inc(v_u_u2081_554_);
v___x_593_ = l_Lean_MessageData_ofLevel(v_u_u2081_554_);
v___x_594_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_594_, 0, v___x_592_);
lean_ctor_set(v___x_594_, 1, v___x_593_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__2(v_cls_584_, v___x_594_, v_a_558_, v_a_559_, v_a_560_, v_a_561_);
v___y_595_ = _res.v0;
v___y_596_ = _res.v1;
}
if (v___y_596_ == 0)
{
lean_dec(v___y_595_);
v___y_572_ = v_a_559_;
goto v___jp_571_;
}
else
{
uint8_t v_tag_597_; 
lean_dec(v_mvarId_557_);
lean_dec(v_u_u2081_554_);
v_tag_597_ = 1;
struct lean_results_1 _res = {v___y_595_, v_tag_597_};
return _res;
}
}
}
}
}
else
{
lean_object* v_toCold_598_; lean_object* v_options_599_; uint8_t v_hasTrace_600_; 
lean_dec(v_u_u2081_554_);
v_toCold_598_ = lean_ctor_get(v_a_560_, 0);
v_options_599_ = lean_ctor_get(v_toCold_598_, 2);
v_hasTrace_600_ = lean_ctor_get_uint8(v_options_599_, sizeof(void*)*1);
if (v_hasTrace_600_ == 0)
{
v___y_566_ = v_a_559_;
goto v___jp_565_;
}
else
{
lean_object* v_inheritedTraceOptions_601_; lean_object* v_cls_602_; lean_object* v___x_603_; uint8_t v___x_604_; 
v_inheritedTraceOptions_601_ = lean_ctor_get(v_toCold_598_, 11);
v_cls_602_ = ((lean_object*)(l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__7));
v___x_603_ = lean_obj_once(&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__10, &l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__10_once, _init_l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__10);
v___x_604_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_601_, v_options_599_, v___x_603_);
if (v___x_604_ == 0)
{
v___y_566_ = v_a_559_;
goto v___jp_565_;
}
else
{
lean_object* v___x_605_; lean_object* v___x_606_; lean_object* v___x_607_; lean_object* v___x_608_; lean_object* v___x_609_; lean_object* v___x_610_; lean_object* v___x_611_; lean_object* v___x_612_; lean_object* v___y_613_; uint8_t v___y_614_; 
v___x_605_ = lean_obj_once(&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_tryApproxMaxMax_solve___closed__1, &l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_tryApproxMaxMax_solve___closed__1_once, _init_l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_tryApproxMaxMax_solve___closed__1);
lean_inc(v_mvarId_557_);
v___x_606_ = l_Lean_mkLevelMVar(v_mvarId_557_);
v___x_607_ = l_Lean_MessageData_ofLevel(v___x_606_);
v___x_608_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_608_, 0, v___x_605_);
lean_ctor_set(v___x_608_, 1, v___x_607_);
v___x_609_ = lean_obj_once(&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__14, &l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__14_once, _init_l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__14);
v___x_610_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_610_, 0, v___x_608_);
lean_ctor_set(v___x_610_, 1, v___x_609_);
lean_inc(v_u_u2082_555_);
v___x_611_ = l_Lean_MessageData_ofLevel(v_u_u2082_555_);
v___x_612_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_612_, 0, v___x_610_);
lean_ctor_set(v___x_612_, 1, v___x_611_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__2(v_cls_602_, v___x_612_, v_a_558_, v_a_559_, v_a_560_, v_a_561_);
v___y_613_ = _res.v0;
v___y_614_ = _res.v1;
}
if (v___y_614_ == 0)
{
lean_dec(v___y_613_);
v___y_566_ = v_a_559_;
goto v___jp_565_;
}
else
{
uint8_t v_tag_615_; 
lean_dec(v_mvarId_557_);
lean_dec(v_u_u2082_555_);
v_tag_615_ = 1;
struct lean_results_1 _res = {v___y_613_, v_tag_615_};
return _res;
}
}
}
}
v___jp_565_:
{
lean_object* v___y_567_; uint8_t v___y_568_; uint8_t v_tag_569_; lean_object* v___x_570_; 
{
struct lean_results_1 _res = l_Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1___redArg(v_mvarId_557_, v_u_u2082_555_, v___y_566_);
v___y_567_ = _res.v0;
v___y_568_ = _res.v1;
}
lean_dec(v___y_567_);
v_tag_569_ = 0;
v___x_570_ = lean_box(v___x_564_);
struct lean_results_1 _res = {v___x_570_, v_tag_569_};
return _res;
}
v___jp_571_:
{
lean_object* v___y_573_; uint8_t v___y_574_; uint8_t v_tag_575_; lean_object* v___x_576_; 
{
struct lean_results_1 _res = l_Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1___redArg(v_mvarId_557_, v_u_u2081_554_, v___y_572_);
v___y_573_ = _res.v0;
v___y_574_ = _res.v1;
}
lean_dec(v___y_573_);
v_tag_575_ = 0;
v___x_576_ = lean_box(v___x_564_);
struct lean_results_1 _res = {v___x_576_, v_tag_575_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_tryApproxMaxMax_solve___boxed(lean_object* v_u_u2081_616_, lean_object* v_u_u2082_617_, lean_object* v_v_x27_618_, lean_object* v_mvarId_619_, lean_object* v_a_620_, lean_object* v_a_621_, lean_object* v_a_622_, lean_object* v_a_623_, lean_object* v_a_624_){
_start:
{
lean_object* v_res_625_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_tryApproxMaxMax_solve(v_u_u2081_616_, v_u_u2082_617_, v_v_x27_618_, v_mvarId_619_, v_a_620_, v_a_621_, v_a_622_, v_a_623_);
v_res_625_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_625_, 0, _res.v0);
}
lean_dec(v_a_623_);
lean_dec_ref(v_a_622_);
lean_dec(v_a_621_);
lean_dec_ref(v_a_620_);
lean_dec(v_v_x27_618_);
return v_res_625_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_tryApproxMaxMax(lean_object* v_u_626_, lean_object* v_v_627_, lean_object* v_a_628_, lean_object* v_a_629_, lean_object* v_a_630_, lean_object* v_a_631_){
_start:
{
if (lean_obj_tag(v_u_626_) == 2)
{
if (lean_obj_tag(v_v_627_) == 2)
{
lean_object* v_a_637_; 
v_a_637_ = lean_ctor_get(v_v_627_, 1);
lean_inc(v_a_637_);
if (lean_obj_tag(v_a_637_) == 5)
{
lean_object* v_a_638_; lean_object* v_a_639_; lean_object* v_a_640_; lean_object* v_a_641_; lean_object* v___y_642_; uint8_t v___y_643_; 
v_a_638_ = lean_ctor_get(v_u_626_, 0);
lean_inc(v_a_638_);
v_a_639_ = lean_ctor_get(v_u_626_, 1);
lean_inc(v_a_639_);
lean_dec_ref_known(v_u_626_, 2);
v_a_640_ = lean_ctor_get(v_v_627_, 0);
lean_inc(v_a_640_);
lean_dec_ref_known(v_v_627_, 2);
v_a_641_ = lean_ctor_get(v_a_637_, 0);
lean_inc(v_a_641_);
lean_dec_ref_known(v_a_637_, 1);
{
struct lean_results_1 _res = l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_tryApproxMaxMax_solve(v_a_638_, v_a_639_, v_a_640_, v_a_641_, v_a_628_, v_a_629_, v_a_630_, v_a_631_);
v___y_642_ = _res.v0;
v___y_643_ = _res.v1;
}
lean_dec(v_a_640_);
struct lean_results_1 _res = {v___y_642_, v___y_643_};
return _res;
}
else
{
lean_object* v_a_644_; 
v_a_644_ = lean_ctor_get(v_v_627_, 0);
lean_inc(v_a_644_);
lean_dec_ref_known(v_v_627_, 2);
if (lean_obj_tag(v_a_644_) == 5)
{
lean_object* v_a_645_; lean_object* v_a_646_; lean_object* v_a_647_; lean_object* v___y_648_; uint8_t v___y_649_; 
v_a_645_ = lean_ctor_get(v_u_626_, 0);
lean_inc(v_a_645_);
v_a_646_ = lean_ctor_get(v_u_626_, 1);
lean_inc(v_a_646_);
lean_dec_ref_known(v_u_626_, 2);
v_a_647_ = lean_ctor_get(v_a_644_, 0);
lean_inc(v_a_647_);
lean_dec_ref_known(v_a_644_, 1);
{
struct lean_results_1 _res = l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_tryApproxMaxMax_solve(v_a_645_, v_a_646_, v_a_637_, v_a_647_, v_a_628_, v_a_629_, v_a_630_, v_a_631_);
v___y_648_ = _res.v0;
v___y_649_ = _res.v1;
}
lean_dec(v_a_637_);
struct lean_results_1 _res = {v___y_648_, v___y_649_};
return _res;
}
else
{
lean_dec(v_a_644_);
lean_dec(v_a_637_);
lean_dec_ref_known(v_u_626_, 2);
goto v___jp_633_;
}
}
}
else
{
lean_dec_ref_known(v_u_626_, 2);
lean_dec(v_v_627_);
goto v___jp_633_;
}
}
else
{
lean_dec(v_v_627_);
lean_dec(v_u_626_);
goto v___jp_633_;
}
v___jp_633_:
{
uint8_t v___x_634_; uint8_t v_tag_635_; lean_object* v___x_636_; 
v___x_634_ = 0;
v_tag_635_ = 0;
v___x_636_ = lean_box(v___x_634_);
struct lean_results_1 _res = {v___x_636_, v_tag_635_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_tryApproxMaxMax___boxed(lean_object* v_u_650_, lean_object* v_v_651_, lean_object* v_a_652_, lean_object* v_a_653_, lean_object* v_a_654_, lean_object* v_a_655_, lean_object* v_a_656_){
_start:
{
lean_object* v_res_657_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_tryApproxMaxMax(v_u_650_, v_v_651_, v_a_652_, v_a_653_, v_a_654_, v_a_655_);
v_res_657_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_657_, 0, _res.v0);
}
lean_dec(v_a_655_);
lean_dec_ref(v_a_654_);
lean_dec(v_a_653_);
lean_dec_ref(v_a_652_);
return v_res_657_;
}
}
static lean_object* _init_l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_postponeIsLevelDefEq___closed__2(void){
_start:
{
lean_object* v___x_663_; lean_object* v___x_664_; lean_object* v___x_665_; 
v___x_663_ = ((lean_object*)(l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_postponeIsLevelDefEq___closed__1));
v___x_664_ = ((lean_object*)(l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__9));
v___x_665_ = l_Lean_Name_append(v___x_664_, v___x_663_);
return v___x_665_;
}
}
static lean_object* _init_l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_postponeIsLevelDefEq___closed__4(void){
_start:
{
lean_object* v___x_667_; lean_object* v___x_668_; 
v___x_667_ = ((lean_object*)(l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_postponeIsLevelDefEq___closed__3));
v___x_668_ = l_Lean_stringToMessageData(v___x_667_);
return v___x_668_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_postponeIsLevelDefEq(lean_object* v_lhs_669_, lean_object* v_rhs_670_, lean_object* v_a_671_, lean_object* v_a_672_, lean_object* v_a_673_, lean_object* v_a_674_){
_start:
{
lean_object* v_toCold_676_; lean_object* v_ref_677_; lean_object* v___y_679_; lean_object* v_options_699_; uint8_t v_hasTrace_700_; 
v_toCold_676_ = lean_ctor_get(v_a_673_, 0);
v_ref_677_ = lean_ctor_get(v_a_673_, 2);
v_options_699_ = lean_ctor_get(v_toCold_676_, 2);
v_hasTrace_700_ = lean_ctor_get_uint8(v_options_699_, sizeof(void*)*1);
if (v_hasTrace_700_ == 0)
{
v___y_679_ = v_a_672_;
goto v___jp_678_;
}
else
{
lean_object* v_inheritedTraceOptions_701_; lean_object* v___x_702_; lean_object* v___x_703_; uint8_t v___x_704_; 
v_inheritedTraceOptions_701_ = lean_ctor_get(v_toCold_676_, 11);
v___x_702_ = ((lean_object*)(l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_postponeIsLevelDefEq___closed__1));
v___x_703_ = lean_obj_once(&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_postponeIsLevelDefEq___closed__2, &l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_postponeIsLevelDefEq___closed__2_once, _init_l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_postponeIsLevelDefEq___closed__2);
v___x_704_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_701_, v_options_699_, v___x_703_);
if (v___x_704_ == 0)
{
v___y_679_ = v_a_672_;
goto v___jp_678_;
}
else
{
lean_object* v___x_705_; lean_object* v___x_706_; lean_object* v___x_707_; lean_object* v___x_708_; lean_object* v___x_709_; lean_object* v___y_710_; uint8_t v___y_711_; 
lean_inc(v_lhs_669_);
v___x_705_ = l_Lean_MessageData_ofLevel(v_lhs_669_);
v___x_706_ = lean_obj_once(&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_postponeIsLevelDefEq___closed__4, &l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_postponeIsLevelDefEq___closed__4_once, _init_l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_postponeIsLevelDefEq___closed__4);
v___x_707_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_707_, 0, v___x_705_);
lean_ctor_set(v___x_707_, 1, v___x_706_);
lean_inc(v_rhs_670_);
v___x_708_ = l_Lean_MessageData_ofLevel(v_rhs_670_);
v___x_709_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_709_, 0, v___x_707_);
lean_ctor_set(v___x_709_, 1, v___x_708_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__2(v___x_702_, v___x_709_, v_a_671_, v_a_672_, v_a_673_, v_a_674_);
v___y_710_ = _res.v0;
v___y_711_ = _res.v1;
}
if (v___y_711_ == 0)
{
lean_dec(v___y_710_);
v___y_679_ = v_a_672_;
goto v___jp_678_;
}
else
{
lean_dec(v_rhs_670_);
lean_dec(v_lhs_669_);
struct lean_results_1 _res = {v___y_710_, v___y_711_};
return _res;
}
}
}
v___jp_678_:
{
lean_object* v___x_680_; lean_object* v_mctx_681_; lean_object* v_cache_682_; lean_object* v_zetaDeltaFVarIds_683_; lean_object* v_postponed_684_; lean_object* v_diag_685_; lean_object* v___x_687_; uint8_t v_isShared_688_; uint8_t v_isSharedCheck_698_; 
v___x_680_ = lean_st_ref_take(v___y_679_);
v_mctx_681_ = lean_ctor_get(v___x_680_, 0);
v_cache_682_ = lean_ctor_get(v___x_680_, 1);
v_zetaDeltaFVarIds_683_ = lean_ctor_get(v___x_680_, 2);
v_postponed_684_ = lean_ctor_get(v___x_680_, 3);
v_diag_685_ = lean_ctor_get(v___x_680_, 4);
v_isSharedCheck_698_ = !lean_is_exclusive(v___x_680_);
if (v_isSharedCheck_698_ == 0)
{
v___x_687_ = v___x_680_;
v_isShared_688_ = v_isSharedCheck_698_;
goto v_resetjp_686_;
}
else
{
lean_inc(v_diag_685_);
lean_inc(v_postponed_684_);
lean_inc(v_zetaDeltaFVarIds_683_);
lean_inc(v_cache_682_);
lean_inc(v_mctx_681_);
lean_dec(v___x_680_);
v___x_687_ = lean_box(0);
v_isShared_688_ = v_isSharedCheck_698_;
goto v_resetjp_686_;
}
v_resetjp_686_:
{
lean_object* v_defEqCtx_x3f_689_; lean_object* v___x_690_; lean_object* v___x_691_; lean_object* v___x_692_; lean_object* v___x_694_; 
v_defEqCtx_x3f_689_ = lean_ctor_get(v_a_671_, 4);
v___x_690_ = lean_box(0);
lean_inc(v_defEqCtx_x3f_689_);
lean_inc(v_ref_677_);
v___x_691_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_691_, 0, v_ref_677_);
lean_ctor_set(v___x_691_, 1, v_lhs_669_);
lean_ctor_set(v___x_691_, 2, v_rhs_670_);
lean_ctor_set(v___x_691_, 3, v_defEqCtx_x3f_689_);
v___x_692_ = l_Lean_PersistentArray_push___redArg(v_postponed_684_, v___x_691_);
if (v_isShared_688_ == 0)
{
lean_ctor_set(v___x_687_, 3, v___x_692_);
v___x_694_ = v___x_687_;
goto v_reusejp_693_;
}
else
{
lean_object* v_reuseFailAlloc_697_; 
v_reuseFailAlloc_697_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_697_, 0, v_mctx_681_);
lean_ctor_set(v_reuseFailAlloc_697_, 1, v_cache_682_);
lean_ctor_set(v_reuseFailAlloc_697_, 2, v_zetaDeltaFVarIds_683_);
lean_ctor_set(v_reuseFailAlloc_697_, 3, v___x_692_);
lean_ctor_set(v_reuseFailAlloc_697_, 4, v_diag_685_);
v___x_694_ = v_reuseFailAlloc_697_;
goto v_reusejp_693_;
}
v_reusejp_693_:
{
lean_object* v___x_695_; uint8_t v_tag_696_; 
v___x_695_ = lean_st_ref_put(v___y_679_, v___x_694_);
v_tag_696_ = 0;
struct lean_results_1 _res = {v___x_690_, v_tag_696_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_postponeIsLevelDefEq___boxed(lean_object* v_lhs_712_, lean_object* v_rhs_713_, lean_object* v_a_714_, lean_object* v_a_715_, lean_object* v_a_716_, lean_object* v_a_717_, lean_object* v_a_718_){
_start:
{
lean_object* v_res_719_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_postponeIsLevelDefEq(v_lhs_712_, v_rhs_713_, v_a_714_, v_a_715_, v_a_716_, v_a_717_);
v_res_719_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_719_, 0, _res.v0);
}
lean_dec(v_a_717_);
lean_dec_ref(v_a_716_);
lean_dec(v_a_715_);
lean_dec_ref(v_a_714_);
return v_res_719_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_isMVarWithGreaterDepth(lean_object* v_v_720_, lean_object* v_mvarId_721_, lean_object* v_a_722_, lean_object* v_a_723_, lean_object* v_a_724_, lean_object* v_a_725_){
_start:
{
if (lean_obj_tag(v_v_720_) == 5)
{
lean_object* v_a_727_; lean_object* v___y_728_; uint8_t v___y_729_; 
v_a_727_ = lean_ctor_get(v_v_720_, 0);
lean_inc(v_a_727_);
lean_dec_ref_known(v_v_720_, 1);
{
struct lean_results_1 _res = l_Lean_LMVarId_getLevel(v_a_727_, v_a_722_, v_a_723_, v_a_724_, v_a_725_);
v___y_728_ = _res.v0;
v___y_729_ = _res.v1;
}
if (v___y_729_ == 0)
{
lean_object* v___y_730_; uint8_t v___y_731_; 
{
struct lean_results_1 _res = l_Lean_LMVarId_getLevel(v_mvarId_721_, v_a_722_, v_a_723_, v_a_724_, v_a_725_);
v___y_730_ = _res.v0;
v___y_731_ = _res.v1;
}
if (v___y_731_ == 0)
{
uint8_t v___x_732_; uint8_t v_tag_733_; lean_object* v___x_734_; 
v___x_732_ = lean_nat_dec_lt(v___y_730_, v___y_728_);
lean_dec(v___y_728_);
lean_dec(v___y_730_);
v_tag_733_ = 0;
v___x_734_ = lean_box(v___x_732_);
struct lean_results_1 _res = {v___x_734_, v_tag_733_};
return _res;
}
else
{
uint8_t v_tag_735_; 
lean_dec(v___y_728_);
v_tag_735_ = 1;
struct lean_results_1 _res = {v___y_730_, v_tag_735_};
return _res;
}
}
else
{
uint8_t v_tag_736_; 
lean_dec(v_mvarId_721_);
v_tag_736_ = 1;
struct lean_results_1 _res = {v___y_728_, v_tag_736_};
return _res;
}
}
else
{
uint8_t v___x_737_; uint8_t v_tag_738_; lean_object* v___x_739_; 
lean_dec(v_mvarId_721_);
lean_dec(v_v_720_);
v___x_737_ = 0;
v_tag_738_ = 0;
v___x_739_ = lean_box(v___x_737_);
struct lean_results_1 _res = {v___x_739_, v_tag_738_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_isMVarWithGreaterDepth___boxed(lean_object* v_v_740_, lean_object* v_mvarId_741_, lean_object* v_a_742_, lean_object* v_a_743_, lean_object* v_a_744_, lean_object* v_a_745_, lean_object* v_a_746_){
_start:
{
lean_object* v_res_747_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_isMVarWithGreaterDepth(v_v_740_, v_mvarId_741_, v_a_742_, v_a_743_, v_a_744_, v_a_745_);
v_res_747_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_747_, 0, _res.v0);
}
lean_dec(v_a_745_);
lean_dec_ref(v_a_744_);
lean_dec(v_a_743_);
lean_dec_ref(v_a_742_);
return v_res_747_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solve(lean_object* v_u_748_, lean_object* v_v_749_, lean_object* v_a_750_, lean_object* v_a_751_, lean_object* v_a_752_, lean_object* v_a_753_){
_start:
{
uint8_t v_a_756_; lean_object* v___y_765_; lean_object* v___y_766_; lean_object* v___y_767_; lean_object* v___y_768_; lean_object* v___y_789_; lean_object* v___y_797_; 
switch(lean_obj_tag(v_u_748_))
{
case 5:
{
lean_object* v_a_804_; lean_object* v___y_805_; uint8_t v___y_806_; 
v_a_804_ = lean_ctor_get(v_u_748_, 0);
lean_inc(v_a_804_);
{
struct lean_results_1 _res = l_Lean_LMVarId_isReadOnly(v_a_804_, v_a_750_, v_a_751_, v_a_752_, v_a_753_);
v___y_805_ = _res.v0;
v___y_806_ = _res.v1;
}
if (v___y_806_ == 0)
{
uint8_t v___x_807_; 
v___x_807_ = lean_unbox(v___y_805_);
lean_dec(v___y_805_);
if (v___x_807_ == 0)
{
lean_object* v___y_808_; uint8_t v___y_809_; 
lean_inc(v_a_804_);
lean_inc(v_v_749_);
{
struct lean_results_1 _res = l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_isMVarWithGreaterDepth(v_v_749_, v_a_804_, v_a_750_, v_a_751_, v_a_752_, v_a_753_);
v___y_808_ = _res.v0;
v___y_809_ = _res.v1;
}
if (v___y_809_ == 0)
{
uint8_t v___x_814_; 
v___x_814_ = lean_unbox(v___y_808_);
lean_dec(v___y_808_);
if (v___x_814_ == 0)
{
uint8_t v___x_815_; 
v___x_815_ = l_Lean_Level_occurs(v_u_748_, v_v_749_);
if (v___x_815_ == 0)
{
lean_object* v_toCold_816_; lean_object* v_options_817_; uint8_t v_hasTrace_818_; 
v_toCold_816_ = lean_ctor_get(v_a_752_, 0);
v_options_817_ = lean_ctor_get(v_toCold_816_, 2);
v_hasTrace_818_ = lean_ctor_get_uint8(v_options_817_, sizeof(void*)*1);
if (v_hasTrace_818_ == 0)
{
v___y_789_ = v_a_751_;
goto v___jp_788_;
}
else
{
lean_object* v_inheritedTraceOptions_819_; lean_object* v___x_820_; lean_object* v___x_821_; uint8_t v___x_822_; 
v_inheritedTraceOptions_819_ = lean_ctor_get(v_toCold_816_, 11);
v___x_820_ = ((lean_object*)(l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__7));
v___x_821_ = lean_obj_once(&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__10, &l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__10_once, _init_l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__10);
v___x_822_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_819_, v_options_817_, v___x_821_);
if (v___x_822_ == 0)
{
v___y_789_ = v_a_751_;
goto v___jp_788_;
}
else
{
lean_object* v___x_823_; lean_object* v___x_824_; lean_object* v___x_825_; lean_object* v___x_826_; lean_object* v___x_827_; lean_object* v___y_828_; uint8_t v___y_829_; 
lean_inc_ref(v_u_748_);
v___x_823_ = l_Lean_MessageData_ofLevel(v_u_748_);
v___x_824_ = lean_obj_once(&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__14, &l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__14_once, _init_l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__14);
v___x_825_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_825_, 0, v___x_823_);
lean_ctor_set(v___x_825_, 1, v___x_824_);
lean_inc(v_v_749_);
v___x_826_ = l_Lean_MessageData_ofLevel(v_v_749_);
v___x_827_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_827_, 0, v___x_825_);
lean_ctor_set(v___x_827_, 1, v___x_826_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__2(v___x_820_, v___x_827_, v_a_750_, v_a_751_, v_a_752_, v_a_753_);
v___y_828_ = _res.v0;
v___y_829_ = _res.v1;
}
if (v___y_829_ == 0)
{
lean_dec(v___y_828_);
v___y_789_ = v_a_751_;
goto v___jp_788_;
}
else
{
uint8_t v_tag_830_; 
lean_dec_ref_known(v_u_748_, 1);
lean_dec(v_v_749_);
v_tag_830_ = 1;
struct lean_results_1 _res = {v___y_828_, v_tag_830_};
return _res;
}
}
}
}
else
{
uint8_t v___x_831_; 
v___x_831_ = l_Lean_Level_isMax(v_v_749_);
if (v___x_831_ == 0)
{
lean_dec_ref_known(v_u_748_, 1);
lean_dec(v_v_749_);
goto v___jp_810_;
}
else
{
uint8_t v___x_832_; 
v___x_832_ = l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_strictOccursMax(v_u_748_, v_v_749_);
if (v___x_832_ == 0)
{
lean_object* v___x_833_; lean_object* v___y_834_; uint8_t v___y_835_; 
v___x_833_ = l_Lean_Level_mvarId_x21(v_u_748_);
lean_dec_ref_known(v_u_748_, 1);
{
struct lean_results_1 _res = l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax(v___x_833_, v_v_749_, v_a_750_, v_a_751_, v_a_752_, v_a_753_);
v___y_834_ = _res.v0;
v___y_835_ = _res.v1;
}
if (v___y_835_ == 0)
{
uint8_t v___x_836_; uint8_t v_tag_837_; lean_object* v___x_838_; 
lean_dec(v___y_834_);
v___x_836_ = 1;
v_tag_837_ = 0;
v___x_838_ = lean_box(v___x_836_);
struct lean_results_1 _res = {v___x_838_, v_tag_837_};
return _res;
}
else
{
uint8_t v_tag_839_; 
v_tag_839_ = 1;
struct lean_results_1 _res = {v___y_834_, v_tag_839_};
return _res;
}
}
else
{
lean_dec_ref_known(v_u_748_, 1);
lean_dec(v_v_749_);
goto v___jp_810_;
}
}
}
}
else
{
lean_object* v_toCold_840_; lean_object* v_options_841_; uint8_t v_hasTrace_842_; 
v_toCold_840_ = lean_ctor_get(v_a_752_, 0);
v_options_841_ = lean_ctor_get(v_toCold_840_, 2);
v_hasTrace_842_ = lean_ctor_get_uint8(v_options_841_, sizeof(void*)*1);
if (v_hasTrace_842_ == 0)
{
v___y_797_ = v_a_751_;
goto v___jp_796_;
}
else
{
lean_object* v_inheritedTraceOptions_843_; lean_object* v___x_844_; lean_object* v___x_845_; uint8_t v___x_846_; 
v_inheritedTraceOptions_843_ = lean_ctor_get(v_toCold_840_, 11);
v___x_844_ = ((lean_object*)(l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__7));
v___x_845_ = lean_obj_once(&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__10, &l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__10_once, _init_l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__10);
v___x_846_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_843_, v_options_841_, v___x_845_);
if (v___x_846_ == 0)
{
v___y_797_ = v_a_751_;
goto v___jp_796_;
}
else
{
lean_object* v___x_847_; lean_object* v___x_848_; lean_object* v___x_849_; lean_object* v___x_850_; lean_object* v___x_851_; lean_object* v___y_852_; uint8_t v___y_853_; 
lean_inc(v_v_749_);
v___x_847_ = l_Lean_MessageData_ofLevel(v_v_749_);
v___x_848_ = lean_obj_once(&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__14, &l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__14_once, _init_l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__14);
v___x_849_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_849_, 0, v___x_847_);
lean_ctor_set(v___x_849_, 1, v___x_848_);
lean_inc_ref(v_u_748_);
v___x_850_ = l_Lean_MessageData_ofLevel(v_u_748_);
v___x_851_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_851_, 0, v___x_849_);
lean_ctor_set(v___x_851_, 1, v___x_850_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__2(v___x_844_, v___x_851_, v_a_750_, v_a_751_, v_a_752_, v_a_753_);
v___y_852_ = _res.v0;
v___y_853_ = _res.v1;
}
if (v___y_853_ == 0)
{
lean_dec(v___y_852_);
v___y_797_ = v_a_751_;
goto v___jp_796_;
}
else
{
uint8_t v_tag_854_; 
lean_dec_ref_known(v_u_748_, 1);
lean_dec(v_v_749_);
v_tag_854_ = 1;
struct lean_results_1 _res = {v___y_852_, v_tag_854_};
return _res;
}
}
}
}
v___jp_810_:
{
uint8_t v___x_811_; uint8_t v_tag_812_; lean_object* v___x_813_; 
v___x_811_ = 2;
v_tag_812_ = 0;
v___x_813_ = lean_box(v___x_811_);
struct lean_results_1 _res = {v___x_813_, v_tag_812_};
return _res;
}
}
else
{
uint8_t v_tag_855_; 
lean_dec_ref_known(v_u_748_, 1);
lean_dec(v_v_749_);
v_tag_855_ = 1;
struct lean_results_1 _res = {v___y_808_, v_tag_855_};
return _res;
}
}
else
{
uint8_t v___x_856_; uint8_t v_tag_857_; lean_object* v___x_858_; 
lean_dec_ref_known(v_u_748_, 1);
lean_dec(v_v_749_);
v___x_856_ = 2;
v_tag_857_ = 0;
v___x_858_ = lean_box(v___x_856_);
struct lean_results_1 _res = {v___x_858_, v_tag_857_};
return _res;
}
}
else
{
uint8_t v_tag_859_; 
lean_dec_ref_known(v_u_748_, 1);
lean_dec(v_v_749_);
v_tag_859_ = 1;
struct lean_results_1 _res = {v___y_805_, v_tag_859_};
return _res;
}
}
case 0:
{
switch(lean_obj_tag(v_v_749_))
{
case 5:
{
lean_dec_ref_known(v_v_749_, 1);
goto v___jp_784_;
}
case 2:
{
lean_object* v_a_860_; lean_object* v_a_861_; lean_object* v___x_862_; 
v_a_860_ = lean_ctor_get(v_v_749_, 0);
lean_inc(v_a_860_);
v_a_861_ = lean_ctor_get(v_v_749_, 1);
lean_inc(v_a_861_);
lean_dec_ref_known(v_v_749_, 2);
v___x_862_ = lean_is_level_def_eq(v_u_748_, v_a_860_, v_a_750_, v_a_751_, v_a_752_, v_a_753_);
if (lean_ptr_tag(v___x_862_) == 0)
{
lean_object* v_a_863_; uint8_t v___x_864_; 
v_a_863_ = lean_ctor_get(v___x_862_, 0);
lean_inc(v_a_863_);
lean_dec_ref_known(v___x_862_, 1);
v___x_864_ = lean_unbox(v_a_863_);
if (v___x_864_ == 0)
{
uint8_t v___x_865_; 
lean_dec(v_a_861_);
v___x_865_ = lean_unbox(v_a_863_);
lean_dec(v_a_863_);
v_a_756_ = v___x_865_;
goto v___jp_755_;
}
else
{
lean_object* v___x_866_; 
lean_dec(v_a_863_);
v___x_866_ = lean_is_level_def_eq(v_u_748_, v_a_861_, v_a_750_, v_a_751_, v_a_752_, v_a_753_);
if (lean_ptr_tag(v___x_866_) == 0)
{
lean_object* v_a_867_; uint8_t v___x_868_; 
v_a_867_ = lean_ctor_get(v___x_866_, 0);
lean_inc(v_a_867_);
lean_dec_ref_known(v___x_866_, 1);
v___x_868_ = lean_unbox(v_a_867_);
lean_dec(v_a_867_);
v_a_756_ = v___x_868_;
goto v___jp_755_;
}
else
{
lean_object* v_a_869_; uint8_t v_tag_870_; 
v_a_869_ = lean_ctor_get(v___x_866_, 0);
lean_inc(v_a_869_);
lean_dec_ref_known(v___x_866_, 1);
v_tag_870_ = 1;
struct lean_results_1 _res = {v_a_869_, v_tag_870_};
return _res;
}
}
}
else
{
lean_object* v_a_871_; uint8_t v_tag_872_; 
lean_dec(v_a_861_);
v_a_871_ = lean_ctor_get(v___x_862_, 0);
lean_inc(v_a_871_);
lean_dec_ref_known(v___x_862_, 1);
v_tag_872_ = 1;
struct lean_results_1 _res = {v_a_871_, v_tag_872_};
return _res;
}
}
case 3:
{
lean_object* v_a_873_; lean_object* v___x_874_; 
v_a_873_ = lean_ctor_get(v_v_749_, 1);
lean_inc(v_a_873_);
lean_dec_ref_known(v_v_749_, 2);
v___x_874_ = lean_is_level_def_eq(v_u_748_, v_a_873_, v_a_750_, v_a_751_, v_a_752_, v_a_753_);
if (lean_ptr_tag(v___x_874_) == 0)
{
lean_object* v_a_875_; uint8_t v___x_876_; uint8_t v___x_877_; uint8_t v_tag_878_; lean_object* v___x_879_; 
v_a_875_ = lean_ctor_get(v___x_874_, 0);
lean_inc(v_a_875_);
lean_dec_ref_known(v___x_874_, 1);
v___x_876_ = lean_unbox(v_a_875_);
lean_dec(v_a_875_);
v___x_877_ = l_Lean_Bool_toLBool(v___x_876_);
v_tag_878_ = 0;
v___x_879_ = lean_box(v___x_877_);
struct lean_results_1 _res = {v___x_879_, v_tag_878_};
return _res;
}
else
{
lean_object* v_a_880_; uint8_t v_tag_881_; 
v_a_880_ = lean_ctor_get(v___x_874_, 0);
lean_inc(v_a_880_);
lean_dec_ref_known(v___x_874_, 1);
v_tag_881_ = 1;
struct lean_results_1 _res = {v_a_880_, v_tag_881_};
return _res;
}
}
case 1:
{
uint8_t v___x_882_; uint8_t v_tag_883_; lean_object* v___x_884_; 
lean_dec_ref_known(v_v_749_, 1);
v___x_882_ = 0;
v_tag_883_ = 0;
v___x_884_ = lean_box(v___x_882_);
struct lean_results_1 _res = {v___x_884_, v_tag_883_};
return _res;
}
default: 
{
v___y_765_ = v_a_750_;
v___y_766_ = v_a_751_;
v___y_767_ = v_a_752_;
v___y_768_ = v_a_753_;
goto v___jp_764_;
}
}
}
case 1:
{
lean_object* v_a_885_; 
v_a_885_ = lean_ctor_get(v_u_748_, 0);
lean_inc(v_a_885_);
lean_dec_ref_known(v_u_748_, 1);
if (lean_obj_tag(v_v_749_) == 5)
{
lean_dec_ref_known(v_v_749_, 1);
lean_dec(v_a_885_);
goto v___jp_784_;
}
else
{
uint8_t v___x_902_; 
v___x_902_ = l_Lean_Level_isParam(v_v_749_);
if (v___x_902_ == 0)
{
uint8_t v___x_903_; 
v___x_903_ = l_Lean_Level_isMVar(v_a_885_);
if (v___x_903_ == 0)
{
goto v___jp_886_;
}
else
{
uint8_t v___x_904_; 
v___x_904_ = l_Lean_Level_occurs(v_a_885_, v_v_749_);
if (v___x_904_ == 0)
{
goto v___jp_886_;
}
else
{
uint8_t v___x_905_; uint8_t v_tag_906_; lean_object* v___x_907_; 
lean_dec(v_a_885_);
lean_dec(v_v_749_);
v___x_905_ = 2;
v_tag_906_ = 0;
v___x_907_ = lean_box(v___x_905_);
struct lean_results_1 _res = {v___x_907_, v_tag_906_};
return _res;
}
}
}
else
{
uint8_t v___x_908_; uint8_t v_tag_909_; lean_object* v___x_910_; 
lean_dec(v_a_885_);
lean_dec(v_v_749_);
v___x_908_ = 0;
v_tag_909_ = 0;
v___x_910_ = lean_box(v___x_908_);
struct lean_results_1 _res = {v___x_910_, v_tag_909_};
return _res;
}
}
v___jp_886_:
{
lean_object* v___y_887_; uint8_t v___y_888_; 
{
struct lean_results_1 _res = l_Lean_Meta_decLevel_x3f(v_v_749_, v_a_750_, v_a_751_, v_a_752_, v_a_753_);
v___y_887_ = _res.v0;
v___y_888_ = _res.v1;
}
if (v___y_888_ == 0)
{
if (!lean_is_scalar(v___y_887_))
{
lean_object* v_val_892_; lean_object* v___x_893_; 
v_val_892_ = lean_ctor_get(v___y_887_, 0);
lean_inc(v_val_892_);
lean_dec_ref_known(v___y_887_, 1);
v___x_893_ = lean_is_level_def_eq(v_a_885_, v_val_892_, v_a_750_, v_a_751_, v_a_752_, v_a_753_);
if (lean_ptr_tag(v___x_893_) == 0)
{
lean_object* v_a_894_; uint8_t v___x_895_; uint8_t v___x_896_; uint8_t v_tag_897_; lean_object* v___x_898_; 
v_a_894_ = lean_ctor_get(v___x_893_, 0);
lean_inc(v_a_894_);
lean_dec_ref_known(v___x_893_, 1);
v___x_895_ = lean_unbox(v_a_894_);
lean_dec(v_a_894_);
v___x_896_ = l_Lean_Bool_toLBool(v___x_895_);
v_tag_897_ = 0;
v___x_898_ = lean_box(v___x_896_);
struct lean_results_1 _res = {v___x_898_, v_tag_897_};
return _res;
}
else
{
lean_object* v_a_899_; uint8_t v_tag_900_; 
v_a_899_ = lean_ctor_get(v___x_893_, 0);
lean_inc(v_a_899_);
lean_dec_ref_known(v___x_893_, 1);
v_tag_900_ = 1;
struct lean_results_1 _res = {v_a_899_, v_tag_900_};
return _res;
}
}
else
{
uint8_t v___x_889_; uint8_t v_tag_890_; lean_object* v___x_891_; 
lean_dec(v_a_885_);
v___x_889_ = 2;
v_tag_890_ = 0;
v___x_891_ = lean_box(v___x_889_);
struct lean_results_1 _res = {v___x_891_, v_tag_890_};
return _res;
}
}
else
{
uint8_t v_tag_901_; 
lean_dec(v_a_885_);
v_tag_901_ = 1;
struct lean_results_1 _res = {v___y_887_, v_tag_901_};
return _res;
}
}
}
default: 
{
if (lean_obj_tag(v_v_749_) == 5)
{
lean_dec_ref_known(v_v_749_, 1);
lean_dec(v_u_748_);
goto v___jp_784_;
}
else
{
v___y_765_ = v_a_750_;
v___y_766_ = v_a_751_;
v___y_767_ = v_a_752_;
v___y_768_ = v_a_753_;
goto v___jp_764_;
}
}
}
v___jp_755_:
{
uint8_t v___x_757_; uint8_t v_tag_758_; lean_object* v___x_759_; 
v___x_757_ = l_Lean_Bool_toLBool(v_a_756_);
v_tag_758_ = 0;
v___x_759_ = lean_box(v___x_757_);
struct lean_results_1 _res = {v___x_759_, v_tag_758_};
return _res;
}
v___jp_760_:
{
uint8_t v___x_761_; uint8_t v_tag_762_; lean_object* v___x_763_; 
v___x_761_ = 2;
v_tag_762_ = 0;
v___x_763_ = lean_box(v___x_761_);
struct lean_results_1 _res = {v___x_763_, v_tag_762_};
return _res;
}
v___jp_764_:
{
uint8_t v_univApprox_769_; 
v_univApprox_769_ = lean_ctor_get_uint8(v___y_765_, sizeof(void*)*7 + 1);
if (v_univApprox_769_ == 0)
{
lean_dec(v_v_749_);
lean_dec(v_u_748_);
goto v___jp_760_;
}
else
{
lean_object* v___y_770_; uint8_t v___y_771_; 
lean_inc(v_v_749_);
lean_inc(v_u_748_);
{
struct lean_results_1 _res = l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_tryApproxSelfMax(v_u_748_, v_v_749_, v___y_765_, v___y_766_, v___y_767_, v___y_768_);
v___y_770_ = _res.v0;
v___y_771_ = _res.v1;
}
if (v___y_771_ == 0)
{
uint8_t v___x_772_; 
v___x_772_ = lean_unbox(v___y_770_);
lean_dec(v___y_770_);
if (v___x_772_ == 0)
{
lean_object* v___y_773_; uint8_t v___y_774_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_tryApproxMaxMax(v_u_748_, v_v_749_, v___y_765_, v___y_766_, v___y_767_, v___y_768_);
v___y_773_ = _res.v0;
v___y_774_ = _res.v1;
}
if (v___y_774_ == 0)
{
uint8_t v___x_775_; 
v___x_775_ = lean_unbox(v___y_773_);
lean_dec(v___y_773_);
if (v___x_775_ == 0)
{
goto v___jp_760_;
}
else
{
uint8_t v___x_776_; uint8_t v_tag_777_; lean_object* v___x_778_; 
v___x_776_ = 1;
v_tag_777_ = 0;
v___x_778_ = lean_box(v___x_776_);
struct lean_results_1 _res = {v___x_778_, v_tag_777_};
return _res;
}
}
else
{
uint8_t v_tag_779_; 
v_tag_779_ = 1;
struct lean_results_1 _res = {v___y_773_, v_tag_779_};
return _res;
}
}
else
{
uint8_t v___x_780_; uint8_t v_tag_781_; lean_object* v___x_782_; 
lean_dec(v_v_749_);
lean_dec(v_u_748_);
v___x_780_ = 1;
v_tag_781_ = 0;
v___x_782_ = lean_box(v___x_780_);
struct lean_results_1 _res = {v___x_782_, v_tag_781_};
return _res;
}
}
else
{
uint8_t v_tag_783_; 
lean_dec(v_v_749_);
lean_dec(v_u_748_);
v_tag_783_ = 1;
struct lean_results_1 _res = {v___y_770_, v_tag_783_};
return _res;
}
}
}
v___jp_784_:
{
uint8_t v___x_785_; uint8_t v_tag_786_; lean_object* v___x_787_; 
v___x_785_ = 2;
v_tag_786_ = 0;
v___x_787_ = lean_box(v___x_785_);
struct lean_results_1 _res = {v___x_787_, v_tag_786_};
return _res;
}
v___jp_788_:
{
lean_object* v___x_790_; lean_object* v___y_791_; uint8_t v___y_792_; uint8_t v___x_793_; uint8_t v_tag_794_; lean_object* v___x_795_; 
v___x_790_ = l_Lean_Level_mvarId_x21(v_u_748_);
lean_dec(v_u_748_);
{
struct lean_results_1 _res = l_Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1___redArg(v___x_790_, v_v_749_, v___y_789_);
v___y_791_ = _res.v0;
v___y_792_ = _res.v1;
}
lean_dec(v___y_791_);
v___x_793_ = 1;
v_tag_794_ = 0;
v___x_795_ = lean_box(v___x_793_);
struct lean_results_1 _res = {v___x_795_, v_tag_794_};
return _res;
}
v___jp_796_:
{
lean_object* v___x_798_; lean_object* v___y_799_; uint8_t v___y_800_; uint8_t v___x_801_; uint8_t v_tag_802_; lean_object* v___x_803_; 
v___x_798_ = l_Lean_Level_mvarId_x21(v_v_749_);
lean_dec(v_v_749_);
{
struct lean_results_1 _res = l_Lean_assignLevelMVar___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__1___redArg(v___x_798_, v_u_748_, v___y_797_);
v___y_799_ = _res.v0;
v___y_800_ = _res.v1;
}
lean_dec(v___y_799_);
v___x_801_ = 1;
v_tag_802_ = 0;
v___x_803_ = lean_box(v___x_801_);
struct lean_results_1 _res = {v___x_803_, v_tag_802_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solve___boxed(lean_object* v_u_911_, lean_object* v_v_912_, lean_object* v_a_913_, lean_object* v_a_914_, lean_object* v_a_915_, lean_object* v_a_916_, lean_object* v_a_917_){
_start:
{
lean_object* v_res_918_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solve(v_u_911_, v_v_912_, v_a_913_, v_a_914_, v_a_915_, v_a_916_);
v_res_918_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_918_, 0, _res.v0);
}
lean_dec(v_a_916_);
lean_dec_ref(v_a_915_);
lean_dec(v_a_914_);
lean_dec_ref(v_a_913_);
return v_res_918_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateLevelMVars___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__0___redArg(lean_object* v_l_919_, lean_object* v___y_920_){
_start:
{
lean_object* v___x_922_; lean_object* v_mctx_923_; lean_object* v___x_924_; lean_object* v_fst_925_; lean_object* v_snd_926_; lean_object* v___x_927_; lean_object* v_cache_928_; lean_object* v_zetaDeltaFVarIds_929_; lean_object* v_postponed_930_; lean_object* v_diag_931_; lean_object* v___x_933_; uint8_t v_isShared_934_; uint8_t v_isSharedCheck_940_; 
v___x_922_ = lean_st_ref_get(v___y_920_);
v_mctx_923_ = lean_ctor_get(v___x_922_, 0);
lean_inc_ref(v_mctx_923_);
lean_dec(v___x_922_);
v___x_924_ = lean_instantiate_level_mvars(v_mctx_923_, v_l_919_);
v_fst_925_ = lean_ctor_get(v___x_924_, 0);
lean_inc(v_fst_925_);
v_snd_926_ = lean_ctor_get(v___x_924_, 1);
lean_inc(v_snd_926_);
lean_dec_ref(v___x_924_);
v___x_927_ = lean_st_ref_take(v___y_920_);
v_cache_928_ = lean_ctor_get(v___x_927_, 1);
v_zetaDeltaFVarIds_929_ = lean_ctor_get(v___x_927_, 2);
v_postponed_930_ = lean_ctor_get(v___x_927_, 3);
v_diag_931_ = lean_ctor_get(v___x_927_, 4);
v_isSharedCheck_940_ = !lean_is_exclusive(v___x_927_);
if (v_isSharedCheck_940_ == 0)
{
lean_object* v_unused_941_; 
v_unused_941_ = lean_ctor_get(v___x_927_, 0);
lean_dec(v_unused_941_);
v___x_933_ = v___x_927_;
v_isShared_934_ = v_isSharedCheck_940_;
goto v_resetjp_932_;
}
else
{
lean_inc(v_diag_931_);
lean_inc(v_postponed_930_);
lean_inc(v_zetaDeltaFVarIds_929_);
lean_inc(v_cache_928_);
lean_dec(v___x_927_);
v___x_933_ = lean_box(0);
v_isShared_934_ = v_isSharedCheck_940_;
goto v_resetjp_932_;
}
v_resetjp_932_:
{
lean_object* v___x_936_; 
if (v_isShared_934_ == 0)
{
lean_ctor_set(v___x_933_, 0, v_fst_925_);
v___x_936_ = v___x_933_;
goto v_reusejp_935_;
}
else
{
lean_object* v_reuseFailAlloc_939_; 
v_reuseFailAlloc_939_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_939_, 0, v_fst_925_);
lean_ctor_set(v_reuseFailAlloc_939_, 1, v_cache_928_);
lean_ctor_set(v_reuseFailAlloc_939_, 2, v_zetaDeltaFVarIds_929_);
lean_ctor_set(v_reuseFailAlloc_939_, 3, v_postponed_930_);
lean_ctor_set(v_reuseFailAlloc_939_, 4, v_diag_931_);
v___x_936_ = v_reuseFailAlloc_939_;
goto v_reusejp_935_;
}
v_reusejp_935_:
{
lean_object* v___x_937_; uint8_t v_tag_938_; 
v___x_937_ = lean_st_ref_put(v___y_920_, v___x_936_);
v_tag_938_ = 0;
struct lean_results_1 _res = {v_snd_926_, v_tag_938_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateLevelMVars___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__0___redArg___boxed(lean_object* v_l_942_, lean_object* v___y_943_, lean_object* v___y_944_){
_start:
{
lean_object* v_res_945_; 
{
struct lean_results_1 _res = l_Lean_instantiateLevelMVars___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__0___redArg(v_l_942_, v___y_943_);
v_res_945_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_945_, 0, _res.v0);
}
lean_dec(v___y_943_);
return v_res_945_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateLevelMVars___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__0(lean_object* v_l_946_, lean_object* v___y_947_, lean_object* v___y_948_, lean_object* v___y_949_, lean_object* v___y_950_){
_start:
{
return l_Lean_instantiateLevelMVars___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__0___redArg(v_l_946_, v___y_948_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateLevelMVars___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__0___boxed(lean_object* v_l_954_, lean_object* v___y_955_, lean_object* v___y_956_, lean_object* v___y_957_, lean_object* v___y_958_, lean_object* v___y_959_){
_start:
{
lean_object* v_res_960_; 
{
struct lean_results_1 _res = l_Lean_instantiateLevelMVars___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__0(v_l_954_, v___y_955_, v___y_956_, v___y_957_, v___y_958_);
v_res_960_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_960_, 0, _res.v0);
}
lean_dec(v___y_958_);
lean_dec_ref(v___y_957_);
lean_dec(v___y_956_);
lean_dec_ref(v___y_955_);
return v_res_960_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_961_; lean_object* v___x_962_; lean_object* v___x_963_; 
v___x_961_ = lean_unsigned_to_nat(32u);
v___x_962_ = lean_mk_empty_array_with_capacity(v___x_961_);
v___x_963_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_963_, 0, v___x_962_);
return v___x_963_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__1___redArg___closed__1(void){
_start:
{
size_t v___x_964_; lean_object* v___x_965_; lean_object* v___x_966_; lean_object* v___x_967_; lean_object* v___x_968_; lean_object* v___x_969_; 
v___x_964_ = ((size_t)5ULL);
v___x_965_ = lean_unsigned_to_nat(0u);
v___x_966_ = lean_unsigned_to_nat(32u);
v___x_967_ = lean_mk_empty_array_with_capacity(v___x_966_);
v___x_968_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__1___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__1___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__1___redArg___closed__0);
v___x_969_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_969_, 0, v___x_968_);
lean_ctor_set(v___x_969_, 1, v___x_967_);
lean_ctor_set(v___x_969_, 2, v___x_965_);
lean_ctor_set(v___x_969_, 3, v___x_965_);
lean_ctor_set_usize(v___x_969_, 4, v___x_964_);
return v___x_969_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__1___redArg(lean_object* v___y_970_){
_start:
{
lean_object* v___x_972_; lean_object* v_traceState_973_; lean_object* v_traces_974_; lean_object* v___x_975_; lean_object* v_traceState_976_; lean_object* v_env_977_; lean_object* v_nextMacroScope_978_; lean_object* v_ngen_979_; lean_object* v_auxDeclNGen_980_; lean_object* v_cache_981_; lean_object* v_recordedDeps_982_; lean_object* v_messages_983_; lean_object* v_infoState_984_; lean_object* v_snapshotTasks_985_; lean_object* v___x_987_; uint8_t v_isShared_988_; uint8_t v_isSharedCheck_1004_; 
v___x_972_ = lean_st_ref_get(v___y_970_);
v_traceState_973_ = lean_ctor_get(v___x_972_, 4);
lean_inc_ref(v_traceState_973_);
lean_dec(v___x_972_);
v_traces_974_ = lean_ctor_get(v_traceState_973_, 0);
lean_inc_ref(v_traces_974_);
lean_dec_ref(v_traceState_973_);
v___x_975_ = lean_st_ref_take(v___y_970_);
v_traceState_976_ = lean_ctor_get(v___x_975_, 4);
v_env_977_ = lean_ctor_get(v___x_975_, 0);
v_nextMacroScope_978_ = lean_ctor_get(v___x_975_, 1);
v_ngen_979_ = lean_ctor_get(v___x_975_, 2);
v_auxDeclNGen_980_ = lean_ctor_get(v___x_975_, 3);
v_cache_981_ = lean_ctor_get(v___x_975_, 5);
v_recordedDeps_982_ = lean_ctor_get(v___x_975_, 6);
v_messages_983_ = lean_ctor_get(v___x_975_, 7);
v_infoState_984_ = lean_ctor_get(v___x_975_, 8);
v_snapshotTasks_985_ = lean_ctor_get(v___x_975_, 9);
v_isSharedCheck_1004_ = !lean_is_exclusive(v___x_975_);
if (v_isSharedCheck_1004_ == 0)
{
v___x_987_ = v___x_975_;
v_isShared_988_ = v_isSharedCheck_1004_;
goto v_resetjp_986_;
}
else
{
lean_inc(v_snapshotTasks_985_);
lean_inc(v_infoState_984_);
lean_inc(v_messages_983_);
lean_inc(v_recordedDeps_982_);
lean_inc(v_cache_981_);
lean_inc(v_traceState_976_);
lean_inc(v_auxDeclNGen_980_);
lean_inc(v_ngen_979_);
lean_inc(v_nextMacroScope_978_);
lean_inc(v_env_977_);
lean_dec(v___x_975_);
v___x_987_ = lean_box(0);
v_isShared_988_ = v_isSharedCheck_1004_;
goto v_resetjp_986_;
}
v_resetjp_986_:
{
uint64_t v_tid_989_; lean_object* v___x_991_; uint8_t v_isShared_992_; uint8_t v_isSharedCheck_1002_; 
v_tid_989_ = lean_ctor_get_uint64(v_traceState_976_, sizeof(void*)*1);
v_isSharedCheck_1002_ = !lean_is_exclusive(v_traceState_976_);
if (v_isSharedCheck_1002_ == 0)
{
lean_object* v_unused_1003_; 
v_unused_1003_ = lean_ctor_get(v_traceState_976_, 0);
lean_dec(v_unused_1003_);
v___x_991_ = v_traceState_976_;
v_isShared_992_ = v_isSharedCheck_1002_;
goto v_resetjp_990_;
}
else
{
lean_dec(v_traceState_976_);
v___x_991_ = lean_box(0);
v_isShared_992_ = v_isSharedCheck_1002_;
goto v_resetjp_990_;
}
v_resetjp_990_:
{
lean_object* v___x_993_; lean_object* v___x_995_; 
v___x_993_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__1___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__1___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__1___redArg___closed__1);
if (v_isShared_992_ == 0)
{
lean_ctor_set(v___x_991_, 0, v___x_993_);
v___x_995_ = v___x_991_;
goto v_reusejp_994_;
}
else
{
lean_object* v_reuseFailAlloc_1001_; 
v_reuseFailAlloc_1001_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1001_, 0, v___x_993_);
lean_ctor_set_uint64(v_reuseFailAlloc_1001_, sizeof(void*)*1, v_tid_989_);
v___x_995_ = v_reuseFailAlloc_1001_;
goto v_reusejp_994_;
}
v_reusejp_994_:
{
lean_object* v___x_997_; 
if (v_isShared_988_ == 0)
{
lean_ctor_set(v___x_987_, 4, v___x_995_);
v___x_997_ = v___x_987_;
goto v_reusejp_996_;
}
else
{
lean_object* v_reuseFailAlloc_1000_; 
v_reuseFailAlloc_1000_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1000_, 0, v_env_977_);
lean_ctor_set(v_reuseFailAlloc_1000_, 1, v_nextMacroScope_978_);
lean_ctor_set(v_reuseFailAlloc_1000_, 2, v_ngen_979_);
lean_ctor_set(v_reuseFailAlloc_1000_, 3, v_auxDeclNGen_980_);
lean_ctor_set(v_reuseFailAlloc_1000_, 4, v___x_995_);
lean_ctor_set(v_reuseFailAlloc_1000_, 5, v_cache_981_);
lean_ctor_set(v_reuseFailAlloc_1000_, 6, v_recordedDeps_982_);
lean_ctor_set(v_reuseFailAlloc_1000_, 7, v_messages_983_);
lean_ctor_set(v_reuseFailAlloc_1000_, 8, v_infoState_984_);
lean_ctor_set(v_reuseFailAlloc_1000_, 9, v_snapshotTasks_985_);
v___x_997_ = v_reuseFailAlloc_1000_;
goto v_reusejp_996_;
}
v_reusejp_996_:
{
lean_object* v___x_998_; uint8_t v_tag_999_; 
v___x_998_ = lean_st_ref_put(v___y_970_, v___x_997_);
v_tag_999_ = 0;
struct lean_results_1 _res = {v_traces_974_, v_tag_999_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__1___redArg___boxed(lean_object* v___y_1005_, lean_object* v___y_1006_){
_start:
{
lean_object* v_res_1007_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__1___redArg(v___y_1005_);
v_res_1007_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1007_, 0, _res.v0);
}
lean_dec(v___y_1005_);
return v_res_1007_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__1(lean_object* v___y_1008_, lean_object* v___y_1009_, lean_object* v___y_1010_, lean_object* v___y_1011_){
_start:
{
return l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__1___redArg(v___y_1011_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__1___boxed(lean_object* v___y_1015_, lean_object* v___y_1016_, lean_object* v___y_1017_, lean_object* v___y_1018_, lean_object* v___y_1019_){
_start:
{
lean_object* v_res_1020_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__1(v___y_1015_, v___y_1016_, v___y_1017_, v___y_1018_);
v_res_1020_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1020_, 0, _res.v0);
}
lean_dec(v___y_1018_);
lean_dec_ref(v___y_1017_);
lean_dec(v___y_1016_);
lean_dec_ref(v___y_1015_);
return v_res_1020_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__2(lean_object* v_o_1021_, lean_object* v_k_1022_, uint8_t v_v_1023_){
_start:
{
lean_object* v_map_1024_; uint8_t v_hasTrace_1025_; lean_object* v___x_1027_; uint8_t v_isShared_1028_; uint8_t v_isSharedCheck_1039_; 
v_map_1024_ = lean_ctor_get(v_o_1021_, 0);
v_hasTrace_1025_ = lean_ctor_get_uint8(v_o_1021_, sizeof(void*)*1);
v_isSharedCheck_1039_ = !lean_is_exclusive(v_o_1021_);
if (v_isSharedCheck_1039_ == 0)
{
v___x_1027_ = v_o_1021_;
v_isShared_1028_ = v_isSharedCheck_1039_;
goto v_resetjp_1026_;
}
else
{
lean_inc(v_map_1024_);
lean_dec(v_o_1021_);
v___x_1027_ = lean_box(0);
v_isShared_1028_ = v_isSharedCheck_1039_;
goto v_resetjp_1026_;
}
v_resetjp_1026_:
{
lean_object* v___x_1029_; lean_object* v___x_1030_; 
v___x_1029_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_1029_, 0, v_v_1023_);
lean_inc(v_k_1022_);
v___x_1030_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_1022_, v___x_1029_, v_map_1024_);
if (v_hasTrace_1025_ == 0)
{
lean_object* v___x_1031_; uint8_t v___x_1032_; lean_object* v___x_1034_; 
v___x_1031_ = ((lean_object*)(l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__9));
v___x_1032_ = l_Lean_Name_isPrefixOf(v___x_1031_, v_k_1022_);
lean_dec(v_k_1022_);
if (v_isShared_1028_ == 0)
{
lean_ctor_set(v___x_1027_, 0, v___x_1030_);
v___x_1034_ = v___x_1027_;
goto v_reusejp_1033_;
}
else
{
lean_object* v_reuseFailAlloc_1035_; 
v_reuseFailAlloc_1035_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1035_, 0, v___x_1030_);
v___x_1034_ = v_reuseFailAlloc_1035_;
goto v_reusejp_1033_;
}
v_reusejp_1033_:
{
lean_ctor_set_uint8(v___x_1034_, sizeof(void*)*1, v___x_1032_);
return v___x_1034_;
}
}
else
{
lean_object* v___x_1037_; 
lean_dec(v_k_1022_);
if (v_isShared_1028_ == 0)
{
lean_ctor_set(v___x_1027_, 0, v___x_1030_);
v___x_1037_ = v___x_1027_;
goto v_reusejp_1036_;
}
else
{
lean_object* v_reuseFailAlloc_1038_; 
v_reuseFailAlloc_1038_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1038_, 0, v___x_1030_);
lean_ctor_set_uint8(v_reuseFailAlloc_1038_, sizeof(void*)*1, v_hasTrace_1025_);
v___x_1037_ = v_reuseFailAlloc_1038_;
goto v_reusejp_1036_;
}
v_reusejp_1036_:
{
return v___x_1037_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__2___boxed(lean_object* v_o_1040_, lean_object* v_k_1041_, lean_object* v_v_1042_){
_start:
{
uint8_t v_v_boxed_1043_; lean_object* v_res_1044_; 
v_v_boxed_1043_ = lean_unbox(v_v_1042_);
v_res_1044_ = l_Lean_Options_set___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__2(v_o_1040_, v_k_1041_, v_v_boxed_1043_);
return v_res_1044_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__3(lean_object* v_opts_1045_, lean_object* v_opt_1046_){
_start:
{
lean_object* v_name_1047_; lean_object* v_defValue_1048_; lean_object* v_map_1049_; lean_object* v___x_1050_; 
v_name_1047_ = lean_ctor_get(v_opt_1046_, 0);
v_defValue_1048_ = lean_ctor_get(v_opt_1046_, 1);
v_map_1049_ = lean_ctor_get(v_opts_1045_, 0);
v___x_1050_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1049_, v_name_1047_);
if (!lean_is_scalar(v___x_1050_))
{
lean_object* v_val_1051_; 
v_val_1051_ = lean_ctor_get(v___x_1050_, 0);
lean_inc(v_val_1051_);
lean_dec_ref_known(v___x_1050_, 1);
if (lean_obj_tag(v_val_1051_) == 3)
{
lean_object* v_v_1052_; 
v_v_1052_ = lean_ctor_get(v_val_1051_, 0);
lean_inc(v_v_1052_);
lean_dec_ref_known(v_val_1051_, 1);
return v_v_1052_;
}
else
{
lean_dec(v_val_1051_);
lean_inc(v_defValue_1048_);
return v_defValue_1048_;
}
}
else
{
lean_inc(v_defValue_1048_);
return v_defValue_1048_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__3___boxed(lean_object* v_opts_1053_, lean_object* v_opt_1054_){
_start:
{
lean_object* v_res_1055_; 
v_res_1055_ = l_Lean_Option_get___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__3(v_opts_1053_, v_opt_1054_);
lean_dec_ref(v_opt_1054_);
lean_dec_ref(v_opts_1053_);
return v_res_1055_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__4(lean_object* v_opts_1056_, lean_object* v_opt_1057_){
_start:
{
lean_object* v_name_1058_; lean_object* v_defValue_1059_; lean_object* v_map_1060_; lean_object* v___x_1061_; 
v_name_1058_ = lean_ctor_get(v_opt_1057_, 0);
v_defValue_1059_ = lean_ctor_get(v_opt_1057_, 1);
v_map_1060_ = lean_ctor_get(v_opts_1056_, 0);
v___x_1061_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1060_, v_name_1058_);
if (!lean_is_scalar(v___x_1061_))
{
lean_object* v_val_1063_; 
v_val_1063_ = lean_ctor_get(v___x_1061_, 0);
lean_inc(v_val_1063_);
lean_dec_ref_known(v___x_1061_, 1);
if (lean_obj_tag(v_val_1063_) == 1)
{
uint8_t v_v_1064_; 
v_v_1064_ = lean_ctor_get_uint8(v_val_1063_, 0);
lean_dec_ref_known(v_val_1063_, 0);
return v_v_1064_;
}
else
{
uint8_t v___x_1065_; 
lean_dec(v_val_1063_);
v___x_1065_ = lean_unbox(v_defValue_1059_);
return v___x_1065_;
}
}
else
{
uint8_t v___x_1062_; 
v___x_1062_ = lean_unbox(v_defValue_1059_);
return v___x_1062_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__4___boxed(lean_object* v_opts_1066_, lean_object* v_opt_1067_){
_start:
{
uint8_t v_res_1068_; lean_object* v_r_1069_; 
v_res_1068_ = l_Lean_Option_get___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__4(v_opts_1066_, v_opt_1067_);
lean_dec_ref(v_opt_1067_);
lean_dec_ref(v_opts_1066_);
v_r_1069_ = lean_box(v_res_1068_);
return v_r_1069_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_isLevelDefEqAuxImpl___lam__0(uint8_t v___x_1070_, lean_object* v___x_1071_, lean_object* v___x_1072_, lean_object* v_lhs_1073_, lean_object* v_rhs_1074_, uint8_t v___x_1075_, lean_object* v___y_1076_, lean_object* v___y_1077_, lean_object* v___y_1078_, lean_object* v___y_1079_){
_start:
{
if (v___x_1070_ == 0)
{
lean_object* v___y_1111_; uint8_t v___y_1112_; lean_object* v___y_1113_; uint8_t v___y_1114_; lean_object* v___y_1116_; lean_object* v___y_1117_; uint8_t v___y_1156_; uint8_t v___x_1161_; 
lean_inc(v_lhs_1073_);
{
struct lean_results_1 _res = l_Lean_instantiateLevelMVars___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__0___redArg(v_lhs_1073_, v___y_1077_);
v___y_1111_ = _res.v0;
v___y_1112_ = _res.v1;
}
lean_inc(v_rhs_1074_);
{
struct lean_results_1 _res = l_Lean_instantiateLevelMVars___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__0___redArg(v_rhs_1074_, v___y_1077_);
v___y_1113_ = _res.v0;
v___y_1114_ = _res.v1;
}
v___x_1161_ = l_Lean_Level_hasMVar(v___y_1111_);
if (v___x_1161_ == 0)
{
uint8_t v___x_1162_; 
v___x_1162_ = l_Lean_Level_hasMVar(v___y_1113_);
if (v___x_1162_ == 0)
{
uint8_t v___x_1163_; uint8_t v_tag_1164_; lean_object* v___x_1165_; 
lean_dec(v_rhs_1074_);
lean_dec(v_lhs_1073_);
lean_dec_ref(v___x_1072_);
lean_dec_ref(v___x_1071_);
v___x_1163_ = lean_level_is_equiv(v___y_1111_, v___y_1113_);
lean_dec(v___y_1113_);
lean_dec(v___y_1111_);
v_tag_1164_ = 0;
v___x_1165_ = lean_box(v___x_1163_);
struct lean_results_1 _res = {v___x_1165_, v_tag_1164_};
return _res;
}
else
{
v___y_1156_ = v___x_1162_;
goto v___jp_1155_;
}
}
else
{
v___y_1156_ = v___x_1075_;
goto v___jp_1155_;
}
v___jp_1115_:
{
uint8_t v___x_1118_; 
v___x_1118_ = lean_level_eq(v_rhs_1074_, v___y_1117_);
if (v___x_1118_ == 0)
{
lean_object* v___x_1119_; 
lean_dec(v_rhs_1074_);
lean_dec(v_lhs_1073_);
lean_dec_ref(v___x_1072_);
lean_dec_ref(v___x_1071_);
v___x_1119_ = lean_is_level_def_eq(v___y_1116_, v___y_1117_, v___y_1076_, v___y_1077_, v___y_1078_, v___y_1079_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1119_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1119_);
lean_dec_ref(v___x_1119_);
return _res;
}
else
{
lean_object* v___y_1120_; uint8_t v___y_1121_; 
lean_dec(v___y_1117_);
lean_dec(v___y_1116_);
lean_inc(v_rhs_1074_);
lean_inc(v_lhs_1073_);
{
struct lean_results_1 _res = l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solve(v_lhs_1073_, v_rhs_1074_, v___y_1076_, v___y_1077_, v___y_1078_, v___y_1079_);
v___y_1120_ = _res.v0;
v___y_1121_ = _res.v1;
}
if (v___y_1121_ == 0)
{
uint8_t v___x_1122_; uint8_t v___x_1123_; uint8_t v___x_1124_; 
v___x_1122_ = 2;
v___x_1123_ = lean_unbox(v___y_1120_);
v___x_1124_ = l_Lean_instBEqLBool_beq(v___x_1123_, v___x_1122_);
if (v___x_1124_ == 0)
{
uint8_t v___x_1125_; uint8_t v___x_1126_; uint8_t v___x_1127_; uint8_t v_tag_1128_; lean_object* v___x_1129_; 
lean_dec(v_rhs_1074_);
lean_dec(v_lhs_1073_);
lean_dec_ref(v___x_1072_);
lean_dec_ref(v___x_1071_);
v___x_1125_ = 1;
v___x_1126_ = lean_unbox(v___y_1120_);
lean_dec(v___y_1120_);
v___x_1127_ = l_Lean_instBEqLBool_beq(v___x_1126_, v___x_1125_);
v_tag_1128_ = 0;
v___x_1129_ = lean_box(v___x_1127_);
struct lean_results_1 _res = {v___x_1129_, v_tag_1128_};
return _res;
}
else
{
lean_object* v___y_1130_; uint8_t v___y_1131_; 
lean_dec(v___y_1120_);
lean_inc(v_lhs_1073_);
lean_inc(v_rhs_1074_);
{
struct lean_results_1 _res = l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solve(v_rhs_1074_, v_lhs_1073_, v___y_1076_, v___y_1077_, v___y_1078_, v___y_1079_);
v___y_1130_ = _res.v0;
v___y_1131_ = _res.v1;
}
if (v___y_1131_ == 0)
{
uint8_t v___x_1132_; uint8_t v___x_1133_; 
v___x_1132_ = lean_unbox(v___y_1130_);
v___x_1133_ = l_Lean_instBEqLBool_beq(v___x_1132_, v___x_1122_);
if (v___x_1133_ == 0)
{
uint8_t v___x_1134_; uint8_t v___x_1135_; uint8_t v___x_1136_; uint8_t v_tag_1137_; lean_object* v___x_1138_; 
lean_dec(v_rhs_1074_);
lean_dec(v_lhs_1073_);
lean_dec_ref(v___x_1072_);
lean_dec_ref(v___x_1071_);
v___x_1134_ = 1;
v___x_1135_ = lean_unbox(v___y_1130_);
lean_dec(v___y_1130_);
v___x_1136_ = l_Lean_instBEqLBool_beq(v___x_1135_, v___x_1134_);
v_tag_1137_ = 0;
v___x_1138_ = lean_box(v___x_1136_);
struct lean_results_1 _res = {v___x_1138_, v_tag_1137_};
return _res;
}
else
{
lean_object* v___y_1139_; uint8_t v___y_1140_; 
lean_dec(v___y_1130_);
lean_inc(v_lhs_1073_);
{
struct lean_results_1 _res = l_Lean_Meta_hasAssignableLevelMVar(v_lhs_1073_, v___y_1076_, v___y_1077_, v___y_1078_, v___y_1079_);
v___y_1139_ = _res.v0;
v___y_1140_ = _res.v1;
}
if (v___y_1140_ == 0)
{
uint8_t v___x_1141_; 
v___x_1141_ = lean_unbox(v___y_1139_);
lean_dec(v___y_1139_);
if (v___x_1141_ == 0)
{
lean_object* v___y_1142_; uint8_t v___y_1143_; 
lean_inc(v_rhs_1074_);
{
struct lean_results_1 _res = l_Lean_Meta_hasAssignableLevelMVar(v_rhs_1074_, v___y_1076_, v___y_1077_, v___y_1078_, v___y_1079_);
v___y_1142_ = _res.v0;
v___y_1143_ = _res.v1;
}
if (v___y_1143_ == 0)
{
uint8_t v___x_1144_; 
v___x_1144_ = lean_unbox(v___y_1142_);
lean_dec(v___y_1142_);
if (v___x_1144_ == 0)
{
lean_object* v___x_1145_; uint8_t v_isDefEqStuckEx_1146_; 
v___x_1145_ = l_Lean_Meta_Context_config(v___y_1076_);
v_isDefEqStuckEx_1146_ = lean_ctor_get_uint8(v___x_1145_, 4);
lean_dec_ref(v___x_1145_);
if (v_isDefEqStuckEx_1146_ == 0)
{
uint8_t v_tag_1147_; lean_object* v___x_1148_; 
lean_dec(v_rhs_1074_);
lean_dec(v_lhs_1073_);
lean_dec_ref(v___x_1072_);
lean_dec_ref(v___x_1071_);
v_tag_1147_ = 0;
v___x_1148_ = lean_box(v___x_1070_);
struct lean_results_1 _res = {v___x_1148_, v_tag_1147_};
return _res;
}
else
{
uint8_t v___x_1149_; 
v___x_1149_ = l_Lean_Level_isMVar(v_lhs_1073_);
if (v___x_1149_ == 0)
{
uint8_t v___x_1150_; 
v___x_1150_ = l_Lean_Level_isMVar(v_rhs_1074_);
if (v___x_1150_ == 0)
{
uint8_t v_tag_1151_; lean_object* v___x_1152_; 
lean_dec(v_rhs_1074_);
lean_dec(v_lhs_1073_);
lean_dec_ref(v___x_1072_);
lean_dec_ref(v___x_1071_);
v_tag_1151_ = 0;
v___x_1152_ = lean_box(v___x_1150_);
struct lean_results_1 _res = {v___x_1152_, v_tag_1151_};
return _res;
}
else
{
goto v___jp_1081_;
}
}
else
{
goto v___jp_1081_;
}
}
}
else
{
lean_dec_ref(v___x_1072_);
lean_dec_ref(v___x_1071_);
goto v___jp_1105_;
}
}
else
{
lean_dec(v_rhs_1074_);
lean_dec(v_lhs_1073_);
lean_dec_ref(v___x_1072_);
lean_dec_ref(v___x_1071_);
struct lean_results_1 _res = {v___y_1142_, v___y_1143_};
return _res;
}
}
else
{
lean_dec_ref(v___x_1072_);
lean_dec_ref(v___x_1071_);
goto v___jp_1105_;
}
}
else
{
lean_dec(v_rhs_1074_);
lean_dec(v_lhs_1073_);
lean_dec_ref(v___x_1072_);
lean_dec_ref(v___x_1071_);
struct lean_results_1 _res = {v___y_1139_, v___y_1140_};
return _res;
}
}
}
else
{
uint8_t v_tag_1153_; 
lean_dec(v_rhs_1074_);
lean_dec(v_lhs_1073_);
lean_dec_ref(v___x_1072_);
lean_dec_ref(v___x_1071_);
v_tag_1153_ = 1;
struct lean_results_1 _res = {v___y_1130_, v_tag_1153_};
return _res;
}
}
}
else
{
uint8_t v_tag_1154_; 
lean_dec(v_rhs_1074_);
lean_dec(v_lhs_1073_);
lean_dec_ref(v___x_1072_);
lean_dec_ref(v___x_1071_);
v_tag_1154_ = 1;
struct lean_results_1 _res = {v___y_1120_, v_tag_1154_};
return _res;
}
}
}
v___jp_1155_:
{
lean_object* v___x_1157_; lean_object* v___x_1158_; uint8_t v___x_1159_; 
v___x_1157_ = l_Lean_Level_normalize(v___y_1111_);
lean_dec(v___y_1111_);
v___x_1158_ = l_Lean_Level_normalize(v___y_1113_);
lean_dec(v___y_1113_);
v___x_1159_ = lean_level_eq(v_lhs_1073_, v___x_1157_);
if (v___x_1159_ == 0)
{
if (v___y_1156_ == 0)
{
v___y_1116_ = v___x_1157_;
v___y_1117_ = v___x_1158_;
goto v___jp_1115_;
}
else
{
lean_object* v___x_1160_; 
lean_dec(v_rhs_1074_);
lean_dec(v_lhs_1073_);
lean_dec_ref(v___x_1072_);
lean_dec_ref(v___x_1071_);
v___x_1160_ = lean_is_level_def_eq(v___x_1157_, v___x_1158_, v___y_1076_, v___y_1077_, v___y_1078_, v___y_1079_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1160_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1160_);
lean_dec_ref(v___x_1160_);
return _res;
}
}
else
{
v___y_1116_ = v___x_1157_;
v___y_1117_ = v___x_1158_;
goto v___jp_1115_;
}
}
}
else
{
lean_object* v___x_1166_; lean_object* v___x_1167_; uint8_t v___x_1168_; uint8_t v_tag_1169_; lean_object* v___x_1170_; 
lean_dec_ref(v___x_1072_);
lean_dec_ref(v___x_1071_);
v___x_1166_ = l_Lean_Level_getOffset(v_lhs_1073_);
lean_dec(v_lhs_1073_);
v___x_1167_ = l_Lean_Level_getOffset(v_rhs_1074_);
lean_dec(v_rhs_1074_);
v___x_1168_ = lean_nat_dec_eq(v___x_1166_, v___x_1167_);
lean_dec(v___x_1167_);
lean_dec(v___x_1166_);
v_tag_1169_ = 0;
v___x_1170_ = lean_box(v___x_1168_);
struct lean_results_1 _res = {v___x_1170_, v_tag_1169_};
return _res;
}
v___jp_1081_:
{
lean_object* v_toCold_1082_; lean_object* v_options_1083_; uint8_t v_hasTrace_1084_; 
v_toCold_1082_ = lean_ctor_get(v___y_1078_, 0);
v_options_1083_ = lean_ctor_get(v_toCold_1082_, 2);
v_hasTrace_1084_ = lean_ctor_get_uint8(v_options_1083_, sizeof(void*)*1);
if (v_hasTrace_1084_ == 0)
{
lean_dec(v_rhs_1074_);
lean_dec(v_lhs_1073_);
lean_dec_ref(v___x_1072_);
lean_dec_ref(v___x_1071_);
return l_Lean_Meta_throwIsDefEqStuck___redArg();
}
else
{
lean_object* v_inheritedTraceOptions_1087_; lean_object* v___x_1088_; lean_object* v___x_1089_; lean_object* v___x_1090_; lean_object* v___x_1091_; uint8_t v___x_1092_; 
v_inheritedTraceOptions_1087_ = lean_ctor_get(v_toCold_1082_, 11);
v___x_1088_ = ((lean_object*)(l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_postponeIsLevelDefEq___closed__0));
v___x_1089_ = l_Lean_Name_mkStr3(v___x_1071_, v___x_1072_, v___x_1088_);
v___x_1090_ = ((lean_object*)(l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__9));
lean_inc(v___x_1089_);
v___x_1091_ = l_Lean_Name_append(v___x_1090_, v___x_1089_);
v___x_1092_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1087_, v_options_1083_, v___x_1091_);
lean_dec(v___x_1091_);
if (v___x_1092_ == 0)
{
lean_dec(v___x_1089_);
lean_dec(v_rhs_1074_);
lean_dec(v_lhs_1073_);
return l_Lean_Meta_throwIsDefEqStuck___redArg();
}
else
{
lean_object* v___x_1095_; lean_object* v___x_1096_; lean_object* v___x_1097_; lean_object* v___x_1098_; lean_object* v___x_1099_; lean_object* v___y_1100_; uint8_t v___y_1101_; 
v___x_1095_ = l_Lean_MessageData_ofLevel(v_lhs_1073_);
v___x_1096_ = lean_obj_once(&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_postponeIsLevelDefEq___closed__4, &l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_postponeIsLevelDefEq___closed__4_once, _init_l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_postponeIsLevelDefEq___closed__4);
v___x_1097_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1097_, 0, v___x_1095_);
lean_ctor_set(v___x_1097_, 1, v___x_1096_);
v___x_1098_ = l_Lean_MessageData_ofLevel(v_rhs_1074_);
v___x_1099_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1099_, 0, v___x_1097_);
lean_ctor_set(v___x_1099_, 1, v___x_1098_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__2(v___x_1089_, v___x_1099_, v___y_1076_, v___y_1077_, v___y_1078_, v___y_1079_);
v___y_1100_ = _res.v0;
v___y_1101_ = _res.v1;
}
if (v___y_1101_ == 0)
{
lean_dec(v___y_1100_);
return l_Lean_Meta_throwIsDefEqStuck___redArg();
}
else
{
uint8_t v_tag_1104_; 
v_tag_1104_ = 1;
struct lean_results_1 _res = {v___y_1100_, v_tag_1104_};
return _res;
}
}
}
}
v___jp_1105_:
{
lean_object* v___y_1106_; uint8_t v___y_1107_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_postponeIsLevelDefEq(v_lhs_1073_, v_rhs_1074_, v___y_1076_, v___y_1077_, v___y_1078_, v___y_1079_);
v___y_1106_ = _res.v0;
v___y_1107_ = _res.v1;
}
if (v___y_1107_ == 0)
{
uint8_t v_tag_1108_; lean_object* v___x_1109_; 
lean_dec(v___y_1106_);
v_tag_1108_ = 0;
v___x_1109_ = lean_box(v___x_1075_);
struct lean_results_1 _res = {v___x_1109_, v_tag_1108_};
return _res;
}
else
{
uint8_t v_tag_1110_; 
v_tag_1110_ = 1;
struct lean_results_1 _res = {v___y_1106_, v_tag_1110_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isLevelDefEqAuxImpl___lam__0___boxed(lean_object* v___x_1171_, lean_object* v___x_1172_, lean_object* v___x_1173_, lean_object* v_lhs_1174_, lean_object* v_rhs_1175_, lean_object* v___x_1176_, lean_object* v___y_1177_, lean_object* v___y_1178_, lean_object* v___y_1179_, lean_object* v___y_1180_, lean_object* v___y_1181_){
_start:
{
uint8_t v___x_12124__boxed_1182_; uint8_t v___x_12127__boxed_1183_; lean_object* v_res_1184_; 
v___x_12124__boxed_1182_ = lean_unbox(v___x_1171_);
v___x_12127__boxed_1183_ = lean_unbox(v___x_1176_);
{
struct lean_results_1 _res = l_Lean_Meta_isLevelDefEqAuxImpl___lam__0(v___x_12124__boxed_1182_, v___x_1172_, v___x_1173_, v_lhs_1174_, v_rhs_1175_, v___x_12127__boxed_1183_, v___y_1177_, v___y_1178_, v___y_1179_, v___y_1180_);
v_res_1184_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1184_, 0, _res.v0);
}
lean_dec(v___y_1180_);
lean_dec_ref(v___y_1179_);
lean_dec(v___y_1178_);
lean_dec_ref(v___y_1177_);
return v_res_1184_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__5_spec__7(lean_object* v_e_1185_){
_start:
{
if (lean_ptr_tag(v_e_1185_) == 0)
{
uint8_t v___x_1186_; 
v___x_1186_ = 2;
return v___x_1186_;
}
else
{
lean_object* v_a_1187_; uint8_t v___x_1188_; 
v_a_1187_ = lean_ctor_get(v_e_1185_, 0);
v___x_1188_ = lean_unbox(v_a_1187_);
if (v___x_1188_ == 0)
{
uint8_t v___x_1189_; 
v___x_1189_ = 1;
return v___x_1189_;
}
else
{
uint8_t v___x_1190_; 
v___x_1190_ = 0;
return v___x_1190_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__5_spec__7___boxed(lean_object* v_e_1191_){
_start:
{
uint8_t v_res_1192_; lean_object* v_r_1193_; 
v_res_1192_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__5_spec__7(v_e_1191_);
lean_dec_ref(v_e_1191_);
v_r_1193_ = lean_box(v_res_1192_);
return v_r_1193_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__5_spec__6___redArg(lean_object* v_x_1194_){
_start:
{
if (lean_ptr_tag(v_x_1194_) == 0)
{
lean_object* v_a_1196_; uint8_t v_tag_1197_; 
v_a_1196_ = lean_ctor_get(v_x_1194_, 0);
v_tag_1197_ = 1;
lean_inc(v_a_1196_);
struct lean_results_1 _res = {v_a_1196_, v_tag_1197_};
return _res;
}
else
{
lean_object* v_a_1198_; uint8_t v_tag_1199_; 
v_a_1198_ = lean_ctor_get(v_x_1194_, 0);
v_tag_1199_ = 0;
lean_inc(v_a_1198_);
struct lean_results_1 _res = {v_a_1198_, v_tag_1199_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__5_spec__6___redArg___boxed(lean_object* v_x_1200_, lean_object* v___y_1201_){
_start:
{
lean_object* v_res_1202_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__5_spec__6___redArg(v_x_1200_);
v_res_1202_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1202_, 0, _res.v0);
}
lean_dec_ref(v_x_1200_);
return v_res_1202_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__5_spec__5_spec__6(size_t v_sz_1203_, size_t v_i_1204_, lean_object* v_bs_1205_){
_start:
{
uint8_t v___x_1206_; 
v___x_1206_ = lean_usize_dec_lt(v_i_1204_, v_sz_1203_);
if (v___x_1206_ == 0)
{
return v_bs_1205_;
}
else
{
lean_object* v_v_1207_; lean_object* v_msg_1208_; lean_object* v___x_1209_; lean_object* v_bs_x27_1210_; size_t v___x_1211_; size_t v___x_1212_; lean_object* v___x_1213_; 
v_v_1207_ = lean_array_uget_borrowed(v_bs_1205_, v_i_1204_);
v_msg_1208_ = lean_ctor_get(v_v_1207_, 1);
lean_inc_ref(v_msg_1208_);
v___x_1209_ = lean_unsigned_to_nat(0u);
v_bs_x27_1210_ = lean_array_uset(v_bs_1205_, v_i_1204_, v___x_1209_);
v___x_1211_ = ((size_t)1ULL);
v___x_1212_ = lean_usize_add(v_i_1204_, v___x_1211_);
v___x_1213_ = lean_array_uset(v_bs_x27_1210_, v_i_1204_, v_msg_1208_);
v_i_1204_ = v___x_1212_;
v_bs_1205_ = v___x_1213_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__5_spec__5_spec__6___boxed(lean_object* v_sz_1215_, lean_object* v_i_1216_, lean_object* v_bs_1217_){
_start:
{
size_t v_sz_boxed_1218_; size_t v_i_boxed_1219_; lean_object* v_res_1220_; 
v_sz_boxed_1218_ = lean_unbox_usize(v_sz_1215_);
lean_dec(v_sz_1215_);
v_i_boxed_1219_ = lean_unbox_usize(v_i_1216_);
lean_dec(v_i_1216_);
v_res_1220_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__5_spec__5_spec__6(v_sz_boxed_1218_, v_i_boxed_1219_, v_bs_1217_);
return v_res_1220_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__5_spec__5(lean_object* v_oldTraces_1221_, lean_object* v_data_1222_, lean_object* v_ref_1223_, lean_object* v_msg_1224_, lean_object* v___y_1225_, lean_object* v___y_1226_, lean_object* v___y_1227_, lean_object* v___y_1228_){
_start:
{
lean_object* v_toCold_1230_; lean_object* v_currRecDepth_1231_; lean_object* v_ref_1232_; uint16_t v_optionFlags_1233_; uint8_t v_suppressElabErrors_1234_; uint8_t v_checkDeprecated_1235_; uint8_t v_isRecordingDeps_1236_; lean_object* v_ref_1237_; lean_object* v___x_1238_; lean_object* v___x_1239_; lean_object* v_traceState_1240_; lean_object* v_traces_1241_; lean_object* v___x_1242_; size_t v_sz_1243_; size_t v___x_1244_; lean_object* v___x_1245_; lean_object* v_msg_1246_; lean_object* v___y_1247_; uint8_t v___y_1248_; lean_object* v___x_1249_; lean_object* v_traceState_1250_; lean_object* v_env_1251_; lean_object* v_nextMacroScope_1252_; lean_object* v_ngen_1253_; lean_object* v_auxDeclNGen_1254_; lean_object* v_cache_1255_; lean_object* v_recordedDeps_1256_; lean_object* v_messages_1257_; lean_object* v_infoState_1258_; lean_object* v_snapshotTasks_1259_; lean_object* v___x_1261_; uint8_t v_isShared_1262_; uint8_t v_isSharedCheck_1280_; 
v_toCold_1230_ = lean_ctor_get(v___y_1227_, 0);
v_currRecDepth_1231_ = lean_ctor_get(v___y_1227_, 1);
v_ref_1232_ = lean_ctor_get(v___y_1227_, 2);
v_optionFlags_1233_ = lean_ctor_get_uint16(v___y_1227_, sizeof(void*)*3);
v_suppressElabErrors_1234_ = lean_ctor_get_uint8(v___y_1227_, sizeof(void*)*3 + 2);
v_checkDeprecated_1235_ = lean_ctor_get_uint8(v___y_1227_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1236_ = lean_ctor_get_uint8(v___y_1227_, sizeof(void*)*3 + 4);
v_ref_1237_ = l_Lean_replaceRef(v_ref_1223_, v_ref_1232_);
lean_inc(v_currRecDepth_1231_);
lean_inc_ref(v_toCold_1230_);
v___x_1238_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1238_, 0, v_toCold_1230_);
lean_ctor_set(v___x_1238_, 1, v_currRecDepth_1231_);
lean_ctor_set(v___x_1238_, 2, v_ref_1237_);
lean_ctor_set_uint16(v___x_1238_, sizeof(void*)*3, v_optionFlags_1233_);
lean_ctor_set_uint8(v___x_1238_, sizeof(void*)*3 + 2, v_suppressElabErrors_1234_);
lean_ctor_set_uint8(v___x_1238_, sizeof(void*)*3 + 3, v_checkDeprecated_1235_);
lean_ctor_set_uint8(v___x_1238_, sizeof(void*)*3 + 4, v_isRecordingDeps_1236_);
v___x_1239_ = lean_st_ref_get(v___y_1228_);
v_traceState_1240_ = lean_ctor_get(v___x_1239_, 4);
lean_inc_ref(v_traceState_1240_);
lean_dec(v___x_1239_);
v_traces_1241_ = lean_ctor_get(v_traceState_1240_, 0);
lean_inc_ref(v_traces_1241_);
lean_dec_ref(v_traceState_1240_);
v___x_1242_ = l_Lean_PersistentArray_toArray___redArg(v_traces_1241_);
lean_dec_ref(v_traces_1241_);
v_sz_1243_ = lean_array_size(v___x_1242_);
v___x_1244_ = ((size_t)0ULL);
v___x_1245_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__5_spec__5_spec__6(v_sz_1243_, v___x_1244_, v___x_1242_);
v_msg_1246_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_msg_1246_, 0, v_data_1222_);
lean_ctor_set(v_msg_1246_, 1, v_msg_1224_);
lean_ctor_set(v_msg_1246_, 2, v___x_1245_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__2_spec__3(v_msg_1246_, v___y_1225_, v___y_1226_, v___x_1238_, v___y_1228_);
v___y_1247_ = _res.v0;
v___y_1248_ = _res.v1;
}
lean_dec_ref_known(v___x_1238_, 3);
v___x_1249_ = lean_st_ref_take(v___y_1228_);
v_traceState_1250_ = lean_ctor_get(v___x_1249_, 4);
v_env_1251_ = lean_ctor_get(v___x_1249_, 0);
v_nextMacroScope_1252_ = lean_ctor_get(v___x_1249_, 1);
v_ngen_1253_ = lean_ctor_get(v___x_1249_, 2);
v_auxDeclNGen_1254_ = lean_ctor_get(v___x_1249_, 3);
v_cache_1255_ = lean_ctor_get(v___x_1249_, 5);
v_recordedDeps_1256_ = lean_ctor_get(v___x_1249_, 6);
v_messages_1257_ = lean_ctor_get(v___x_1249_, 7);
v_infoState_1258_ = lean_ctor_get(v___x_1249_, 8);
v_snapshotTasks_1259_ = lean_ctor_get(v___x_1249_, 9);
v_isSharedCheck_1280_ = !lean_is_exclusive(v___x_1249_);
if (v_isSharedCheck_1280_ == 0)
{
v___x_1261_ = v___x_1249_;
v_isShared_1262_ = v_isSharedCheck_1280_;
goto v_resetjp_1260_;
}
else
{
lean_inc(v_snapshotTasks_1259_);
lean_inc(v_infoState_1258_);
lean_inc(v_messages_1257_);
lean_inc(v_recordedDeps_1256_);
lean_inc(v_cache_1255_);
lean_inc(v_traceState_1250_);
lean_inc(v_auxDeclNGen_1254_);
lean_inc(v_ngen_1253_);
lean_inc(v_nextMacroScope_1252_);
lean_inc(v_env_1251_);
lean_dec(v___x_1249_);
v___x_1261_ = lean_box(0);
v_isShared_1262_ = v_isSharedCheck_1280_;
goto v_resetjp_1260_;
}
v_resetjp_1260_:
{
uint64_t v_tid_1263_; lean_object* v___x_1265_; uint8_t v_isShared_1266_; uint8_t v_isSharedCheck_1278_; 
v_tid_1263_ = lean_ctor_get_uint64(v_traceState_1250_, sizeof(void*)*1);
v_isSharedCheck_1278_ = !lean_is_exclusive(v_traceState_1250_);
if (v_isSharedCheck_1278_ == 0)
{
lean_object* v_unused_1279_; 
v_unused_1279_ = lean_ctor_get(v_traceState_1250_, 0);
lean_dec(v_unused_1279_);
v___x_1265_ = v_traceState_1250_;
v_isShared_1266_ = v_isSharedCheck_1278_;
goto v_resetjp_1264_;
}
else
{
lean_dec(v_traceState_1250_);
v___x_1265_ = lean_box(0);
v_isShared_1266_ = v_isSharedCheck_1278_;
goto v_resetjp_1264_;
}
v_resetjp_1264_:
{
lean_object* v___x_1267_; lean_object* v___x_1268_; lean_object* v___x_1269_; lean_object* v___x_1271_; 
v___x_1267_ = lean_box(0);
v___x_1268_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1268_, 0, v_ref_1223_);
lean_ctor_set(v___x_1268_, 1, v___y_1247_);
v___x_1269_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_1221_, v___x_1268_);
if (v_isShared_1266_ == 0)
{
lean_ctor_set(v___x_1265_, 0, v___x_1269_);
v___x_1271_ = v___x_1265_;
goto v_reusejp_1270_;
}
else
{
lean_object* v_reuseFailAlloc_1277_; 
v_reuseFailAlloc_1277_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1277_, 0, v___x_1269_);
lean_ctor_set_uint64(v_reuseFailAlloc_1277_, sizeof(void*)*1, v_tid_1263_);
v___x_1271_ = v_reuseFailAlloc_1277_;
goto v_reusejp_1270_;
}
v_reusejp_1270_:
{
lean_object* v___x_1273_; 
if (v_isShared_1262_ == 0)
{
lean_ctor_set(v___x_1261_, 4, v___x_1271_);
v___x_1273_ = v___x_1261_;
goto v_reusejp_1272_;
}
else
{
lean_object* v_reuseFailAlloc_1276_; 
v_reuseFailAlloc_1276_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1276_, 0, v_env_1251_);
lean_ctor_set(v_reuseFailAlloc_1276_, 1, v_nextMacroScope_1252_);
lean_ctor_set(v_reuseFailAlloc_1276_, 2, v_ngen_1253_);
lean_ctor_set(v_reuseFailAlloc_1276_, 3, v_auxDeclNGen_1254_);
lean_ctor_set(v_reuseFailAlloc_1276_, 4, v___x_1271_);
lean_ctor_set(v_reuseFailAlloc_1276_, 5, v_cache_1255_);
lean_ctor_set(v_reuseFailAlloc_1276_, 6, v_recordedDeps_1256_);
lean_ctor_set(v_reuseFailAlloc_1276_, 7, v_messages_1257_);
lean_ctor_set(v_reuseFailAlloc_1276_, 8, v_infoState_1258_);
lean_ctor_set(v_reuseFailAlloc_1276_, 9, v_snapshotTasks_1259_);
v___x_1273_ = v_reuseFailAlloc_1276_;
goto v_reusejp_1272_;
}
v_reusejp_1272_:
{
lean_object* v___x_1274_; uint8_t v_tag_1275_; 
v___x_1274_ = lean_st_ref_put(v___y_1228_, v___x_1273_);
v_tag_1275_ = 0;
struct lean_results_1 _res = {v___x_1267_, v_tag_1275_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__5_spec__5___boxed(lean_object* v_oldTraces_1281_, lean_object* v_data_1282_, lean_object* v_ref_1283_, lean_object* v_msg_1284_, lean_object* v___y_1285_, lean_object* v___y_1286_, lean_object* v___y_1287_, lean_object* v___y_1288_, lean_object* v___y_1289_){
_start:
{
lean_object* v_res_1290_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__5_spec__5(v_oldTraces_1281_, v_data_1282_, v_ref_1283_, v_msg_1284_, v___y_1285_, v___y_1286_, v___y_1287_, v___y_1288_);
v_res_1290_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1290_, 0, _res.v0);
}
lean_dec(v___y_1288_);
lean_dec_ref(v___y_1287_);
lean_dec(v___y_1286_);
lean_dec_ref(v___y_1285_);
return v_res_1290_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__5(lean_object* v_cls_1291_, uint8_t v_collapsed_1292_, lean_object* v_tag_1293_, lean_object* v_opts_1294_, uint8_t v_clsEnabled_1295_, lean_object* v_oldTraces_1296_, lean_object* v_ref_1297_, lean_object* v_msg_1298_, lean_object* v_resStartStop_1299_, lean_object* v___y_1300_, lean_object* v___y_1301_, lean_object* v___y_1302_, lean_object* v___y_1303_){
_start:
{
lean_object* v_fst_1305_; lean_object* v_snd_1306_; lean_object* v_data_1308_; lean_object* v_fst_1314_; lean_object* v_snd_1315_; lean_object* v___x_1316_; uint8_t v___x_1317_; uint8_t v___y_1328_; double v___y_1361_; 
v_fst_1305_ = lean_ctor_get(v_resStartStop_1299_, 0);
v_snd_1306_ = lean_ctor_get(v_resStartStop_1299_, 1);
v_fst_1314_ = lean_ctor_get(v_snd_1306_, 0);
v_snd_1315_ = lean_ctor_get(v_snd_1306_, 1);
v___x_1316_ = l_Lean_trace_profiler;
v___x_1317_ = l_Lean_Option_get___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__4(v_opts_1294_, v___x_1316_);
if (v___x_1317_ == 0)
{
v___y_1328_ = v___x_1317_;
goto v___jp_1327_;
}
else
{
lean_object* v___x_1366_; uint8_t v___x_1367_; 
v___x_1366_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1367_ = l_Lean_Option_get___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__4(v_opts_1294_, v___x_1366_);
if (v___x_1367_ == 0)
{
lean_object* v___x_1368_; lean_object* v___x_1369_; double v___x_1370_; double v___x_1371_; double v___x_1372_; 
v___x_1368_ = l_Lean_trace_profiler_threshold;
v___x_1369_ = l_Lean_Option_get___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__3(v_opts_1294_, v___x_1368_);
v___x_1370_ = lean_float_of_nat(v___x_1369_);
lean_dec(v___x_1369_);
v___x_1371_ = lean_float_of_bits(4652007308841189376ULL);
v___x_1372_ = lean_float_div(v___x_1370_, v___x_1371_);
v___y_1361_ = v___x_1372_;
goto v___jp_1360_;
}
else
{
lean_object* v___x_1373_; lean_object* v___x_1374_; double v___x_1375_; 
v___x_1373_ = l_Lean_trace_profiler_threshold;
v___x_1374_ = l_Lean_Option_get___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__3(v_opts_1294_, v___x_1373_);
v___x_1375_ = lean_float_of_nat(v___x_1374_);
lean_dec(v___x_1374_);
v___y_1361_ = v___x_1375_;
goto v___jp_1360_;
}
}
v___jp_1307_:
{
lean_object* v___y_1309_; uint8_t v___y_1310_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__5_spec__5(v_oldTraces_1296_, v_data_1308_, v_ref_1297_, v_msg_1298_, v___y_1300_, v___y_1301_, v___y_1302_, v___y_1303_);
v___y_1309_ = _res.v0;
v___y_1310_ = _res.v1;
}
if (v___y_1310_ == 0)
{
lean_dec(v___y_1309_);
return l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__5_spec__6___redArg(v_fst_1305_);
}
else
{
uint8_t v_tag_1313_; 
v_tag_1313_ = 1;
struct lean_results_1 _res = {v___y_1309_, v_tag_1313_};
return _res;
}
}
v___jp_1318_:
{
uint8_t v_result_1319_; lean_object* v___x_1320_; lean_object* v___x_1321_; double v___x_1322_; lean_object* v_data_1323_; 
v_result_1319_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__5_spec__7(v_fst_1305_);
v___x_1320_ = lean_box(v_result_1319_);
v___x_1321_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1321_, 0, v___x_1320_);
v___x_1322_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_1293_);
lean_inc_ref(v___x_1321_);
lean_inc(v_cls_1291_);
v_data_1323_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_1323_, 0, v_cls_1291_);
lean_ctor_set(v_data_1323_, 1, v___x_1321_);
lean_ctor_set(v_data_1323_, 2, v_tag_1293_);
lean_ctor_set_float(v_data_1323_, sizeof(void*)*3, v___x_1322_);
lean_ctor_set_float(v_data_1323_, sizeof(void*)*3 + 8, v___x_1322_);
lean_ctor_set_uint8(v_data_1323_, sizeof(void*)*3 + 16, v_collapsed_1292_);
if (v___x_1317_ == 0)
{
lean_dec_ref_known(v___x_1321_, 1);
lean_dec_ref(v_tag_1293_);
lean_dec(v_cls_1291_);
v_data_1308_ = v_data_1323_;
goto v___jp_1307_;
}
else
{
lean_object* v_data_1324_; double v___x_1325_; double v___x_1326_; 
lean_dec_ref_known(v_data_1323_, 3);
v_data_1324_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_1324_, 0, v_cls_1291_);
lean_ctor_set(v_data_1324_, 1, v___x_1321_);
lean_ctor_set(v_data_1324_, 2, v_tag_1293_);
v___x_1325_ = lean_unbox_float(v_fst_1314_);
lean_ctor_set_float(v_data_1324_, sizeof(void*)*3, v___x_1325_);
v___x_1326_ = lean_unbox_float(v_snd_1315_);
lean_ctor_set_float(v_data_1324_, sizeof(void*)*3 + 8, v___x_1326_);
lean_ctor_set_uint8(v_data_1324_, sizeof(void*)*3 + 16, v_collapsed_1292_);
v_data_1308_ = v_data_1324_;
goto v___jp_1307_;
}
}
v___jp_1327_:
{
if (v_clsEnabled_1295_ == 0)
{
if (v___y_1328_ == 0)
{
lean_object* v___x_1329_; lean_object* v_traceState_1330_; lean_object* v_env_1331_; lean_object* v_nextMacroScope_1332_; lean_object* v_ngen_1333_; lean_object* v_auxDeclNGen_1334_; lean_object* v_cache_1335_; lean_object* v_recordedDeps_1336_; lean_object* v_messages_1337_; lean_object* v_infoState_1338_; lean_object* v_snapshotTasks_1339_; lean_object* v___x_1341_; uint8_t v_isShared_1342_; uint8_t v_isSharedCheck_1359_; 
lean_dec_ref(v_msg_1298_);
lean_dec(v_ref_1297_);
lean_dec_ref(v_tag_1293_);
lean_dec(v_cls_1291_);
v___x_1329_ = lean_st_ref_take(v___y_1303_);
v_traceState_1330_ = lean_ctor_get(v___x_1329_, 4);
v_env_1331_ = lean_ctor_get(v___x_1329_, 0);
v_nextMacroScope_1332_ = lean_ctor_get(v___x_1329_, 1);
v_ngen_1333_ = lean_ctor_get(v___x_1329_, 2);
v_auxDeclNGen_1334_ = lean_ctor_get(v___x_1329_, 3);
v_cache_1335_ = lean_ctor_get(v___x_1329_, 5);
v_recordedDeps_1336_ = lean_ctor_get(v___x_1329_, 6);
v_messages_1337_ = lean_ctor_get(v___x_1329_, 7);
v_infoState_1338_ = lean_ctor_get(v___x_1329_, 8);
v_snapshotTasks_1339_ = lean_ctor_get(v___x_1329_, 9);
v_isSharedCheck_1359_ = !lean_is_exclusive(v___x_1329_);
if (v_isSharedCheck_1359_ == 0)
{
v___x_1341_ = v___x_1329_;
v_isShared_1342_ = v_isSharedCheck_1359_;
goto v_resetjp_1340_;
}
else
{
lean_inc(v_snapshotTasks_1339_);
lean_inc(v_infoState_1338_);
lean_inc(v_messages_1337_);
lean_inc(v_recordedDeps_1336_);
lean_inc(v_cache_1335_);
lean_inc(v_traceState_1330_);
lean_inc(v_auxDeclNGen_1334_);
lean_inc(v_ngen_1333_);
lean_inc(v_nextMacroScope_1332_);
lean_inc(v_env_1331_);
lean_dec(v___x_1329_);
v___x_1341_ = lean_box(0);
v_isShared_1342_ = v_isSharedCheck_1359_;
goto v_resetjp_1340_;
}
v_resetjp_1340_:
{
uint64_t v_tid_1343_; lean_object* v_traces_1344_; lean_object* v___x_1346_; uint8_t v_isShared_1347_; uint8_t v_isSharedCheck_1358_; 
v_tid_1343_ = lean_ctor_get_uint64(v_traceState_1330_, sizeof(void*)*1);
v_traces_1344_ = lean_ctor_get(v_traceState_1330_, 0);
v_isSharedCheck_1358_ = !lean_is_exclusive(v_traceState_1330_);
if (v_isSharedCheck_1358_ == 0)
{
v___x_1346_ = v_traceState_1330_;
v_isShared_1347_ = v_isSharedCheck_1358_;
goto v_resetjp_1345_;
}
else
{
lean_inc(v_traces_1344_);
lean_dec(v_traceState_1330_);
v___x_1346_ = lean_box(0);
v_isShared_1347_ = v_isSharedCheck_1358_;
goto v_resetjp_1345_;
}
v_resetjp_1345_:
{
lean_object* v___x_1348_; lean_object* v___x_1350_; 
v___x_1348_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_1296_, v_traces_1344_);
lean_dec_ref(v_traces_1344_);
if (v_isShared_1347_ == 0)
{
lean_ctor_set(v___x_1346_, 0, v___x_1348_);
v___x_1350_ = v___x_1346_;
goto v_reusejp_1349_;
}
else
{
lean_object* v_reuseFailAlloc_1357_; 
v_reuseFailAlloc_1357_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1357_, 0, v___x_1348_);
lean_ctor_set_uint64(v_reuseFailAlloc_1357_, sizeof(void*)*1, v_tid_1343_);
v___x_1350_ = v_reuseFailAlloc_1357_;
goto v_reusejp_1349_;
}
v_reusejp_1349_:
{
lean_object* v___x_1352_; 
if (v_isShared_1342_ == 0)
{
lean_ctor_set(v___x_1341_, 4, v___x_1350_);
v___x_1352_ = v___x_1341_;
goto v_reusejp_1351_;
}
else
{
lean_object* v_reuseFailAlloc_1356_; 
v_reuseFailAlloc_1356_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1356_, 0, v_env_1331_);
lean_ctor_set(v_reuseFailAlloc_1356_, 1, v_nextMacroScope_1332_);
lean_ctor_set(v_reuseFailAlloc_1356_, 2, v_ngen_1333_);
lean_ctor_set(v_reuseFailAlloc_1356_, 3, v_auxDeclNGen_1334_);
lean_ctor_set(v_reuseFailAlloc_1356_, 4, v___x_1350_);
lean_ctor_set(v_reuseFailAlloc_1356_, 5, v_cache_1335_);
lean_ctor_set(v_reuseFailAlloc_1356_, 6, v_recordedDeps_1336_);
lean_ctor_set(v_reuseFailAlloc_1356_, 7, v_messages_1337_);
lean_ctor_set(v_reuseFailAlloc_1356_, 8, v_infoState_1338_);
lean_ctor_set(v_reuseFailAlloc_1356_, 9, v_snapshotTasks_1339_);
v___x_1352_ = v_reuseFailAlloc_1356_;
goto v_reusejp_1351_;
}
v_reusejp_1351_:
{
lean_object* v___x_1353_; 
v___x_1353_ = lean_st_ref_put(v___y_1303_, v___x_1352_);
return l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__5_spec__6___redArg(v_fst_1305_);
}
}
}
}
}
else
{
goto v___jp_1318_;
}
}
else
{
goto v___jp_1318_;
}
}
v___jp_1360_:
{
double v___x_1362_; double v___x_1363_; double v___x_1364_; uint8_t v___x_1365_; 
v___x_1362_ = lean_unbox_float(v_snd_1315_);
v___x_1363_ = lean_unbox_float(v_fst_1314_);
v___x_1364_ = lean_float_sub(v___x_1362_, v___x_1363_);
v___x_1365_ = lean_float_decLt(v___y_1361_, v___x_1364_);
v___y_1328_ = v___x_1365_;
goto v___jp_1327_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__5___boxed(lean_object* v_cls_1376_, lean_object* v_collapsed_1377_, lean_object* v_tag_1378_, lean_object* v_opts_1379_, lean_object* v_clsEnabled_1380_, lean_object* v_oldTraces_1381_, lean_object* v_ref_1382_, lean_object* v_msg_1383_, lean_object* v_resStartStop_1384_, lean_object* v___y_1385_, lean_object* v___y_1386_, lean_object* v___y_1387_, lean_object* v___y_1388_, lean_object* v___y_1389_){
_start:
{
uint8_t v_collapsed_boxed_1390_; uint8_t v_clsEnabled_boxed_1391_; lean_object* v_res_1392_; 
v_collapsed_boxed_1390_ = lean_unbox(v_collapsed_1377_);
v_clsEnabled_boxed_1391_ = lean_unbox(v_clsEnabled_1380_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__5(v_cls_1376_, v_collapsed_boxed_1390_, v_tag_1378_, v_opts_1379_, v_clsEnabled_boxed_1391_, v_oldTraces_1381_, v_ref_1382_, v_msg_1383_, v_resStartStop_1384_, v___y_1385_, v___y_1386_, v___y_1387_, v___y_1388_);
v_res_1392_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1392_, 0, _res.v0);
}
lean_dec(v___y_1388_);
lean_dec_ref(v___y_1387_);
lean_dec(v___y_1386_);
lean_dec_ref(v___y_1385_);
lean_dec_ref(v_resStartStop_1384_);
lean_dec_ref(v_opts_1379_);
return v_res_1392_;
}
}
static lean_object* _init_l_Lean_Meta_isLevelDefEqAuxImpl___closed__0(void){
_start:
{
lean_object* v___x_1393_; 
v___x_1393_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1393_;
}
}
static lean_object* _init_l_Lean_Meta_isLevelDefEqAuxImpl___closed__1(void){
_start:
{
lean_object* v___x_1394_; lean_object* v___x_1395_; 
v___x_1394_ = lean_obj_once(&l_Lean_Meta_isLevelDefEqAuxImpl___closed__0, &l_Lean_Meta_isLevelDefEqAuxImpl___closed__0_once, _init_l_Lean_Meta_isLevelDefEqAuxImpl___closed__0);
v___x_1395_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1395_, 0, v___x_1394_);
return v___x_1395_;
}
}
static lean_object* _init_l_Lean_Meta_isLevelDefEqAuxImpl___closed__2(void){
_start:
{
lean_object* v___x_1396_; lean_object* v___x_1397_; 
v___x_1396_ = lean_obj_once(&l_Lean_Meta_isLevelDefEqAuxImpl___closed__1, &l_Lean_Meta_isLevelDefEqAuxImpl___closed__1_once, _init_l_Lean_Meta_isLevelDefEqAuxImpl___closed__1);
v___x_1397_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1397_, 0, v___x_1396_);
lean_ctor_set(v___x_1397_, 1, v___x_1396_);
return v___x_1397_;
}
}
static lean_object* _init_l_Lean_Meta_isLevelDefEqAuxImpl___closed__7(void){
_start:
{
lean_object* v___x_1406_; lean_object* v___x_1407_; lean_object* v___x_1408_; 
v___x_1406_ = ((lean_object*)(l_Lean_Meta_isLevelDefEqAuxImpl___closed__6));
v___x_1407_ = ((lean_object*)(l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__9));
v___x_1408_ = l_Lean_Name_append(v___x_1407_, v___x_1406_);
return v___x_1408_;
}
}
LEAN_EXPORT lean_object* lean_is_level_def_eq(lean_object* v_x_1409_, lean_object* v_x_1410_, lean_object* v_a_1411_, lean_object* v_a_1412_, lean_object* v_a_1413_, lean_object* v_a_1414_){
_start:
{
lean_object* v___y_1417_; lean_object* v___y_1418_; lean_object* v___y_1419_; uint8_t v___y_1420_; lean_object* v___y_1421_; lean_object* v___y_1422_; lean_object* v___y_1423_; lean_object* v___y_1424_; lean_object* v___y_1425_; lean_object* v___y_1426_; lean_object* v___y_1427_; uint8_t v___y_1428_; lean_object* v___y_1429_; lean_object* v_a_1430_; lean_object* v___y_1440_; lean_object* v___y_1441_; lean_object* v___y_1442_; uint8_t v___y_1443_; lean_object* v___y_1444_; lean_object* v___y_1445_; lean_object* v___y_1446_; lean_object* v___y_1447_; lean_object* v___y_1448_; lean_object* v___y_1449_; lean_object* v___y_1450_; uint8_t v___y_1451_; lean_object* v___y_1452_; lean_object* v_a_1453_; lean_object* v___y_1466_; lean_object* v___y_1467_; uint16_t v___y_1468_; lean_object* v___y_1469_; lean_object* v___y_1470_; lean_object* v___y_1471_; uint8_t v___y_1472_; lean_object* v___y_1473_; lean_object* v___y_1474_; lean_object* v___y_1475_; lean_object* v___y_1476_; lean_object* v___y_1477_; lean_object* v___y_1478_; lean_object* v___y_1479_; uint8_t v___y_1480_; lean_object* v___y_1481_; lean_object* v_toCold_1482_; lean_object* v_currRecDepth_1483_; lean_object* v_ref_1484_; uint8_t v_suppressElabErrors_1485_; uint8_t v_checkDeprecated_1486_; uint8_t v_isRecordingDeps_1487_; lean_object* v___y_1488_; lean_object* v___y_1554_; lean_object* v___y_1555_; uint16_t v___y_1556_; lean_object* v___y_1557_; lean_object* v___y_1558_; lean_object* v___y_1559_; uint8_t v___y_1560_; lean_object* v___y_1561_; lean_object* v___y_1562_; lean_object* v___y_1563_; lean_object* v___y_1564_; lean_object* v___y_1565_; lean_object* v___y_1566_; lean_object* v___y_1567_; uint8_t v___y_1568_; lean_object* v___y_1569_; lean_object* v___y_1570_; lean_object* v___y_1571_; lean_object* v___y_1579_; uint8_t v___y_1580_; lean_object* v___y_1581_; uint16_t v___y_1582_; lean_object* v___y_1583_; lean_object* v___y_1584_; lean_object* v___y_1585_; uint8_t v___y_1586_; lean_object* v___y_1587_; lean_object* v___y_1588_; lean_object* v___y_1589_; lean_object* v___y_1590_; lean_object* v___y_1591_; lean_object* v___y_1592_; lean_object* v___y_1593_; uint8_t v___y_1594_; lean_object* v___y_1595_; lean_object* v___y_1618_; lean_object* v___y_1619_; uint16_t v___y_1620_; lean_object* v___y_1621_; lean_object* v___y_1622_; lean_object* v___y_1623_; uint8_t v___y_1624_; lean_object* v___y_1625_; lean_object* v___y_1626_; lean_object* v___y_1627_; lean_object* v___y_1628_; lean_object* v___y_1629_; lean_object* v___y_1630_; lean_object* v___y_1631_; uint8_t v___y_1632_; uint8_t v___y_1633_; lean_object* v___y_1634_; uint8_t v___y_1635_; uint8_t v___y_1637_; lean_object* v___y_1638_; uint16_t v___y_1639_; uint8_t v___y_1640_; lean_object* v___y_1641_; lean_object* v___y_1642_; lean_object* v___y_1643_; uint8_t v___y_1644_; lean_object* v___y_1645_; lean_object* v___y_1646_; lean_object* v___y_1647_; lean_object* v___y_1648_; lean_object* v___y_1649_; lean_object* v___y_1650_; uint8_t v___y_1651_; lean_object* v___y_1652_; uint8_t v___y_1653_; uint8_t v___y_1654_; lean_object* v___y_1655_; lean_object* v___y_1656_; lean_object* v_lhs_1678_; lean_object* v_rhs_1679_; lean_object* v___y_1680_; lean_object* v___y_1681_; lean_object* v___y_1682_; lean_object* v___y_1683_; 
if (lean_obj_tag(v_x_1409_) == 1)
{
if (lean_obj_tag(v_x_1410_) == 1)
{
lean_object* v_a_1711_; lean_object* v_a_1712_; lean_object* v___x_1713_; 
v_a_1711_ = lean_ctor_get(v_x_1409_, 0);
lean_inc(v_a_1711_);
lean_dec_ref_known(v_x_1409_, 1);
v_a_1712_ = lean_ctor_get(v_x_1410_, 0);
lean_inc(v_a_1712_);
lean_dec_ref_known(v_x_1410_, 1);
v___x_1713_ = lean_is_level_def_eq(v_a_1711_, v_a_1712_, v_a_1411_, v_a_1412_, v_a_1413_, v_a_1414_);
return v___x_1713_;
}
else
{
v_lhs_1678_ = v_x_1409_;
v_rhs_1679_ = v_x_1410_;
v___y_1680_ = v_a_1411_;
v___y_1681_ = v_a_1412_;
v___y_1682_ = v_a_1413_;
v___y_1683_ = v_a_1414_;
goto v___jp_1677_;
}
}
else
{
v_lhs_1678_ = v_x_1409_;
v_rhs_1679_ = v_x_1410_;
v___y_1680_ = v_a_1411_;
v___y_1681_ = v_a_1412_;
v___y_1682_ = v_a_1413_;
v___y_1683_ = v_a_1414_;
goto v___jp_1677_;
}
v___jp_1416_:
{
lean_object* v___x_1431_; double v___x_1432_; double v___x_1433_; lean_object* v___x_1434_; lean_object* v___x_1435_; lean_object* v___x_1436_; lean_object* v___x_1437_; lean_object* v___x_1438_; 
v___x_1431_ = lean_io_get_num_heartbeats();
v___x_1432_ = lean_float_of_nat(v___y_1423_);
lean_dec(v___y_1423_);
v___x_1433_ = lean_float_of_nat(v___x_1431_);
lean_dec(v___x_1431_);
v___x_1434_ = lean_box_float(v___x_1432_);
v___x_1435_ = lean_box_float(v___x_1433_);
v___x_1436_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1436_, 0, v___x_1434_);
lean_ctor_set(v___x_1436_, 1, v___x_1435_);
v___x_1437_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1437_, 0, v_a_1430_);
lean_ctor_set(v___x_1437_, 1, v___x_1436_);
lean_inc(v___y_1419_);
lean_inc_ref(v___y_1426_);
lean_inc(v___y_1418_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__5(v___y_1418_, v___y_1420_, v___y_1426_, v___y_1424_, v___y_1428_, v___y_1417_, v___y_1419_, v___y_1421_, v___x_1437_, v___y_1429_, v___y_1427_, v___y_1422_, v___y_1425_);
v___x_1438_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1438_, 0, _res.v0);
}
lean_dec_ref_known(v___x_1437_, 2);
return v___x_1438_;
}
v___jp_1439_:
{
lean_object* v___x_1454_; double v___x_1455_; double v___x_1456_; double v___x_1457_; double v___x_1458_; double v___x_1459_; lean_object* v___x_1460_; lean_object* v___x_1461_; lean_object* v___x_1462_; lean_object* v___x_1463_; lean_object* v___x_1464_; 
v___x_1454_ = lean_io_mono_nanos_now();
v___x_1455_ = lean_float_of_nat(v___y_1446_);
lean_dec(v___y_1446_);
v___x_1456_ = lean_float_of_bits(4741671816366391296ULL);
v___x_1457_ = lean_float_div(v___x_1455_, v___x_1456_);
v___x_1458_ = lean_float_of_nat(v___x_1454_);
lean_dec(v___x_1454_);
v___x_1459_ = lean_float_div(v___x_1458_, v___x_1456_);
v___x_1460_ = lean_box_float(v___x_1457_);
v___x_1461_ = lean_box_float(v___x_1459_);
v___x_1462_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1462_, 0, v___x_1460_);
lean_ctor_set(v___x_1462_, 1, v___x_1461_);
v___x_1463_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1463_, 0, v_a_1453_);
lean_ctor_set(v___x_1463_, 1, v___x_1462_);
lean_inc(v___y_1442_);
lean_inc_ref(v___y_1449_);
lean_inc(v___y_1441_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__5(v___y_1441_, v___y_1443_, v___y_1449_, v___y_1447_, v___y_1451_, v___y_1440_, v___y_1442_, v___y_1444_, v___x_1463_, v___y_1452_, v___y_1450_, v___y_1445_, v___y_1448_);
v___x_1464_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1464_, 0, _res.v0);
}
lean_dec_ref_known(v___x_1463_, 2);
return v___x_1464_;
}
v___jp_1465_:
{
lean_object* v_fileName_1489_; lean_object* v_fileMap_1490_; lean_object* v_currNamespace_1491_; lean_object* v_openDecls_1492_; lean_object* v_initHeartbeats_1493_; lean_object* v_maxHeartbeats_1494_; lean_object* v_quotContext_1495_; lean_object* v_currMacroScope_1496_; lean_object* v_cancelTk_x3f_1497_; lean_object* v_inheritedTraceOptions_1498_; lean_object* v___x_1500_; uint8_t v_isShared_1501_; uint8_t v_isSharedCheck_1550_; 
v_fileName_1489_ = lean_ctor_get(v_toCold_1482_, 0);
v_fileMap_1490_ = lean_ctor_get(v_toCold_1482_, 1);
v_currNamespace_1491_ = lean_ctor_get(v_toCold_1482_, 4);
v_openDecls_1492_ = lean_ctor_get(v_toCold_1482_, 5);
v_initHeartbeats_1493_ = lean_ctor_get(v_toCold_1482_, 6);
v_maxHeartbeats_1494_ = lean_ctor_get(v_toCold_1482_, 7);
v_quotContext_1495_ = lean_ctor_get(v_toCold_1482_, 8);
v_currMacroScope_1496_ = lean_ctor_get(v_toCold_1482_, 9);
v_cancelTk_x3f_1497_ = lean_ctor_get(v_toCold_1482_, 10);
v_inheritedTraceOptions_1498_ = lean_ctor_get(v_toCold_1482_, 11);
v_isSharedCheck_1550_ = !lean_is_exclusive(v_toCold_1482_);
if (v_isSharedCheck_1550_ == 0)
{
lean_object* v_unused_1551_; lean_object* v_unused_1552_; 
v_unused_1551_ = lean_ctor_get(v_toCold_1482_, 3);
lean_dec(v_unused_1551_);
v_unused_1552_ = lean_ctor_get(v_toCold_1482_, 2);
lean_dec(v_unused_1552_);
v___x_1500_ = v_toCold_1482_;
v_isShared_1501_ = v_isSharedCheck_1550_;
goto v_resetjp_1499_;
}
else
{
lean_inc(v_inheritedTraceOptions_1498_);
lean_inc(v_cancelTk_x3f_1497_);
lean_inc(v_currMacroScope_1496_);
lean_inc(v_quotContext_1495_);
lean_inc(v_maxHeartbeats_1494_);
lean_inc(v_initHeartbeats_1493_);
lean_inc(v_openDecls_1492_);
lean_inc(v_currNamespace_1491_);
lean_inc(v_fileMap_1490_);
lean_inc(v_fileName_1489_);
lean_dec(v_toCold_1482_);
v___x_1500_ = lean_box(0);
v_isShared_1501_ = v_isSharedCheck_1550_;
goto v_resetjp_1499_;
}
v_resetjp_1499_:
{
lean_object* v___x_1502_; lean_object* v___x_1503_; lean_object* v___x_1505_; 
v___x_1502_ = l_Lean_maxRecDepth;
v___x_1503_ = l_Lean_Option_get___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__3(v___y_1474_, v___x_1502_);
if (v_isShared_1501_ == 0)
{
lean_ctor_set(v___x_1500_, 3, v___x_1503_);
lean_ctor_set(v___x_1500_, 2, v___y_1474_);
v___x_1505_ = v___x_1500_;
goto v_reusejp_1504_;
}
else
{
lean_object* v_reuseFailAlloc_1549_; 
v_reuseFailAlloc_1549_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_1549_, 0, v_fileName_1489_);
lean_ctor_set(v_reuseFailAlloc_1549_, 1, v_fileMap_1490_);
lean_ctor_set(v_reuseFailAlloc_1549_, 2, v___y_1474_);
lean_ctor_set(v_reuseFailAlloc_1549_, 3, v___x_1503_);
lean_ctor_set(v_reuseFailAlloc_1549_, 4, v_currNamespace_1491_);
lean_ctor_set(v_reuseFailAlloc_1549_, 5, v_openDecls_1492_);
lean_ctor_set(v_reuseFailAlloc_1549_, 6, v_initHeartbeats_1493_);
lean_ctor_set(v_reuseFailAlloc_1549_, 7, v_maxHeartbeats_1494_);
lean_ctor_set(v_reuseFailAlloc_1549_, 8, v_quotContext_1495_);
lean_ctor_set(v_reuseFailAlloc_1549_, 9, v_currMacroScope_1496_);
lean_ctor_set(v_reuseFailAlloc_1549_, 10, v_cancelTk_x3f_1497_);
lean_ctor_set(v_reuseFailAlloc_1549_, 11, v_inheritedTraceOptions_1498_);
v___x_1505_ = v_reuseFailAlloc_1549_;
goto v_reusejp_1504_;
}
v_reusejp_1504_:
{
lean_object* v___x_1506_; lean_object* v___y_1507_; uint8_t v___y_1508_; lean_object* v___y_1509_; uint8_t v___y_1510_; lean_object* v___x_1511_; uint8_t v___x_1512_; 
v___x_1506_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1506_, 0, v___x_1505_);
lean_ctor_set(v___x_1506_, 1, v_currRecDepth_1483_);
lean_ctor_set(v___x_1506_, 2, v_ref_1484_);
lean_ctor_set_uint16(v___x_1506_, sizeof(void*)*3, v___y_1468_);
lean_ctor_set_uint8(v___x_1506_, sizeof(void*)*3 + 2, v_suppressElabErrors_1485_);
lean_ctor_set_uint8(v___x_1506_, sizeof(void*)*3 + 3, v_checkDeprecated_1486_);
lean_ctor_set_uint8(v___x_1506_, sizeof(void*)*3 + 4, v_isRecordingDeps_1487_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__2_spec__3(v___y_1476_, v___y_1481_, v___y_1479_, v___x_1506_, v___y_1488_);
v___y_1507_ = _res.v0;
v___y_1508_ = _res.v1;
}
lean_dec_ref_known(v___x_1506_, 3);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__2_spec__3(v___y_1507_, v___y_1481_, v___y_1479_, v___y_1467_, v___y_1477_);
v___y_1509_ = _res.v0;
v___y_1510_ = _res.v1;
}
lean_dec_ref(v___y_1467_);
v___x_1511_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1512_ = l_Lean_Option_get___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__4(v___y_1475_, v___x_1511_);
if (v___x_1512_ == 0)
{
lean_object* v___x_1513_; lean_object* v___x_1514_; 
v___x_1513_ = lean_io_mono_nanos_now();
lean_inc(v___y_1477_);
lean_inc_ref(v___y_1473_);
lean_inc(v___y_1479_);
lean_inc_ref(v___y_1481_);
v___x_1514_ = lean_apply_5(v___y_1469_, v___y_1481_, v___y_1479_, v___y_1473_, v___y_1477_, lean_box(0));
if (lean_ptr_tag(v___x_1514_) == 0)
{
lean_object* v_a_1515_; lean_object* v___x_1517_; uint8_t v_isShared_1518_; uint8_t v_isSharedCheck_1522_; 
v_a_1515_ = lean_ctor_get(v___x_1514_, 0);
v_isSharedCheck_1522_ = !lean_is_exclusive(v___x_1514_);
if (v_isSharedCheck_1522_ == 0)
{
v___x_1517_ = v___x_1514_;
v_isShared_1518_ = v_isSharedCheck_1522_;
goto v_resetjp_1516_;
}
else
{
lean_inc(v_a_1515_);
lean_dec(v___x_1514_);
v___x_1517_ = lean_box(0);
v_isShared_1518_ = v_isSharedCheck_1522_;
goto v_resetjp_1516_;
}
v_resetjp_1516_:
{
lean_object* v___x_1520_; 
if (v_isShared_1518_ == 0)
{
lean_ctor_set_tag(v___x_1517_, 1);
v___x_1520_ = v___x_1517_;
goto v_reusejp_1519_;
}
else
{
lean_object* v_reuseFailAlloc_1521_; 
v_reuseFailAlloc_1521_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1521_, 0, v_a_1515_);
v___x_1520_ = v_reuseFailAlloc_1521_;
goto v_reusejp_1519_;
}
v_reusejp_1519_:
{
v___y_1440_ = v___y_1466_;
v___y_1441_ = v___y_1470_;
v___y_1442_ = v___y_1471_;
v___y_1443_ = v___y_1472_;
v___y_1444_ = v___y_1509_;
v___y_1445_ = v___y_1473_;
v___y_1446_ = v___x_1513_;
v___y_1447_ = v___y_1475_;
v___y_1448_ = v___y_1477_;
v___y_1449_ = v___y_1478_;
v___y_1450_ = v___y_1479_;
v___y_1451_ = v___y_1480_;
v___y_1452_ = v___y_1481_;
v_a_1453_ = v___x_1520_;
goto v___jp_1439_;
}
}
}
else
{
lean_object* v_a_1523_; lean_object* v___x_1525_; uint8_t v_isShared_1526_; uint8_t v_isSharedCheck_1530_; 
v_a_1523_ = lean_ctor_get(v___x_1514_, 0);
v_isSharedCheck_1530_ = !lean_is_exclusive(v___x_1514_);
if (v_isSharedCheck_1530_ == 0)
{
v___x_1525_ = v___x_1514_;
v_isShared_1526_ = v_isSharedCheck_1530_;
goto v_resetjp_1524_;
}
else
{
lean_inc(v_a_1523_);
lean_dec(v___x_1514_);
v___x_1525_ = lean_box(0);
v_isShared_1526_ = v_isSharedCheck_1530_;
goto v_resetjp_1524_;
}
v_resetjp_1524_:
{
lean_object* v___x_1528_; 
if (v_isShared_1526_ == 0)
{
lean_ctor_set_tag(v___x_1525_, 0);
v___x_1528_ = v___x_1525_;
goto v_reusejp_1527_;
}
else
{
lean_object* v_reuseFailAlloc_1529_; 
v_reuseFailAlloc_1529_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1529_, 0, v_a_1523_);
v___x_1528_ = v_reuseFailAlloc_1529_;
goto v_reusejp_1527_;
}
v_reusejp_1527_:
{
v___y_1440_ = v___y_1466_;
v___y_1441_ = v___y_1470_;
v___y_1442_ = v___y_1471_;
v___y_1443_ = v___y_1472_;
v___y_1444_ = v___y_1509_;
v___y_1445_ = v___y_1473_;
v___y_1446_ = v___x_1513_;
v___y_1447_ = v___y_1475_;
v___y_1448_ = v___y_1477_;
v___y_1449_ = v___y_1478_;
v___y_1450_ = v___y_1479_;
v___y_1451_ = v___y_1480_;
v___y_1452_ = v___y_1481_;
v_a_1453_ = v___x_1528_;
goto v___jp_1439_;
}
}
}
}
else
{
lean_object* v___x_1531_; lean_object* v___x_1532_; 
v___x_1531_ = lean_io_get_num_heartbeats();
lean_inc(v___y_1477_);
lean_inc_ref(v___y_1473_);
lean_inc(v___y_1479_);
lean_inc_ref(v___y_1481_);
v___x_1532_ = lean_apply_5(v___y_1469_, v___y_1481_, v___y_1479_, v___y_1473_, v___y_1477_, lean_box(0));
if (lean_ptr_tag(v___x_1532_) == 0)
{
lean_object* v_a_1533_; lean_object* v___x_1535_; uint8_t v_isShared_1536_; uint8_t v_isSharedCheck_1540_; 
v_a_1533_ = lean_ctor_get(v___x_1532_, 0);
v_isSharedCheck_1540_ = !lean_is_exclusive(v___x_1532_);
if (v_isSharedCheck_1540_ == 0)
{
v___x_1535_ = v___x_1532_;
v_isShared_1536_ = v_isSharedCheck_1540_;
goto v_resetjp_1534_;
}
else
{
lean_inc(v_a_1533_);
lean_dec(v___x_1532_);
v___x_1535_ = lean_box(0);
v_isShared_1536_ = v_isSharedCheck_1540_;
goto v_resetjp_1534_;
}
v_resetjp_1534_:
{
lean_object* v___x_1538_; 
if (v_isShared_1536_ == 0)
{
lean_ctor_set_tag(v___x_1535_, 1);
v___x_1538_ = v___x_1535_;
goto v_reusejp_1537_;
}
else
{
lean_object* v_reuseFailAlloc_1539_; 
v_reuseFailAlloc_1539_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1539_, 0, v_a_1533_);
v___x_1538_ = v_reuseFailAlloc_1539_;
goto v_reusejp_1537_;
}
v_reusejp_1537_:
{
v___y_1417_ = v___y_1466_;
v___y_1418_ = v___y_1470_;
v___y_1419_ = v___y_1471_;
v___y_1420_ = v___y_1472_;
v___y_1421_ = v___y_1509_;
v___y_1422_ = v___y_1473_;
v___y_1423_ = v___x_1531_;
v___y_1424_ = v___y_1475_;
v___y_1425_ = v___y_1477_;
v___y_1426_ = v___y_1478_;
v___y_1427_ = v___y_1479_;
v___y_1428_ = v___y_1480_;
v___y_1429_ = v___y_1481_;
v_a_1430_ = v___x_1538_;
goto v___jp_1416_;
}
}
}
else
{
lean_object* v_a_1541_; lean_object* v___x_1543_; uint8_t v_isShared_1544_; uint8_t v_isSharedCheck_1548_; 
v_a_1541_ = lean_ctor_get(v___x_1532_, 0);
v_isSharedCheck_1548_ = !lean_is_exclusive(v___x_1532_);
if (v_isSharedCheck_1548_ == 0)
{
v___x_1543_ = v___x_1532_;
v_isShared_1544_ = v_isSharedCheck_1548_;
goto v_resetjp_1542_;
}
else
{
lean_inc(v_a_1541_);
lean_dec(v___x_1532_);
v___x_1543_ = lean_box(0);
v_isShared_1544_ = v_isSharedCheck_1548_;
goto v_resetjp_1542_;
}
v_resetjp_1542_:
{
lean_object* v___x_1546_; 
if (v_isShared_1544_ == 0)
{
lean_ctor_set_tag(v___x_1543_, 0);
v___x_1546_ = v___x_1543_;
goto v_reusejp_1545_;
}
else
{
lean_object* v_reuseFailAlloc_1547_; 
v_reuseFailAlloc_1547_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1547_, 0, v_a_1541_);
v___x_1546_ = v_reuseFailAlloc_1547_;
goto v_reusejp_1545_;
}
v_reusejp_1545_:
{
v___y_1417_ = v___y_1466_;
v___y_1418_ = v___y_1470_;
v___y_1419_ = v___y_1471_;
v___y_1420_ = v___y_1472_;
v___y_1421_ = v___y_1509_;
v___y_1422_ = v___y_1473_;
v___y_1423_ = v___x_1531_;
v___y_1424_ = v___y_1475_;
v___y_1425_ = v___y_1477_;
v___y_1426_ = v___y_1478_;
v___y_1427_ = v___y_1479_;
v___y_1428_ = v___y_1480_;
v___y_1429_ = v___y_1481_;
v_a_1430_ = v___x_1546_;
goto v___jp_1416_;
}
}
}
}
}
}
}
v___jp_1553_:
{
lean_object* v_toCold_1572_; lean_object* v_currRecDepth_1573_; lean_object* v_ref_1574_; uint8_t v_suppressElabErrors_1575_; uint8_t v_checkDeprecated_1576_; uint8_t v_isRecordingDeps_1577_; 
v_toCold_1572_ = lean_ctor_get(v___y_1570_, 0);
lean_inc_ref(v_toCold_1572_);
v_currRecDepth_1573_ = lean_ctor_get(v___y_1570_, 1);
lean_inc(v_currRecDepth_1573_);
v_ref_1574_ = lean_ctor_get(v___y_1570_, 2);
lean_inc(v_ref_1574_);
v_suppressElabErrors_1575_ = lean_ctor_get_uint8(v___y_1570_, sizeof(void*)*3 + 2);
v_checkDeprecated_1576_ = lean_ctor_get_uint8(v___y_1570_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1577_ = lean_ctor_get_uint8(v___y_1570_, sizeof(void*)*3 + 4);
lean_dec_ref(v___y_1570_);
v___y_1466_ = v___y_1554_;
v___y_1467_ = v___y_1555_;
v___y_1468_ = v___y_1556_;
v___y_1469_ = v___y_1557_;
v___y_1470_ = v___y_1558_;
v___y_1471_ = v___y_1559_;
v___y_1472_ = v___y_1560_;
v___y_1473_ = v___y_1561_;
v___y_1474_ = v___y_1562_;
v___y_1475_ = v___y_1563_;
v___y_1476_ = v___y_1564_;
v___y_1477_ = v___y_1565_;
v___y_1478_ = v___y_1566_;
v___y_1479_ = v___y_1567_;
v___y_1480_ = v___y_1568_;
v___y_1481_ = v___y_1569_;
v_toCold_1482_ = v_toCold_1572_;
v_currRecDepth_1483_ = v_currRecDepth_1573_;
v_ref_1484_ = v_ref_1574_;
v_suppressElabErrors_1485_ = v_suppressElabErrors_1575_;
v_checkDeprecated_1486_ = v_checkDeprecated_1576_;
v_isRecordingDeps_1487_ = v_isRecordingDeps_1577_;
v___y_1488_ = v___y_1571_;
goto v___jp_1465_;
}
v___jp_1578_:
{
lean_object* v___x_1596_; lean_object* v_env_1597_; lean_object* v_nextMacroScope_1598_; lean_object* v_ngen_1599_; lean_object* v_auxDeclNGen_1600_; lean_object* v_traceState_1601_; lean_object* v_recordedDeps_1602_; lean_object* v_messages_1603_; lean_object* v_infoState_1604_; lean_object* v_snapshotTasks_1605_; lean_object* v___x_1607_; uint8_t v_isShared_1608_; uint8_t v_isSharedCheck_1615_; 
v___x_1596_ = lean_st_ref_take(v___y_1591_);
v_env_1597_ = lean_ctor_get(v___x_1596_, 0);
v_nextMacroScope_1598_ = lean_ctor_get(v___x_1596_, 1);
v_ngen_1599_ = lean_ctor_get(v___x_1596_, 2);
v_auxDeclNGen_1600_ = lean_ctor_get(v___x_1596_, 3);
v_traceState_1601_ = lean_ctor_get(v___x_1596_, 4);
v_recordedDeps_1602_ = lean_ctor_get(v___x_1596_, 6);
v_messages_1603_ = lean_ctor_get(v___x_1596_, 7);
v_infoState_1604_ = lean_ctor_get(v___x_1596_, 8);
v_snapshotTasks_1605_ = lean_ctor_get(v___x_1596_, 9);
v_isSharedCheck_1615_ = !lean_is_exclusive(v___x_1596_);
if (v_isSharedCheck_1615_ == 0)
{
lean_object* v_unused_1616_; 
v_unused_1616_ = lean_ctor_get(v___x_1596_, 5);
lean_dec(v_unused_1616_);
v___x_1607_ = v___x_1596_;
v_isShared_1608_ = v_isSharedCheck_1615_;
goto v_resetjp_1606_;
}
else
{
lean_inc(v_snapshotTasks_1605_);
lean_inc(v_infoState_1604_);
lean_inc(v_messages_1603_);
lean_inc(v_recordedDeps_1602_);
lean_inc(v_traceState_1601_);
lean_inc(v_auxDeclNGen_1600_);
lean_inc(v_ngen_1599_);
lean_inc(v_nextMacroScope_1598_);
lean_inc(v_env_1597_);
lean_dec(v___x_1596_);
v___x_1607_ = lean_box(0);
v_isShared_1608_ = v_isSharedCheck_1615_;
goto v_resetjp_1606_;
}
v_resetjp_1606_:
{
lean_object* v___x_1609_; lean_object* v___x_1610_; lean_object* v___x_1612_; 
v___x_1609_ = l_Lean_Kernel_enableDiag(v_env_1597_, v___y_1580_);
v___x_1610_ = lean_obj_once(&l_Lean_Meta_isLevelDefEqAuxImpl___closed__2, &l_Lean_Meta_isLevelDefEqAuxImpl___closed__2_once, _init_l_Lean_Meta_isLevelDefEqAuxImpl___closed__2);
if (v_isShared_1608_ == 0)
{
lean_ctor_set(v___x_1607_, 5, v___x_1610_);
lean_ctor_set(v___x_1607_, 0, v___x_1609_);
v___x_1612_ = v___x_1607_;
goto v_reusejp_1611_;
}
else
{
lean_object* v_reuseFailAlloc_1614_; 
v_reuseFailAlloc_1614_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1614_, 0, v___x_1609_);
lean_ctor_set(v_reuseFailAlloc_1614_, 1, v_nextMacroScope_1598_);
lean_ctor_set(v_reuseFailAlloc_1614_, 2, v_ngen_1599_);
lean_ctor_set(v_reuseFailAlloc_1614_, 3, v_auxDeclNGen_1600_);
lean_ctor_set(v_reuseFailAlloc_1614_, 4, v_traceState_1601_);
lean_ctor_set(v_reuseFailAlloc_1614_, 5, v___x_1610_);
lean_ctor_set(v_reuseFailAlloc_1614_, 6, v_recordedDeps_1602_);
lean_ctor_set(v_reuseFailAlloc_1614_, 7, v_messages_1603_);
lean_ctor_set(v_reuseFailAlloc_1614_, 8, v_infoState_1604_);
lean_ctor_set(v_reuseFailAlloc_1614_, 9, v_snapshotTasks_1605_);
v___x_1612_ = v_reuseFailAlloc_1614_;
goto v_reusejp_1611_;
}
v_reusejp_1611_:
{
lean_object* v___x_1613_; 
v___x_1613_ = lean_st_ref_put(v___y_1591_, v___x_1612_);
lean_inc_ref(v___y_1581_);
v___y_1554_ = v___y_1579_;
v___y_1555_ = v___y_1581_;
v___y_1556_ = v___y_1582_;
v___y_1557_ = v___y_1583_;
v___y_1558_ = v___y_1584_;
v___y_1559_ = v___y_1585_;
v___y_1560_ = v___y_1586_;
v___y_1561_ = v___y_1587_;
v___y_1562_ = v___y_1588_;
v___y_1563_ = v___y_1589_;
v___y_1564_ = v___y_1590_;
v___y_1565_ = v___y_1591_;
v___y_1566_ = v___y_1592_;
v___y_1567_ = v___y_1593_;
v___y_1568_ = v___y_1594_;
v___y_1569_ = v___y_1595_;
v___y_1570_ = v___y_1581_;
v___y_1571_ = v___y_1591_;
goto v___jp_1553_;
}
}
}
v___jp_1617_:
{
if (v___y_1633_ == 0)
{
lean_inc_ref(v___y_1619_);
v___y_1554_ = v___y_1618_;
v___y_1555_ = v___y_1619_;
v___y_1556_ = v___y_1620_;
v___y_1557_ = v___y_1621_;
v___y_1558_ = v___y_1622_;
v___y_1559_ = v___y_1623_;
v___y_1560_ = v___y_1624_;
v___y_1561_ = v___y_1625_;
v___y_1562_ = v___y_1626_;
v___y_1563_ = v___y_1627_;
v___y_1564_ = v___y_1628_;
v___y_1565_ = v___y_1629_;
v___y_1566_ = v___y_1630_;
v___y_1567_ = v___y_1631_;
v___y_1568_ = v___y_1632_;
v___y_1569_ = v___y_1634_;
v___y_1570_ = v___y_1619_;
v___y_1571_ = v___y_1629_;
goto v___jp_1553_;
}
else
{
v___y_1579_ = v___y_1618_;
v___y_1580_ = v___y_1635_;
v___y_1581_ = v___y_1619_;
v___y_1582_ = v___y_1620_;
v___y_1583_ = v___y_1621_;
v___y_1584_ = v___y_1622_;
v___y_1585_ = v___y_1623_;
v___y_1586_ = v___y_1624_;
v___y_1587_ = v___y_1625_;
v___y_1588_ = v___y_1626_;
v___y_1589_ = v___y_1627_;
v___y_1590_ = v___y_1628_;
v___y_1591_ = v___y_1629_;
v___y_1592_ = v___y_1630_;
v___y_1593_ = v___y_1631_;
v___y_1594_ = v___y_1632_;
v___y_1595_ = v___y_1634_;
goto v___jp_1578_;
}
}
v___jp_1636_:
{
lean_object* v___y_1657_; uint8_t v___y_1658_; lean_object* v_ref_1659_; lean_object* v___x_1660_; lean_object* v___x_1661_; uint8_t v___x_1662_; lean_object* v___x_1663_; lean_object* v___x_1664_; lean_object* v___x_1665_; lean_object* v___x_1666_; lean_object* v___x_1667_; lean_object* v___x_1668_; uint16_t v___x_1669_; lean_object* v___x_1670_; lean_object* v_env_1671_; uint8_t v___x_1672_; uint16_t v___x_1673_; uint16_t v___x_1674_; uint16_t v___x_1675_; uint8_t v___x_1676_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__1___redArg(v___y_1648_);
v___y_1657_ = _res.v0;
v___y_1658_ = _res.v1;
}
v_ref_1659_ = l_Lean_replaceRef(v___y_1643_, v___y_1643_);
lean_inc(v_ref_1659_);
lean_inc(v___y_1656_);
lean_inc_ref(v___y_1638_);
v___x_1660_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1660_, 0, v___y_1638_);
lean_ctor_set(v___x_1660_, 1, v___y_1656_);
lean_ctor_set(v___x_1660_, 2, v_ref_1659_);
lean_ctor_set_uint16(v___x_1660_, sizeof(void*)*3, v___y_1639_);
lean_ctor_set_uint8(v___x_1660_, sizeof(void*)*3 + 2, v___y_1640_);
lean_ctor_set_uint8(v___x_1660_, sizeof(void*)*3 + 3, v___y_1637_);
lean_ctor_set_uint8(v___x_1660_, sizeof(void*)*3 + 4, v___y_1651_);
v___x_1661_ = ((lean_object*)(l_Lean_Meta_isLevelDefEqAuxImpl___closed__5));
v___x_1662_ = 0;
v___x_1663_ = l_Lean_MessageData_ofLevel(v___y_1652_);
v___x_1664_ = lean_obj_once(&l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_postponeIsLevelDefEq___closed__4, &l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_postponeIsLevelDefEq___closed__4_once, _init_l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_postponeIsLevelDefEq___closed__4);
v___x_1665_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1665_, 0, v___x_1663_);
lean_ctor_set(v___x_1665_, 1, v___x_1664_);
v___x_1666_ = l_Lean_MessageData_ofLevel(v___y_1646_);
v___x_1667_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1667_, 0, v___x_1665_);
lean_ctor_set(v___x_1667_, 1, v___x_1666_);
lean_inc_ref(v___y_1647_);
v___x_1668_ = l_Lean_Options_set___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__2(v___y_1647_, v___x_1661_, v___x_1662_);
v___x_1669_ = l_Lean_OptionFlags_ofOptions(v___x_1668_);
v___x_1670_ = lean_st_ref_get(v___y_1648_);
v_env_1671_ = lean_ctor_get(v___x_1670_, 0);
lean_inc_ref(v_env_1671_);
lean_dec(v___x_1670_);
v___x_1672_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_1671_);
lean_dec_ref(v_env_1671_);
v___x_1673_ = 512;
v___x_1674_ = lean_uint16_land(v___x_1669_, v___x_1673_);
v___x_1675_ = 0;
v___x_1676_ = lean_uint16_dec_eq(v___x_1674_, v___x_1675_);
if (v___x_1676_ == 0)
{
if (v___y_1653_ == 0)
{
lean_dec(v_ref_1659_);
v___y_1618_ = v___y_1657_;
v___y_1619_ = v___x_1660_;
v___y_1620_ = v___x_1669_;
v___y_1621_ = v___y_1642_;
v___y_1622_ = v___y_1641_;
v___y_1623_ = v___y_1643_;
v___y_1624_ = v___y_1644_;
v___y_1625_ = v___y_1645_;
v___y_1626_ = v___x_1668_;
v___y_1627_ = v___y_1647_;
v___y_1628_ = v___x_1667_;
v___y_1629_ = v___y_1648_;
v___y_1630_ = v___y_1649_;
v___y_1631_ = v___y_1650_;
v___y_1632_ = v___y_1654_;
v___y_1633_ = v___x_1672_;
v___y_1634_ = v___y_1655_;
v___y_1635_ = v___y_1653_;
goto v___jp_1617_;
}
else
{
if (v___x_1672_ == 0)
{
lean_dec(v_ref_1659_);
v___y_1579_ = v___y_1657_;
v___y_1580_ = v___y_1653_;
v___y_1581_ = v___x_1660_;
v___y_1582_ = v___x_1669_;
v___y_1583_ = v___y_1642_;
v___y_1584_ = v___y_1641_;
v___y_1585_ = v___y_1643_;
v___y_1586_ = v___y_1644_;
v___y_1587_ = v___y_1645_;
v___y_1588_ = v___x_1668_;
v___y_1589_ = v___y_1647_;
v___y_1590_ = v___x_1667_;
v___y_1591_ = v___y_1648_;
v___y_1592_ = v___y_1649_;
v___y_1593_ = v___y_1650_;
v___y_1594_ = v___y_1654_;
v___y_1595_ = v___y_1655_;
goto v___jp_1578_;
}
else
{
lean_inc(v___y_1656_);
lean_inc_ref(v___y_1638_);
v___y_1466_ = v___y_1657_;
v___y_1467_ = v___x_1660_;
v___y_1468_ = v___x_1669_;
v___y_1469_ = v___y_1642_;
v___y_1470_ = v___y_1641_;
v___y_1471_ = v___y_1643_;
v___y_1472_ = v___y_1644_;
v___y_1473_ = v___y_1645_;
v___y_1474_ = v___x_1668_;
v___y_1475_ = v___y_1647_;
v___y_1476_ = v___x_1667_;
v___y_1477_ = v___y_1648_;
v___y_1478_ = v___y_1649_;
v___y_1479_ = v___y_1650_;
v___y_1480_ = v___y_1654_;
v___y_1481_ = v___y_1655_;
v_toCold_1482_ = v___y_1638_;
v_currRecDepth_1483_ = v___y_1656_;
v_ref_1484_ = v_ref_1659_;
v_suppressElabErrors_1485_ = v___y_1640_;
v_checkDeprecated_1486_ = v___y_1637_;
v_isRecordingDeps_1487_ = v___y_1651_;
v___y_1488_ = v___y_1648_;
goto v___jp_1465_;
}
}
}
else
{
lean_dec(v_ref_1659_);
v___y_1618_ = v___y_1657_;
v___y_1619_ = v___x_1660_;
v___y_1620_ = v___x_1669_;
v___y_1621_ = v___y_1642_;
v___y_1622_ = v___y_1641_;
v___y_1623_ = v___y_1643_;
v___y_1624_ = v___y_1644_;
v___y_1625_ = v___y_1645_;
v___y_1626_ = v___x_1668_;
v___y_1627_ = v___y_1647_;
v___y_1628_ = v___x_1667_;
v___y_1629_ = v___y_1648_;
v___y_1630_ = v___y_1649_;
v___y_1631_ = v___y_1650_;
v___y_1632_ = v___y_1654_;
v___y_1633_ = v___x_1672_;
v___y_1634_ = v___y_1655_;
v___y_1635_ = v___x_1662_;
goto v___jp_1617_;
}
}
v___jp_1677_:
{
lean_object* v_toCold_1684_; lean_object* v_options_1685_; lean_object* v_currRecDepth_1686_; lean_object* v_ref_1687_; uint16_t v_optionFlags_1688_; uint8_t v_suppressElabErrors_1689_; uint8_t v_checkDeprecated_1690_; uint8_t v_isRecordingDeps_1691_; lean_object* v_inheritedTraceOptions_1692_; uint8_t v_hasTrace_1693_; lean_object* v___x_1694_; lean_object* v___x_1695_; lean_object* v___x_1696_; lean_object* v___x_1697_; uint8_t v___x_1698_; uint8_t v___x_1699_; lean_object* v___x_1700_; lean_object* v___x_1701_; lean_object* v___y_1702_; 
v_toCold_1684_ = lean_ctor_get(v___y_1682_, 0);
v_options_1685_ = lean_ctor_get(v_toCold_1684_, 2);
v_currRecDepth_1686_ = lean_ctor_get(v___y_1682_, 1);
v_ref_1687_ = lean_ctor_get(v___y_1682_, 2);
v_optionFlags_1688_ = lean_ctor_get_uint16(v___y_1682_, sizeof(void*)*3);
v_suppressElabErrors_1689_ = lean_ctor_get_uint8(v___y_1682_, sizeof(void*)*3 + 2);
v_checkDeprecated_1690_ = lean_ctor_get_uint8(v___y_1682_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1691_ = lean_ctor_get_uint8(v___y_1682_, sizeof(void*)*3 + 4);
v_inheritedTraceOptions_1692_ = lean_ctor_get(v_toCold_1684_, 11);
v_hasTrace_1693_ = lean_ctor_get_uint8(v_options_1685_, sizeof(void*)*1);
v___x_1694_ = ((lean_object*)(l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__4));
v___x_1695_ = ((lean_object*)(l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax___closed__5));
v___x_1696_ = l_Lean_Level_getLevelOffset(v_lhs_1678_);
v___x_1697_ = l_Lean_Level_getLevelOffset(v_rhs_1679_);
v___x_1698_ = lean_level_eq(v___x_1696_, v___x_1697_);
lean_dec(v___x_1697_);
lean_dec(v___x_1696_);
v___x_1699_ = 1;
v___x_1700_ = lean_box(v___x_1698_);
v___x_1701_ = lean_box(v___x_1699_);
lean_inc(v_rhs_1679_);
lean_inc(v_lhs_1678_);
v___y_1702_ = lean_alloc_closure((void*)(l_Lean_Meta_isLevelDefEqAuxImpl___lam__0___boxed), 11, 6);
lean_closure_set(v___y_1702_, 0, v___x_1700_);
lean_closure_set(v___y_1702_, 1, v___x_1694_);
lean_closure_set(v___y_1702_, 2, v___x_1695_);
lean_closure_set(v___y_1702_, 3, v_lhs_1678_);
lean_closure_set(v___y_1702_, 4, v_rhs_1679_);
lean_closure_set(v___y_1702_, 5, v___x_1701_);
if (v_hasTrace_1693_ == 0)
{
lean_object* v___x_1703_; 
lean_dec_ref(v___y_1702_);
{
struct lean_results_1 _res = l_Lean_Meta_isLevelDefEqAuxImpl___lam__0(v___x_1698_, v___x_1694_, v___x_1695_, v_lhs_1678_, v_rhs_1679_, v___x_1699_, v___y_1680_, v___y_1681_, v___y_1682_, v___y_1683_);
v___x_1703_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1703_, 0, _res.v0);
}
return v___x_1703_;
}
else
{
lean_object* v___x_1704_; lean_object* v___x_1705_; lean_object* v___x_1706_; uint8_t v___x_1707_; 
v___x_1704_ = ((lean_object*)(l_Lean_Meta_isLevelDefEqAuxImpl___closed__6));
v___x_1705_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_LevelDefEq_0__Lean_Meta_solveSelfMax_spec__2___closed__0));
v___x_1706_ = lean_obj_once(&l_Lean_Meta_isLevelDefEqAuxImpl___closed__7, &l_Lean_Meta_isLevelDefEqAuxImpl___closed__7_once, _init_l_Lean_Meta_isLevelDefEqAuxImpl___closed__7);
v___x_1707_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1692_, v_options_1685_, v___x_1706_);
if (v___x_1707_ == 0)
{
lean_object* v___x_1708_; uint8_t v___x_1709_; 
v___x_1708_ = l_Lean_trace_profiler;
v___x_1709_ = l_Lean_Option_get___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__4(v_options_1685_, v___x_1708_);
if (v___x_1709_ == 0)
{
lean_object* v___x_1710_; 
lean_dec_ref(v___y_1702_);
{
struct lean_results_1 _res = l_Lean_Meta_isLevelDefEqAuxImpl___lam__0(v___x_1698_, v___x_1694_, v___x_1695_, v_lhs_1678_, v_rhs_1679_, v___x_1699_, v___y_1680_, v___y_1681_, v___y_1682_, v___y_1683_);
v___x_1710_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1710_, 0, _res.v0);
}
return v___x_1710_;
}
else
{
v___y_1637_ = v_checkDeprecated_1690_;
v___y_1638_ = v_toCold_1684_;
v___y_1639_ = v_optionFlags_1688_;
v___y_1640_ = v_suppressElabErrors_1689_;
v___y_1641_ = v___x_1704_;
v___y_1642_ = v___y_1702_;
v___y_1643_ = v_ref_1687_;
v___y_1644_ = v___x_1699_;
v___y_1645_ = v___y_1682_;
v___y_1646_ = v_rhs_1679_;
v___y_1647_ = v_options_1685_;
v___y_1648_ = v___y_1683_;
v___y_1649_ = v___x_1705_;
v___y_1650_ = v___y_1681_;
v___y_1651_ = v_isRecordingDeps_1691_;
v___y_1652_ = v_lhs_1678_;
v___y_1653_ = v_hasTrace_1693_;
v___y_1654_ = v___x_1707_;
v___y_1655_ = v___y_1680_;
v___y_1656_ = v_currRecDepth_1686_;
goto v___jp_1636_;
}
}
else
{
v___y_1637_ = v_checkDeprecated_1690_;
v___y_1638_ = v_toCold_1684_;
v___y_1639_ = v_optionFlags_1688_;
v___y_1640_ = v_suppressElabErrors_1689_;
v___y_1641_ = v___x_1704_;
v___y_1642_ = v___y_1702_;
v___y_1643_ = v_ref_1687_;
v___y_1644_ = v___x_1699_;
v___y_1645_ = v___y_1682_;
v___y_1646_ = v_rhs_1679_;
v___y_1647_ = v_options_1685_;
v___y_1648_ = v___y_1683_;
v___y_1649_ = v___x_1705_;
v___y_1650_ = v___y_1681_;
v___y_1651_ = v_isRecordingDeps_1691_;
v___y_1652_ = v_lhs_1678_;
v___y_1653_ = v_hasTrace_1693_;
v___y_1654_ = v___x_1707_;
v___y_1655_ = v___y_1680_;
v___y_1656_ = v_currRecDepth_1686_;
goto v___jp_1636_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isLevelDefEqAuxImpl___boxed(lean_object* v_x_1714_, lean_object* v_x_1715_, lean_object* v_a_1716_, lean_object* v_a_1717_, lean_object* v_a_1718_, lean_object* v_a_1719_, lean_object* v_a_1720_){
_start:
{
lean_object* v_res_1721_; 
v_res_1721_ = lean_is_level_def_eq(v_x_1714_, v_x_1715_, v_a_1716_, v_a_1717_, v_a_1718_, v_a_1719_);
lean_dec(v_a_1719_);
lean_dec_ref(v_a_1718_);
lean_dec(v_a_1717_);
lean_dec_ref(v_a_1716_);
return v_res_1721_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__5_spec__6(lean_object* v_00_u03b1_1722_, lean_object* v_x_1723_, lean_object* v___y_1724_, lean_object* v___y_1725_, lean_object* v___y_1726_, lean_object* v___y_1727_){
_start:
{
return l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__5_spec__6___redArg(v_x_1723_);
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__5_spec__6___boxed(lean_object* v_00_u03b1_1731_, lean_object* v_x_1732_, lean_object* v___y_1733_, lean_object* v___y_1734_, lean_object* v___y_1735_, lean_object* v___y_1736_, lean_object* v___y_1737_){
_start:
{
lean_object* v_res_1738_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNodeBefore_postCallback___at___00Lean_Meta_isLevelDefEqAuxImpl_spec__5_spec__6(v_00_u03b1_1731_, v_x_1732_, v___y_1733_, v___y_1734_, v___y_1735_, v___y_1736_);
v_res_1738_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1738_, 0, _res.v0);
}
lean_dec(v___y_1736_);
lean_dec_ref(v___y_1735_);
lean_dec(v___y_1734_);
lean_dec_ref(v___y_1733_);
lean_dec_ref(v_x_1732_);
return v_res_1738_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_1795_; uint8_t v___x_1796_; lean_object* v___x_1797_; lean_object* v___y_1798_; uint8_t v___y_1799_; 
v___x_1795_ = ((lean_object*)(l_Lean_Meta_isLevelDefEqAuxImpl___closed__6));
v___x_1796_ = 0;
v___x_1797_ = ((lean_object*)(l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn___closed__22_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2_));
{
struct lean_results_1 _res = l_Lean_registerTraceClass(v___x_1795_, v___x_1796_, v___x_1797_);
v___y_1798_ = _res.v0;
v___y_1799_ = _res.v1;
}
if (v___y_1799_ == 0)
{
lean_object* v___x_1800_; uint8_t v___x_1801_; 
lean_dec(v___y_1798_);
v___x_1800_ = ((lean_object*)(l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_postponeIsLevelDefEq___closed__1));
v___x_1801_ = 1;
return l_Lean_registerTraceClass(v___x_1800_, v___x_1801_, v___x_1797_);
}
else
{
struct lean_results_1 _res = {v___y_1798_, v___y_1799_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2____boxed(lean_object* v_a_1804_){
_start:
{
lean_object* v_res_1805_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2_();
v_res_1805_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1805_, 0, _res.v0);
}
return v_res_1805_;
}
}
lean_object* runtime_initialize_Lean_Util_CollectMVars(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_DecLevel(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_HasAssignableMVar(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_LevelDefEq(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Util_CollectMVars(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_DecLevel(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_HasAssignableMVar(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_LevelDefEq_0__Lean_Meta_initFn_00___x40_Lean_Meta_LevelDefEq_1935786688____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_LevelDefEq(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Util_CollectMVars(uint8_t builtin);
lean_object* initialize_Lean_Meta_DecLevel(uint8_t builtin);
lean_object* initialize_Lean_Meta_HasAssignableMVar(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_LevelDefEq(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Util_CollectMVars(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_DecLevel(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_HasAssignableMVar(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_LevelDefEq(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_LevelDefEq(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_LevelDefEq(builtin);
}
#ifdef __cplusplus
}
#endif
