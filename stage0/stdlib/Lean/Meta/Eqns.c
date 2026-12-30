// Lean compiler output
// Module: Lean.Meta.Eqns
// Imports: public import Lean.Meta.Match.MatcherInfo public import Lean.DefEqAttrib public import Lean.Meta.RecExt public import Lean.Meta.LetToHave import Lean.Meta.AppBuilder public import Lean.Meta.ExprDefEq public import Lean.Meta.WHNF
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
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_registerEnvExtension___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t lean_string_memcmp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_String_Slice_Pos_nextn(lean_object*, lean_object*, lean_object*);
uint8_t l_String_Slice_isNat(lean_object*);
lean_object* l_Lean_privateToUserName(lean_object*);
uint8_t l_Lean_Environment_isSafeDefinition(lean_object*, lean_object*);
uint8_t l_Lean_Meta_isMatcherCore(lean_object*, lean_object*);
uint8_t l_Lean_Environment_hasExposedBody(lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_mkPrivateName(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_findAsync_x3f(lean_object*, lean_object*, uint8_t);
lean_object* lean_task_get_own(lean_object*);
struct lean_results_1 l_Lean_Meta_isProp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
uint8_t l_Lean_Environment_containsOnBranch(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_register_option(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isRecursiveDefinition___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_mkLevelParam(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkForallFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_letToHave(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEqRefl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Environment_hasUnsafe(lean_object*, lean_object*);
struct lean_results_1 l_Lean_addDecl(lean_object*, uint8_t, lean_object*, lean_object*);
struct lean_results_1 l_Lean_inferDefEqAttr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_maxRecDepth;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Kernel_enableDiag(lean_object*, uint8_t);
uint16_t l_Lean_OptionFlags_ofOptions(lean_object*);
uint8_t l_Lean_Kernel_isDiagnosticsEnabled(lean_object*);
uint16_t lean_uint16_land(uint16_t, uint16_t);
uint8_t lean_uint16_dec_eq(uint16_t, uint16_t);
struct lean_results_1 l_Lean_mkMapDeclarationExtension___redArg(lean_object*, lean_object*, uint8_t, lean_object*);
lean_object* l_Lean_MapDeclarationExtension_find_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Name_isPrefixOf(lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_smartUnfolding;
extern lean_object* l_Lean_Meta_backward_whnf_reducibleClassField;
extern lean_object* l_Lean_Meta_backward_isDefEq_respectTransparency_types;
extern lean_object* l_Lean_Meta_backward_isDefEq_respectTransparency;
extern lean_object* l_Lean_backward_defeqAttrib_useBackward;
lean_object* l_Lean_Core_instMonadWithOptionsCoreM_reportViolation(lean_object*);
struct lean_results_1 l_Lean_Meta_realizeConst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_registerReservedNamePredicate(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_toArray___redArg(lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
extern lean_object* l_Lean_trace_profiler;
lean_object* l_Lean_PersistentArray_append___redArg(lean_object*, lean_object*);
double lean_float_sub(double, double);
uint8_t lean_float_decLt(double, double);
extern lean_object* l_Lean_trace_profiler_useHeartbeats;
extern lean_object* l_Lean_trace_profiler_threshold;
double lean_float_of_nat(lean_object*);
double lean_float_div(double, double);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_MapDeclarationExtension_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
uint64_t l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(lean_object*);
lean_object* lean_io_mono_nanos_now();
lean_object* lean_io_get_num_heartbeats();
struct lean_results_1 l_Lean_registerReservedNameAction(lean_object*);
struct lean_results_1 l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
uint8_t l_Lean_initializing();
lean_object* lean_mk_io_user_error(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "backward"};
static const lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "eqns"};
static const lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "nonrecursive"};
static const lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(77, 196, 98, 49, 58, 220, 29, 220)}};
static const lean_ctor_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(235, 23, 21, 28, 3, 196, 180, 100)}};
static const lean_ctor_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(1, 23, 146, 109, 99, 186, 103, 88)}};
static const lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 74, .m_capacity = 74, .m_length = 73, .m_data = "Create fine-grained equational lemmas even for non-recursive definitions."};
static const lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "2026-03-30"};
static const lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value)}};
static const lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value)}};
static const lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(32, 38, 242, 87, 165, 12, 140, 145)}};
static const lean_ctor_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value_aux_2),((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(122, 217, 222, 73, 223, 67, 131, 25)}};
static const lean_ctor_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value_aux_3),((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(156, 7, 83, 198, 209, 69, 31, 191)}};
static const lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_backward_eqns_nonrecursive;
static const lean_string_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Eqns_1234379183____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "deepRecursiveSplit"};
static const lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Eqns_1234379183____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Eqns_1234379183____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Eqns_1234379183____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(77, 196, 98, 49, 58, 220, 29, 220)}};
static const lean_ctor_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Eqns_1234379183____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Eqns_1234379183____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(235, 23, 21, 28, 3, 196, 180, 100)}};
static const lean_ctor_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Eqns_1234379183____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Eqns_1234379183____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Eqns_1234379183____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(167, 67, 13, 105, 163, 80, 199, 218)}};
static const lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Eqns_1234379183____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Eqns_1234379183____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Eqns_1234379183____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 339, .m_capacity = 339, .m_length = 338, .m_data = "Create equational lemmas for recursive functions like for non-recursive functions. If disabled, match statements in recursive function definitions that do not contain recursive calls do not cause further splits in the equational lemmas. This was the behavior before Lean 4.12, and the purpose of this option is to help migrating old code."};
static const lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Eqns_1234379183____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Eqns_1234379183____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Eqns_1234379183____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Eqns_1234379183____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value)}};
static const lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Eqns_1234379183____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Eqns_1234379183____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Eqns_1234379183____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Eqns_1234379183____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Eqns_1234379183____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Eqns_1234379183____hygCtx___hyg_4__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Eqns_1234379183____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(32, 38, 242, 87, 165, 12, 140, 145)}};
static const lean_ctor_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Eqns_1234379183____hygCtx___hyg_4__value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Eqns_1234379183____hygCtx___hyg_4__value_aux_2),((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(122, 217, 222, 73, 223, 67, 131, 25)}};
static const lean_ctor_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Eqns_1234379183____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Eqns_1234379183____hygCtx___hyg_4__value_aux_3),((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Eqns_1234379183____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(226, 35, 35, 130, 249, 93, 79, 68)}};
static const lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Eqns_1234379183____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Eqns_1234379183____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_1234379183____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_1234379183____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_backward_eqns_deepRecursiveSplit;
static lean_once_cell_t l_Lean_Meta_eqnAffectingOptions___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_eqnAffectingOptions___closed__0;
LEAN_EXPORT lean_object* l_Lean_Meta_eqnAffectingOptions;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2__spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2__spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2__spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2__spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2__spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__0___closed__0_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__0___closed__0_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__0___closed__0_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2__value;
static const lean_array_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__0___closed__1_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__0___closed__1_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__0___closed__1_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2__value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2_(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2____boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2____boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "eqnOptionsExt"};
static const lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2__value_aux_1),((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(22, 76, 144, 60, 245, 252, 84, 163)}};
static const lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2__spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2__spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_eqnOptionsExt;
static const lean_string_object l_Lean_Meta_eqnThmSuffixBase___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "eq"};
static const lean_object* l_Lean_Meta_eqnThmSuffixBase___closed__0 = (const lean_object*)&l_Lean_Meta_eqnThmSuffixBase___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_eqnThmSuffixBase = (const lean_object*)&l_Lean_Meta_eqnThmSuffixBase___closed__0_value;
static const lean_string_object l_Lean_Meta_eqnThmSuffixBasePrefix___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "eq_"};
static const lean_object* l_Lean_Meta_eqnThmSuffixBasePrefix___closed__0 = (const lean_object*)&l_Lean_Meta_eqnThmSuffixBasePrefix___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_eqnThmSuffixBasePrefix = (const lean_object*)&l_Lean_Meta_eqnThmSuffixBasePrefix___closed__0_value;
static const lean_string_object l_Lean_Meta_eqn1ThmSuffix___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "eq_1"};
static const lean_object* l_Lean_Meta_eqn1ThmSuffix___closed__0 = (const lean_object*)&l_Lean_Meta_eqn1ThmSuffix___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_eqn1ThmSuffix = (const lean_object*)&l_Lean_Meta_eqn1ThmSuffix___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Meta_isEqnReservedNameSuffix(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isEqnReservedNameSuffix___boxed(lean_object*);
static const lean_string_object l_Lean_Meta_unfoldThmSuffix___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "eq_def"};
static const lean_object* l_Lean_Meta_unfoldThmSuffix___closed__0 = (const lean_object*)&l_Lean_Meta_unfoldThmSuffix___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_unfoldThmSuffix = (const lean_object*)&l_Lean_Meta_unfoldThmSuffix___closed__0_value;
static const lean_string_object l_Lean_Meta_eqUnfoldThmSuffix___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "eq_unfold"};
static const lean_object* l_Lean_Meta_eqUnfoldThmSuffix___closed__0 = (const lean_object*)&l_Lean_Meta_eqUnfoldThmSuffix___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_eqUnfoldThmSuffix = (const lean_object*)&l_Lean_Meta_eqUnfoldThmSuffix___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Meta_isEqnLikeSuffix(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isEqnLikeSuffix___boxed(lean_object*);
static const lean_ctor_object l_List_forIn_x27_loop___at___00Lean_Meta_declFromEqLikeName_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_declFromEqLikeName_spec__0___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Meta_declFromEqLikeName_spec__0___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_declFromEqLikeName_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_declFromEqLikeName_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_declFromEqLikeName(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_declFromEqLikeName_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_declFromEqLikeName_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkEqLikeNameFor(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__0;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__1;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__2;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__3;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__4;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "failed to declare `"};
static const lean_object* l_Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0___closed__0 = (const lean_object*)&l_Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0___closed__0_value;
static lean_once_cell_t l_Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0___closed__1;
static const lean_string_object l_Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "` because `"};
static const lean_object* l_Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0___closed__2 = (const lean_object*)&l_Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0___closed__2_value;
static lean_once_cell_t l_Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0___closed__3;
static const lean_string_object l_Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "` has already been declared"};
static const lean_object* l_Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0___closed__4 = (const lean_object*)&l_Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0___closed__4_value;
static lean_once_cell_t l_Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ensureEqnReservedNamesAvailable(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ensureEqnReservedNamesAvailable___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Eqns_293013915____hygCtx___hyg_2_(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Eqns_293013915____hygCtx___hyg_2____boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Eqns_293013915____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Eqns_293013915____hygCtx___hyg_2____boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Eqns_293013915____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Eqns_293013915____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Eqns_293013915____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_isEqnLikeSuffix___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Eqns_293013915____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Eqns_293013915____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_293013915____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_293013915____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3508565914____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3508565914____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFnsRef;
static const lean_string_object l_Lean_Meta_registerGetEqnsFn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 104, .m_capacity = 104, .m_length = 103, .m_data = "failed to register equation getter, this kind of extension can only be registered during initialization"};
static const lean_object* l_Lean_Meta_registerGetEqnsFn___closed__0 = (const lean_object*)&l_Lean_Meta_registerGetEqnsFn___closed__0_value;
static lean_once_cell_t l_Lean_Meta_registerGetEqnsFn___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_registerGetEqnsFn___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_registerGetEqnsFn(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_registerGetEqnsFn___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Eqns_0__Lean_Meta_shouldGenerateEqnThms(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_shouldGenerateEqnThms___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_instInhabitedEqnsExtState_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_instInhabitedEqnsExtState_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_Meta_instInhabitedEqnsExtState_default;
LEAN_EXPORT lean_object* l_Lean_Meta_instInhabitedEqnsExtState;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Eqns_222358314____hygCtx___hyg_2_(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Eqns_222358314____hygCtx___hyg_2____boxed(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Eqns_222358314____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Eqns_222358314____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Eqns_222358314____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "eqnsExt"};
static const lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Eqns_222358314____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Eqns_222358314____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Eqns_222358314____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Eqns_222358314____hygCtx___hyg_2__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Eqns_222358314____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Eqns_222358314____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Eqns_222358314____hygCtx___hyg_2__value_aux_1),((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Eqns_222358314____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(145, 82, 168, 170, 186, 217, 249, 198)}};
static const lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Eqns_222358314____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Eqns_222358314____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_222358314____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_222358314____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_eqnsExt;
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_withEqnOptions_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_withEqnOptions_spec__1___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_withEqnOptions_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_withEqnOptions_spec__2___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_withEqnOptions_spec__2___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_withEqnOptions_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_withEqnOptions_spec__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_withEqnOptions_spec__2___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_withEqnOptions_spec__2___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_withEqnOptions_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_withEqnOptions_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_withEqnOptions_spec__0_spec__0(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_withEqnOptions_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Meta_withEqnOptions_spec__0(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Meta_withEqnOptions_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_withEqnOptions_spec__3(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_withEqnOptions_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_withEqnOptions___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_withEqnOptions___redArg___closed__0;
static lean_once_cell_t l_Lean_Meta_withEqnOptions___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_withEqnOptions___redArg___closed__1;
static lean_once_cell_t l_Lean_Meta_withEqnOptions___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_withEqnOptions___redArg___closed__2;
static lean_once_cell_t l_Lean_Meta_withEqnOptions___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t l_Lean_Meta_withEqnOptions___redArg___closed__3;
static lean_once_cell_t l_Lean_Meta_withEqnOptions___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static size_t l_Lean_Meta_withEqnOptions___redArg___closed__4;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withEqnOptions___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withEqnOptions___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withEqnOptions(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withEqnOptions___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_mkSimpleEqThm_doRealize_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_mkSimpleEqThm_doRealize_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_mkSimpleEqThm_doRealize_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_mkSimpleEqThm_doRealize_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_mkSimpleEqThm_doRealize_spec__2___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_mkSimpleEqThm_doRealize_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_mkSimpleEqThm_doRealize_spec__2___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_mkSimpleEqThm_doRealize_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_mkSimpleEqThm_doRealize_spec__2(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_mkSimpleEqThm_doRealize_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_mkSimpleEqThm_doRealize_spec__0(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Eqns_0__Lean_Meta_mkSimpleEqThm_doRealize___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_mkSimpleEqThm_doRealize___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Eqns_0__Lean_Meta_mkSimpleEqThm_doRealize(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_mkSimpleEqThm_doRealize___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkSimpleEqThm(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkSimpleEqThm___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_isEqnThm_x3f_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_isEqnThm_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_isEqnThm_x3f_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_isEqnThm_x3f_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_isEqnThm_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_isEqnThm_x3f_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_isEqnThm_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isEqnThm_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_isEqnThm_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isEqnThm_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_isEqnThm_x3f_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_isEqnThm_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_isEqnThm_x3f_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_isEqnThm_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_isEqnThm_x3f_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_isEqnThm_x3f_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_isEqnThm_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_isEqnThm_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_isEqnThm_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_isEqnThm_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Meta_isEqnThm_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Meta_isEqnThm_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_isEqnThm___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isEqnThm___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_isEqnThm(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isEqnThm___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Meta_isEqnThm_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Meta_isEqnThm_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_isEqnThm_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_isEqnThm_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_isEqnThm_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_isEqnThm_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__0_spec__0_spec__2_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__0_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__0_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__0_spec__0___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__0_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__0_spec__0_spec__3___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__0_spec__0_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__0___redArg(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "Lean.Meta.Eqns"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__2___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__2___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 52, .m_capacity = 52, .m_length = 51, .m_data = "_private.Lean.Meta.Eqns.0.Lean.Meta.registerEqnThms"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__2___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__2___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "equation theorem `"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__2___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__2___closed__2_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__2___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "` is already registered for `"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__2___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__2___closed__3_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__2___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__2___closed__4_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__0_spec__0_spec__3(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__0_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__0_spec__0_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Eqns_0__Lean_Meta_alreadyGenerated_x3f_loop___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_alreadyGenerated_x3f_loop___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Eqns_0__Lean_Meta_alreadyGenerated_x3f_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_alreadyGenerated_x3f_loop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_alreadyGenerated_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_alreadyGenerated_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_alreadyGenerated_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_alreadyGenerated_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_List_forIn_x27_loop___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore_spec__0___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore_spec__0___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__1;
static const lean_array_object l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__2 = (const lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getEqnsFor_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getEqnsFor_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Meta_saveEqnAffectingOptions_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_saveEqnAffectingOptions_spec__0___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Meta_saveEqnAffectingOptions_spec__3___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_saveEqnAffectingOptions_spec__3___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_saveEqnAffectingOptions_spec__3___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_saveEqnAffectingOptions_spec__3___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Meta_saveEqnAffectingOptions_spec__3___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_saveEqnAffectingOptions_spec__3___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_saveEqnAffectingOptions_spec__3(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_saveEqnAffectingOptions_spec__1___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_saveEqnAffectingOptions_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_saveEqnAffectingOptions_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_saveEqnAffectingOptions_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00Lean_Meta_saveEqnAffectingOptions_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_saveEqnAffectingOptions_spec__4___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_saveEqnAffectingOptions_spec__4___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00Lean_Meta_saveEqnAffectingOptions_spec__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_saveEqnAffectingOptions_spec__4___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_saveEqnAffectingOptions_spec__4___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_saveEqnAffectingOptions_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_saveEqnAffectingOptions_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_saveEqnAffectingOptions_spec__2_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_saveEqnAffectingOptions_spec__2_spec__2___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_saveEqnAffectingOptions_spec__2_spec__2___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_saveEqnAffectingOptions_spec__2_spec__2___redArg___boxed(lean_object*);
static const lean_array_object l_Lean_Meta_saveEqnAffectingOptions___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_saveEqnAffectingOptions___closed__0 = (const lean_object*)&l_Lean_Meta_saveEqnAffectingOptions___closed__0_value;
static lean_once_cell_t l_Lean_Meta_saveEqnAffectingOptions___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static size_t l_Lean_Meta_saveEqnAffectingOptions___closed__1;
static lean_once_cell_t l_Lean_Meta_saveEqnAffectingOptions___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_saveEqnAffectingOptions___closed__2;
static lean_once_cell_t l_Lean_Meta_saveEqnAffectingOptions___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_saveEqnAffectingOptions___closed__3;
static lean_once_cell_t l_Lean_Meta_saveEqnAffectingOptions___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_saveEqnAffectingOptions___closed__4;
static lean_once_cell_t l_Lean_Meta_saveEqnAffectingOptions___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_saveEqnAffectingOptions___closed__5;
static lean_once_cell_t l_Lean_Meta_saveEqnAffectingOptions___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_saveEqnAffectingOptions___closed__6;
static const lean_string_object l_Lean_Meta_saveEqnAffectingOptions___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l_Lean_Meta_saveEqnAffectingOptions___closed__7 = (const lean_object*)&l_Lean_Meta_saveEqnAffectingOptions___closed__7_value;
static const lean_string_object l_Lean_Meta_saveEqnAffectingOptions___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "definition"};
static const lean_object* l_Lean_Meta_saveEqnAffectingOptions___closed__8 = (const lean_object*)&l_Lean_Meta_saveEqnAffectingOptions___closed__8_value;
static const lean_ctor_object l_Lean_Meta_saveEqnAffectingOptions___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_saveEqnAffectingOptions___closed__7_value),LEAN_SCALAR_PTR_LITERAL(13, 84, 199, 228, 250, 36, 60, 178)}};
static const lean_ctor_object l_Lean_Meta_saveEqnAffectingOptions___closed__9_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_saveEqnAffectingOptions___closed__9_value_aux_0),((lean_object*)&l_Lean_Meta_saveEqnAffectingOptions___closed__8_value),LEAN_SCALAR_PTR_LITERAL(127, 238, 145, 63, 173, 125, 183, 95)}};
static const lean_ctor_object l_Lean_Meta_saveEqnAffectingOptions___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_saveEqnAffectingOptions___closed__9_value_aux_1),((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(209, 70, 141, 178, 157, 107, 140, 91)}};
static const lean_object* l_Lean_Meta_saveEqnAffectingOptions___closed__9 = (const lean_object*)&l_Lean_Meta_saveEqnAffectingOptions___closed__9_value;
static lean_once_cell_t l_Lean_Meta_saveEqnAffectingOptions___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_saveEqnAffectingOptions___closed__10;
static const lean_string_object l_Lean_Meta_saveEqnAffectingOptions___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "saving equation-affecting options for "};
static const lean_object* l_Lean_Meta_saveEqnAffectingOptions___closed__11 = (const lean_object*)&l_Lean_Meta_saveEqnAffectingOptions___closed__11_value;
static lean_once_cell_t l_Lean_Meta_saveEqnAffectingOptions___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_saveEqnAffectingOptions___closed__12;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_saveEqnAffectingOptions(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_saveEqnAffectingOptions___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_saveEqnAffectingOptions_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_saveEqnAffectingOptions_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_saveEqnAffectingOptions_spec__2_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_saveEqnAffectingOptions_spec__2___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_saveEqnAffectingOptions_spec__2___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_saveEqnAffectingOptions_spec__2(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_408789758____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_408789758____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_getUnfoldEqnFnsRef;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_registerGetUnfoldEqnFn(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_registerGetUnfoldEqnFn___boxed(lean_object*, lean_object*);
static const lean_ctor_object l_List_forIn_x27_loop___at___00Lean_Meta_getUnfoldEqnFor_x3f_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_getUnfoldEqnFor_x3f_spec__0___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Meta_getUnfoldEqnFor_x3f_spec__0___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_getUnfoldEqnFor_x3f_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_getUnfoldEqnFor_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getUnfoldEqnFor_x3f___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getUnfoldEqnFor_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_getUnfoldEqnFor_x3f_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_getUnfoldEqnFor_x3f_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_getUnfoldEqnFor_x3f_spec__1_spec__1___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_getUnfoldEqnFor_x3f_spec__1_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_getUnfoldEqnFor_x3f_spec__1_spec__1___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_getUnfoldEqnFor_x3f_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00Lean_Meta_getUnfoldEqnFor_x3f_spec__1___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Meta_getUnfoldEqnFor_x3f_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_getUnfoldEqnFor_x3f___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "invalid unfold theorem name `"};
static const lean_object* l_Lean_Meta_getUnfoldEqnFor_x3f___lam__1___closed__0 = (const lean_object*)&l_Lean_Meta_getUnfoldEqnFor_x3f___lam__1___closed__0_value;
static lean_once_cell_t l_Lean_Meta_getUnfoldEqnFor_x3f___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_getUnfoldEqnFor_x3f___lam__1___closed__1;
static const lean_string_object l_Lean_Meta_getUnfoldEqnFor_x3f___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "` has been generated expected `"};
static const lean_object* l_Lean_Meta_getUnfoldEqnFor_x3f___lam__1___closed__2 = (const lean_object*)&l_Lean_Meta_getUnfoldEqnFor_x3f___lam__1___closed__2_value;
static lean_once_cell_t l_Lean_Meta_getUnfoldEqnFor_x3f___lam__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_getUnfoldEqnFor_x3f___lam__1___closed__3;
static lean_once_cell_t l_Lean_Meta_getUnfoldEqnFor_x3f___lam__1___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_getUnfoldEqnFor_x3f___lam__1___closed__4;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getUnfoldEqnFor_x3f___lam__1(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getUnfoldEqnFor_x3f___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getUnfoldEqnFor_x3f(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getUnfoldEqnFor_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_getUnfoldEqnFor_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_getUnfoldEqnFor_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00Lean_Meta_getUnfoldEqnFor_x3f_spec__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Meta_getUnfoldEqnFor_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_getUnfoldEqnFor_x3f_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_getUnfoldEqnFor_x3f_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_getUnfoldEqnFor_x3f_spec__1_spec__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_getUnfoldEqnFor_x3f_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__0___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__0___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__1___closed__0_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "Lean.Meta.Eqns reserved name action for "};
static const lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__1___closed__0_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__1___closed__0_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__1___closed__1_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__1___closed__1_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__1_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__1_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__1_spec__2___redArg(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__1_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__1_spec__3(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__1_spec__3___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__1_spec__1_spec__2(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "<exception thrown while producing trace node message>"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__1___closed__0 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__1___closed__0_value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__1___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__1(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__0_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__0_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__0_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__1_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__1_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__2_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__2_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__3_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__3_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__4_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__4_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__5_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__5_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__6_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "ReservedNameAction"};
static const lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__6_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__6_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__7_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__6_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(111, 245, 189, 90, 36, 141, 82, 229)}};
static const lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__7_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__7_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__8_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__8_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2____boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2____boxed, .m_arity = 6, .m_num_fixed = 2, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value)} };
static const lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(30, 196, 118, 96, 111, 225, 34, 188)}};
static const lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Eqns"};
static const lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(122, 217, 145, 26, 133, 108, 104, 10)}};
static const lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(27, 2, 5, 79, 97, 142, 74, 217)}};
static const lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(38, 112, 146, 108, 241, 250, 100, 162)}};
static const lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(98, 0, 196, 176, 89, 93, 16, 10)}};
static const lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(87, 31, 160, 103, 40, 58, 110, 116)}};
static const lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__14_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(18, 147, 153, 14, 107, 3, 39, 172)}};
static const lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__14_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__14_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__15_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__14_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(19, 114, 185, 94, 205, 199, 191, 156)}};
static const lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__15_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__15_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__15_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(155, 255, 177, 29, 188, 255, 188, 249)}};
static const lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__17_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(227, 48, 196, 25, 136, 122, 168, 47)}};
static const lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__17_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__17_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__22_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__22_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__23_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__23_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__spec__0(lean_object* v_name_1_, lean_object* v_decl_2_, lean_object* v_ref_3_){
_start:
{
lean_object* v_defValue_5_; lean_object* v_descr_6_; lean_object* v_deprecation_x3f_7_; lean_object* v___x_8_; uint8_t v___x_9_; lean_object* v___x_10_; lean_object* v___x_11_; 
v_defValue_5_ = lean_ctor_get(v_decl_2_, 0);
v_descr_6_ = lean_ctor_get(v_decl_2_, 1);
v_deprecation_x3f_7_ = lean_ctor_get(v_decl_2_, 2);
v___x_8_ = lean_alloc_ctor(1, 0, 1);
v___x_9_ = lean_unbox(v_defValue_5_);
lean_ctor_set_uint8(v___x_8_, 0, v___x_9_);
lean_inc(v_deprecation_x3f_7_);
lean_inc_ref(v_descr_6_);
lean_inc_n(v_name_1_, 2);
v___x_10_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_10_, 0, v_name_1_);
lean_ctor_set(v___x_10_, 1, v_ref_3_);
lean_ctor_set(v___x_10_, 2, v___x_8_);
lean_ctor_set(v___x_10_, 3, v_descr_6_);
lean_ctor_set(v___x_10_, 4, v_deprecation_x3f_7_);
v___x_11_ = lean_register_option(v_name_1_, v___x_10_);
if (lean_ptr_tag(v___x_11_) == 0)
{
lean_object* v___x_12_; uint8_t v_tag_13_; 
lean_dec_ref_known(v___x_11_, 1);
lean_inc(v_defValue_5_);
v___x_12_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_12_, 0, v_name_1_);
lean_ctor_set(v___x_12_, 1, v_defValue_5_);
v_tag_13_ = 0;
struct lean_results_1 _res = {v___x_12_, v_tag_13_};
return _res;
}
else
{
lean_object* v_a_14_; uint8_t v_tag_15_; 
lean_dec(v_name_1_);
v_a_14_ = lean_ctor_get(v___x_11_, 0);
lean_inc(v_a_14_);
lean_dec_ref_known(v___x_11_, 1);
v_tag_15_ = 1;
struct lean_results_1 _res = {v_a_14_, v_tag_15_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_16_, lean_object* v_decl_17_, lean_object* v_ref_18_, lean_object* v_a_19_){
_start:
{
lean_object* v_res_20_; 
{
struct lean_results_1 _res = l_Lean_Option_register___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__spec__0(v_name_16_, v_decl_17_, v_ref_18_);
v_res_20_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_20_, 0, _res.v0);
}
lean_dec_ref(v_decl_17_);
return v_res_20_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_49_; lean_object* v___x_50_; lean_object* v___x_51_; 
v___x_49_ = ((lean_object*)(l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4_));
v___x_50_ = ((lean_object*)(l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4_));
v___x_51_ = ((lean_object*)(l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__spec__0(v___x_49_, v___x_50_, v___x_51_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4____boxed(lean_object* v_a_54_){
_start:
{
lean_object* v_res_55_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4_();
v_res_55_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_55_, 0, _res.v0);
}
return v_res_55_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_1234379183____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v___x_76_; 
v___x_74_ = ((lean_object*)(l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Eqns_1234379183____hygCtx___hyg_4_));
v___x_75_ = ((lean_object*)(l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Eqns_1234379183____hygCtx___hyg_4_));
v___x_76_ = ((lean_object*)(l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Eqns_1234379183____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4__spec__0(v___x_74_, v___x_75_, v___x_76_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_1234379183____hygCtx___hyg_4____boxed(lean_object* v_a_79_){
_start:
{
lean_object* v_res_80_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_1234379183____hygCtx___hyg_4_();
v_res_80_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_80_, 0, _res.v0);
}
return v_res_80_;
}
}
static lean_object* _init_l_Lean_Meta_eqnAffectingOptions___closed__0(void){
_start:
{
lean_object* v___x_81_; lean_object* v___x_82_; lean_object* v___x_83_; lean_object* v___x_84_; lean_object* v___x_85_; lean_object* v___x_86_; lean_object* v___x_87_; lean_object* v___x_88_; lean_object* v___x_89_; lean_object* v___x_90_; lean_object* v___x_91_; lean_object* v___x_92_; lean_object* v___x_93_; lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; 
v___x_81_ = l_Lean_Meta_smartUnfolding;
v___x_82_ = l_Lean_Meta_backward_whnf_reducibleClassField;
v___x_83_ = l_Lean_Meta_backward_isDefEq_respectTransparency_types;
v___x_84_ = l_Lean_Meta_backward_isDefEq_respectTransparency;
v___x_85_ = l_Lean_backward_defeqAttrib_useBackward;
v___x_86_ = l_Lean_Meta_backward_eqns_deepRecursiveSplit;
v___x_87_ = l_Lean_Meta_backward_eqns_nonrecursive;
v___x_88_ = lean_unsigned_to_nat(7u);
v___x_89_ = lean_mk_empty_array_with_capacity(v___x_88_);
v___x_90_ = lean_array_push(v___x_89_, v___x_87_);
v___x_91_ = lean_array_push(v___x_90_, v___x_86_);
v___x_92_ = lean_array_push(v___x_91_, v___x_85_);
v___x_93_ = lean_array_push(v___x_92_, v___x_84_);
v___x_94_ = lean_array_push(v___x_93_, v___x_83_);
v___x_95_ = lean_array_push(v___x_94_, v___x_82_);
v___x_96_ = lean_array_push(v___x_95_, v___x_81_);
return v___x_96_;
}
}
static lean_object* _init_l_Lean_Meta_eqnAffectingOptions(void){
_start:
{
lean_object* v___x_97_; 
v___x_97_ = lean_obj_once(&l_Lean_Meta_eqnAffectingOptions___closed__0, &l_Lean_Meta_eqnAffectingOptions___closed__0_once, _init_l_Lean_Meta_eqnAffectingOptions___closed__0);
return v___x_97_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2__spec__1(lean_object* v_env_98_, lean_object* v_as_99_, size_t v_i_100_, size_t v_stop_101_, lean_object* v_b_102_){
_start:
{
lean_object* v___y_104_; uint8_t v___x_108_; 
v___x_108_ = lean_usize_dec_eq(v_i_100_, v_stop_101_);
if (v___x_108_ == 0)
{
lean_object* v___x_109_; lean_object* v_fst_110_; uint8_t v___x_111_; lean_object* v___x_112_; uint8_t v___x_113_; 
v___x_109_ = lean_array_uget_borrowed(v_as_99_, v_i_100_);
v_fst_110_ = lean_ctor_get(v___x_109_, 0);
v___x_111_ = 1;
lean_inc_ref(v_env_98_);
v___x_112_ = l_Lean_Environment_setExporting(v_env_98_, v___x_111_);
v___x_113_ = l_Lean_Environment_contains(v___x_112_, v_fst_110_, v___x_111_);
lean_dec_ref(v___x_112_);
if (v___x_113_ == 0)
{
v___y_104_ = v_b_102_;
goto v___jp_103_;
}
else
{
lean_object* v___x_114_; 
lean_inc(v___x_109_);
v___x_114_ = lean_array_push(v_b_102_, v___x_109_);
v___y_104_ = v___x_114_;
goto v___jp_103_;
}
}
else
{
lean_dec_ref(v_env_98_);
return v_b_102_;
}
v___jp_103_:
{
size_t v___x_105_; size_t v___x_106_; 
v___x_105_ = ((size_t)1ULL);
v___x_106_ = lean_usize_add(v_i_100_, v___x_105_);
v_i_100_ = v___x_106_;
v_b_102_ = v___y_104_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2__spec__1___boxed(lean_object* v_env_115_, lean_object* v_as_116_, lean_object* v_i_117_, lean_object* v_stop_118_, lean_object* v_b_119_){
_start:
{
size_t v_i_boxed_120_; size_t v_stop_boxed_121_; lean_object* v_res_122_; 
v_i_boxed_120_ = lean_unbox_usize(v_i_117_);
lean_dec(v_i_117_);
v_stop_boxed_121_ = lean_unbox_usize(v_stop_118_);
lean_dec(v_stop_118_);
v_res_122_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2__spec__1(v_env_115_, v_as_116_, v_i_boxed_120_, v_stop_boxed_121_, v_b_119_);
lean_dec_ref(v_as_116_);
return v_res_122_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2__spec__0_spec__0(lean_object* v_init_123_, lean_object* v_x_124_){
_start:
{
if (!lean_is_scalar(v_x_124_))
{
lean_object* v_k_125_; lean_object* v_v_126_; lean_object* v_l_127_; lean_object* v_r_128_; lean_object* v___x_129_; lean_object* v___x_130_; lean_object* v___x_131_; 
v_k_125_ = lean_ctor_get(v_x_124_, 1);
v_v_126_ = lean_ctor_get(v_x_124_, 2);
v_l_127_ = lean_ctor_get(v_x_124_, 3);
v_r_128_ = lean_ctor_get(v_x_124_, 4);
v___x_129_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2__spec__0_spec__0(v_init_123_, v_l_127_);
lean_inc(v_v_126_);
lean_inc(v_k_125_);
v___x_130_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_130_, 0, v_k_125_);
lean_ctor_set(v___x_130_, 1, v_v_126_);
v___x_131_ = lean_array_push(v___x_129_, v___x_130_);
v_init_123_ = v___x_131_;
v_x_124_ = v_r_128_;
goto _start;
}
else
{
return v_init_123_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object* v_init_133_, lean_object* v_x_134_){
_start:
{
lean_object* v_res_135_; 
v_res_135_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2__spec__0_spec__0(v_init_133_, v_x_134_);
lean_dec(v_x_134_);
return v_res_135_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2__spec__2(lean_object* v_env_136_, lean_object* v_as_137_, size_t v_i_138_, size_t v_stop_139_, lean_object* v_b_140_){
_start:
{
lean_object* v___y_142_; uint8_t v___x_146_; 
v___x_146_ = lean_usize_dec_eq(v_i_138_, v_stop_139_);
if (v___x_146_ == 0)
{
lean_object* v___x_147_; lean_object* v_fst_148_; uint8_t v___x_149_; 
v___x_147_ = lean_array_uget_borrowed(v_as_137_, v_i_138_);
v_fst_148_ = lean_ctor_get(v___x_147_, 0);
v___x_149_ = l_Lean_Environment_contains(v_env_136_, v_fst_148_, v___x_146_);
if (v___x_149_ == 0)
{
v___y_142_ = v_b_140_;
goto v___jp_141_;
}
else
{
lean_object* v___x_150_; 
lean_inc(v___x_147_);
v___x_150_ = lean_array_push(v_b_140_, v___x_147_);
v___y_142_ = v___x_150_;
goto v___jp_141_;
}
}
else
{
return v_b_140_;
}
v___jp_141_:
{
size_t v___x_143_; size_t v___x_144_; 
v___x_143_ = ((size_t)1ULL);
v___x_144_ = lean_usize_add(v_i_138_, v___x_143_);
v_i_138_ = v___x_144_;
v_b_140_ = v___y_142_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2__spec__2___boxed(lean_object* v_env_151_, lean_object* v_as_152_, lean_object* v_i_153_, lean_object* v_stop_154_, lean_object* v_b_155_){
_start:
{
size_t v_i_boxed_156_; size_t v_stop_boxed_157_; lean_object* v_res_158_; 
v_i_boxed_156_ = lean_unbox_usize(v_i_153_);
lean_dec(v_i_153_);
v_stop_boxed_157_ = lean_unbox_usize(v_stop_154_);
lean_dec(v_stop_154_);
v_res_158_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2__spec__2(v_env_151_, v_as_152_, v_i_boxed_156_, v_stop_boxed_157_, v_b_155_);
lean_dec_ref(v_as_152_);
lean_dec_ref(v_env_151_);
return v_res_158_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2_(lean_object* v_env_163_, lean_object* v_s_164_){
_start:
{
lean_object* v___x_165_; lean_object* v___y_167_; lean_object* v___x_176_; lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v___x_179_; uint8_t v___x_180_; 
v___x_165_ = lean_unsigned_to_nat(0u);
v___x_176_ = ((lean_object*)(l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__0___closed__1_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2_));
v___x_177_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2__spec__0_spec__0(v___x_176_, v_s_164_);
v___x_178_ = lean_array_get_size(v___x_177_);
v___x_179_ = ((lean_object*)(l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__0___closed__0_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2_));
v___x_180_ = lean_nat_dec_lt(v___x_165_, v___x_178_);
if (v___x_180_ == 0)
{
lean_dec_ref(v___x_177_);
v___y_167_ = v___x_179_;
goto v___jp_166_;
}
else
{
size_t v___x_181_; size_t v___x_182_; lean_object* v___x_183_; 
v___x_181_ = ((size_t)0ULL);
v___x_182_ = lean_usize_of_nat(v___x_178_);
v___x_183_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2__spec__2(v_env_163_, v___x_177_, v___x_181_, v___x_182_, v___x_179_);
lean_dec_ref(v___x_177_);
v___y_167_ = v___x_183_;
goto v___jp_166_;
}
v___jp_166_:
{
lean_object* v___x_168_; lean_object* v___x_169_; uint8_t v___x_170_; 
v___x_168_ = lean_array_get_size(v___y_167_);
v___x_169_ = ((lean_object*)(l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__0___closed__0_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2_));
v___x_170_ = lean_nat_dec_lt(v___x_165_, v___x_168_);
if (v___x_170_ == 0)
{
lean_object* v___x_171_; 
lean_dec_ref(v_env_163_);
v___x_171_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_171_, 0, v___x_169_);
lean_ctor_set(v___x_171_, 1, v___x_169_);
lean_ctor_set(v___x_171_, 2, v___y_167_);
return v___x_171_;
}
else
{
size_t v___x_172_; size_t v___x_173_; lean_object* v___x_174_; lean_object* v___x_175_; 
v___x_172_ = ((size_t)0ULL);
v___x_173_ = lean_usize_of_nat(v___x_168_);
v___x_174_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2__spec__1(v_env_163_, v___y_167_, v___x_172_, v___x_173_, v___x_169_);
lean_inc_ref(v___x_174_);
v___x_175_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_175_, 0, v___x_174_);
lean_ctor_set(v___x_175_, 1, v___x_174_);
lean_ctor_set(v___x_175_, 2, v___y_167_);
return v___x_175_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2____boxed(lean_object* v_env_184_, lean_object* v_s_185_){
_start:
{
lean_object* v_res_186_; 
v_res_186_ = l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2_(v_env_184_, v_s_185_);
lean_dec(v_s_185_);
return v_res_186_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_194_; lean_object* v___x_195_; lean_object* v___x_196_; uint8_t v___x_197_; 
v___f_194_ = ((lean_object*)(l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2_));
v___x_195_ = ((lean_object*)(l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2_));
v___x_196_ = lean_box(1);
v___x_197_ = 0;
return l_Lean_mkMapDeclarationExtension___redArg(v___x_195_, v___x_196_, v___x_197_, v___f_194_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2____boxed(lean_object* v_a_200_){
_start:
{
lean_object* v_res_201_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2_();
v_res_201_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_201_, 0, _res.v0);
}
return v_res_201_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2__spec__0(lean_object* v_init_202_, lean_object* v_t_203_){
_start:
{
lean_object* v___x_204_; 
v___x_204_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2__spec__0_spec__0(v_init_202_, v_t_203_);
return v___x_204_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2__spec__0___boxed(lean_object* v_init_205_, lean_object* v_t_206_){
_start:
{
lean_object* v_res_207_; 
v_res_207_ = l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2__spec__0(v_init_205_, v_t_206_);
lean_dec(v_t_206_);
return v_res_207_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_isEqnReservedNameSuffix(lean_object* v_s_214_){
_start:
{
lean_object* v___x_215_; lean_object* v___x_216_; uint8_t v___x_217_; 
v___x_215_ = lean_string_utf8_byte_size(v_s_214_);
v___x_216_ = lean_unsigned_to_nat(3u);
v___x_217_ = lean_nat_dec_le(v___x_216_, v___x_215_);
if (v___x_217_ == 0)
{
lean_dec_ref(v_s_214_);
return v___x_217_;
}
else
{
lean_object* v___x_218_; lean_object* v___x_219_; uint8_t v___x_220_; 
v___x_218_ = ((lean_object*)(l_Lean_Meta_eqnThmSuffixBasePrefix___closed__0));
v___x_219_ = lean_unsigned_to_nat(0u);
v___x_220_ = lean_string_memcmp(v_s_214_, v___x_218_, v___x_219_, v___x_219_, v___x_216_);
if (v___x_220_ == 0)
{
lean_dec_ref(v_s_214_);
return v___x_220_;
}
else
{
lean_object* v___x_221_; lean_object* v___x_222_; lean_object* v___x_223_; uint8_t v___x_224_; 
lean_inc_ref(v_s_214_);
v___x_221_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_221_, 0, v_s_214_);
lean_ctor_set(v___x_221_, 1, v___x_219_);
lean_ctor_set(v___x_221_, 2, v___x_215_);
v___x_222_ = l_String_Slice_Pos_nextn(v___x_221_, v___x_219_, v___x_216_);
lean_dec_ref_known(v___x_221_, 3);
v___x_223_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_223_, 0, v_s_214_);
lean_ctor_set(v___x_223_, 1, v___x_222_);
lean_ctor_set(v___x_223_, 2, v___x_215_);
v___x_224_ = l_String_Slice_isNat(v___x_223_);
lean_dec_ref_known(v___x_223_, 3);
return v___x_224_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isEqnReservedNameSuffix___boxed(lean_object* v_s_225_){
_start:
{
uint8_t v_res_226_; lean_object* v_r_227_; 
v_res_226_ = l_Lean_Meta_isEqnReservedNameSuffix(v_s_225_);
v_r_227_ = lean_box(v_res_226_);
return v_r_227_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_isEqnLikeSuffix(lean_object* v_s_232_){
_start:
{
lean_object* v___x_233_; uint8_t v___x_234_; 
v___x_233_ = ((lean_object*)(l_Lean_Meta_unfoldThmSuffix___closed__0));
v___x_234_ = lean_string_dec_eq(v_s_232_, v___x_233_);
if (v___x_234_ == 0)
{
lean_object* v___x_235_; uint8_t v___x_236_; 
v___x_235_ = ((lean_object*)(l_Lean_Meta_eqUnfoldThmSuffix___closed__0));
v___x_236_ = lean_string_dec_eq(v_s_232_, v___x_235_);
if (v___x_236_ == 0)
{
uint8_t v___x_237_; 
v___x_237_ = l_Lean_Meta_isEqnReservedNameSuffix(v_s_232_);
return v___x_237_;
}
else
{
lean_dec_ref(v_s_232_);
return v___x_236_;
}
}
else
{
lean_dec_ref(v_s_232_);
return v___x_234_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isEqnLikeSuffix___boxed(lean_object* v_s_238_){
_start:
{
uint8_t v_res_239_; lean_object* v_r_240_; 
v_res_239_ = l_Lean_Meta_isEqnLikeSuffix(v_s_238_);
v_r_240_ = lean_box(v_res_239_);
return v_r_240_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_declFromEqLikeName_spec__0___redArg(lean_object* v_env_244_, lean_object* v_str_245_, lean_object* v_as_x27_246_, lean_object* v_b_247_){
_start:
{
if (!lean_is_scalar(v_as_x27_246_))
{
lean_object* v_head_248_; lean_object* v_tail_249_; lean_object* v___x_250_; lean_object* v___x_251_; uint8_t v___x_252_; lean_object* v___x_253_; uint8_t v___x_254_; 
v_head_248_ = lean_ctor_get(v_as_x27_246_, 0);
v_tail_249_ = lean_ctor_get(v_as_x27_246_, 1);
v___x_250_ = lean_box(0);
v___x_251_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Meta_declFromEqLikeName_spec__0___redArg___closed__0));
v___x_252_ = 0;
lean_inc_ref(v_env_244_);
v___x_253_ = l_Lean_Environment_setExporting(v_env_244_, v___x_252_);
v___x_254_ = l_Lean_Environment_isSafeDefinition(v___x_253_, v_head_248_);
lean_dec_ref(v___x_253_);
if (v___x_254_ == 0)
{
v_as_x27_246_ = v_tail_249_;
v_b_247_ = v___x_251_;
goto _start;
}
else
{
uint8_t v___x_256_; 
lean_inc(v_head_248_);
v___x_256_ = l_Lean_Meta_isMatcherCore(v_env_244_, v_head_248_);
if (v___x_256_ == 0)
{
lean_object* v___x_257_; lean_object* v___x_258_; lean_object* v___x_259_; lean_object* v___x_260_; 
lean_dec_ref(v_env_244_);
lean_inc(v_head_248_);
v___x_257_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_257_, 0, v_head_248_);
lean_ctor_set(v___x_257_, 1, v_str_245_);
v___x_258_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_258_, 0, v___x_257_);
v___x_259_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_259_, 0, v___x_258_);
v___x_260_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_260_, 0, v___x_259_);
lean_ctor_set(v___x_260_, 1, v___x_250_);
return v___x_260_;
}
else
{
v_as_x27_246_ = v_tail_249_;
v_b_247_ = v___x_251_;
goto _start;
}
}
}
else
{
lean_dec_ref(v_str_245_);
lean_dec_ref(v_env_244_);
lean_inc_ref(v_b_247_);
return v_b_247_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_declFromEqLikeName_spec__0___redArg___boxed(lean_object* v_env_262_, lean_object* v_str_263_, lean_object* v_as_x27_264_, lean_object* v_b_265_){
_start:
{
lean_object* v_res_266_; 
v_res_266_ = l_List_forIn_x27_loop___at___00Lean_Meta_declFromEqLikeName_spec__0___redArg(v_env_262_, v_str_263_, v_as_x27_264_, v_b_265_);
lean_dec_ref(v_b_265_);
lean_dec(v_as_x27_264_);
return v_res_266_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_declFromEqLikeName(lean_object* v_env_267_, lean_object* v_name_268_){
_start:
{
if (lean_obj_tag(v_name_268_) == 1)
{
lean_object* v_pre_269_; lean_object* v_str_270_; uint8_t v___x_271_; 
v_pre_269_ = lean_ctor_get(v_name_268_, 0);
lean_inc(v_pre_269_);
v_str_270_ = lean_ctor_get(v_name_268_, 1);
lean_inc_ref_n(v_str_270_, 2);
lean_dec_ref_known(v_name_268_, 2);
v___x_271_ = l_Lean_Meta_isEqnLikeSuffix(v_str_270_);
if (v___x_271_ == 0)
{
lean_object* v___x_272_; 
lean_dec_ref(v_str_270_);
lean_dec(v_pre_269_);
lean_dec_ref(v_env_267_);
v___x_272_ = lean_box(0);
return v___x_272_;
}
else
{
lean_object* v___x_273_; lean_object* v___x_274_; lean_object* v___x_275_; lean_object* v___x_276_; lean_object* v___x_277_; lean_object* v___x_278_; lean_object* v___x_279_; lean_object* v_fst_280_; 
lean_inc(v_pre_269_);
v___x_273_ = l_Lean_privateToUserName(v_pre_269_);
v___x_274_ = lean_box(0);
v___x_275_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_275_, 0, v___x_273_);
lean_ctor_set(v___x_275_, 1, v___x_274_);
v___x_276_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_276_, 0, v_pre_269_);
lean_ctor_set(v___x_276_, 1, v___x_275_);
v___x_277_ = lean_box(0);
v___x_278_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Meta_declFromEqLikeName_spec__0___redArg___closed__0));
v___x_279_ = l_List_forIn_x27_loop___at___00Lean_Meta_declFromEqLikeName_spec__0___redArg(v_env_267_, v_str_270_, v___x_276_, v___x_278_);
lean_dec_ref_known(v___x_276_, 2);
v_fst_280_ = lean_ctor_get(v___x_279_, 0);
lean_inc(v_fst_280_);
lean_dec_ref(v___x_279_);
if (!lean_is_scalar(v_fst_280_))
{
lean_object* v_val_281_; 
v_val_281_ = lean_ctor_get(v_fst_280_, 0);
lean_inc(v_val_281_);
lean_dec_ref_known(v_fst_280_, 1);
return v_val_281_;
}
else
{
return v___x_277_;
}
}
}
else
{
lean_object* v___x_282_; 
lean_dec(v_name_268_);
lean_dec_ref(v_env_267_);
v___x_282_ = lean_box(0);
return v___x_282_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_declFromEqLikeName_spec__0(lean_object* v_env_283_, lean_object* v_str_284_, lean_object* v_as_285_, lean_object* v_as_x27_286_, lean_object* v_b_287_, lean_object* v_a_288_){
_start:
{
lean_object* v___x_289_; 
v___x_289_ = l_List_forIn_x27_loop___at___00Lean_Meta_declFromEqLikeName_spec__0___redArg(v_env_283_, v_str_284_, v_as_x27_286_, v_b_287_);
return v___x_289_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_declFromEqLikeName_spec__0___boxed(lean_object* v_env_290_, lean_object* v_str_291_, lean_object* v_as_292_, lean_object* v_as_x27_293_, lean_object* v_b_294_, lean_object* v_a_295_){
_start:
{
lean_object* v_res_296_; 
v_res_296_ = l_List_forIn_x27_loop___at___00Lean_Meta_declFromEqLikeName_spec__0(v_env_290_, v_str_291_, v_as_292_, v_as_x27_293_, v_b_294_, v_a_295_);
lean_dec_ref(v_b_294_);
lean_dec(v_as_x27_293_);
lean_dec(v_as_292_);
return v_res_296_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkEqLikeNameFor(lean_object* v_env_297_, lean_object* v_declName_298_, lean_object* v_suffix_299_){
_start:
{
uint8_t v_isExposed_300_; lean_object* v_name_301_; 
lean_inc_ref(v_env_297_);
v_isExposed_300_ = l_Lean_Environment_hasExposedBody(v_env_297_, v_declName_298_);
v_name_301_ = l_Lean_Name_str___override(v_declName_298_, v_suffix_299_);
if (v_isExposed_300_ == 0)
{
lean_object* v___x_302_; 
v___x_302_ = l_Lean_mkPrivateName(v_env_297_, v_name_301_);
lean_dec_ref(v_env_297_);
return v___x_302_;
}
else
{
lean_dec_ref(v_env_297_);
return v_name_301_;
}
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__0(void){
_start:
{
lean_object* v___x_303_; 
v___x_303_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_303_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__1(void){
_start:
{
lean_object* v___x_304_; lean_object* v___x_305_; 
v___x_304_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__0);
v___x_305_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_305_, 0, v___x_304_);
return v___x_305_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__2(void){
_start:
{
lean_object* v___x_306_; lean_object* v___x_307_; lean_object* v___x_308_; 
v___x_306_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__1);
v___x_307_ = lean_unsigned_to_nat(0u);
v___x_308_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_308_, 0, v___x_307_);
lean_ctor_set(v___x_308_, 1, v___x_307_);
lean_ctor_set(v___x_308_, 2, v___x_307_);
lean_ctor_set(v___x_308_, 3, v___x_307_);
lean_ctor_set(v___x_308_, 4, v___x_306_);
lean_ctor_set(v___x_308_, 5, v___x_306_);
lean_ctor_set(v___x_308_, 6, v___x_306_);
lean_ctor_set(v___x_308_, 7, v___x_306_);
lean_ctor_set(v___x_308_, 8, v___x_306_);
lean_ctor_set(v___x_308_, 9, v___x_306_);
lean_ctor_set(v___x_308_, 10, v___x_306_);
return v___x_308_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__3(void){
_start:
{
lean_object* v___x_309_; lean_object* v___x_310_; lean_object* v___x_311_; 
v___x_309_ = lean_unsigned_to_nat(32u);
v___x_310_ = lean_mk_empty_array_with_capacity(v___x_309_);
v___x_311_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_311_, 0, v___x_310_);
return v___x_311_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__4(void){
_start:
{
size_t v___x_312_; lean_object* v___x_313_; lean_object* v___x_314_; lean_object* v___x_315_; lean_object* v___x_316_; lean_object* v___x_317_; 
v___x_312_ = ((size_t)5ULL);
v___x_313_ = lean_unsigned_to_nat(0u);
v___x_314_ = lean_unsigned_to_nat(32u);
v___x_315_ = lean_mk_empty_array_with_capacity(v___x_314_);
v___x_316_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__3);
v___x_317_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_317_, 0, v___x_316_);
lean_ctor_set(v___x_317_, 1, v___x_315_);
lean_ctor_set(v___x_317_, 2, v___x_313_);
lean_ctor_set(v___x_317_, 3, v___x_313_);
lean_ctor_set_usize(v___x_317_, 4, v___x_312_);
return v___x_317_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__5(void){
_start:
{
lean_object* v___x_318_; lean_object* v___x_319_; lean_object* v___x_320_; lean_object* v___x_321_; 
v___x_318_ = lean_box(1);
v___x_319_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__4);
v___x_320_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__1);
v___x_321_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_321_, 0, v___x_320_);
lean_ctor_set(v___x_321_, 1, v___x_319_);
lean_ctor_set(v___x_321_, 2, v___x_318_);
return v___x_321_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2(lean_object* v_msgData_322_, lean_object* v___y_323_, lean_object* v___y_324_){
_start:
{
lean_object* v___x_326_; lean_object* v_toCold_327_; lean_object* v_env_328_; lean_object* v_options_329_; uint8_t v___x_330_; lean_object* v_env_331_; lean_object* v___x_332_; lean_object* v___x_333_; lean_object* v___x_334_; lean_object* v___x_335_; uint8_t v_tag_336_; 
v___x_326_ = lean_st_ref_get(v___y_324_);
v_toCold_327_ = lean_ctor_get(v___y_323_, 0);
v_env_328_ = lean_ctor_get(v___x_326_, 0);
lean_inc_ref(v_env_328_);
lean_dec(v___x_326_);
v_options_329_ = lean_ctor_get(v_toCold_327_, 2);
v___x_330_ = 0;
v_env_331_ = l_Lean_Environment_setRecordingDeps(v_env_328_, v___x_330_);
v___x_332_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__2);
v___x_333_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__5, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__5_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__5);
lean_inc_ref(v_options_329_);
v___x_334_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_334_, 0, v_env_331_);
lean_ctor_set(v___x_334_, 1, v___x_332_);
lean_ctor_set(v___x_334_, 2, v___x_333_);
lean_ctor_set(v___x_334_, 3, v_options_329_);
v___x_335_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_335_, 0, v___x_334_);
lean_ctor_set(v___x_335_, 1, v_msgData_322_);
v_tag_336_ = 0;
struct lean_results_1 _res = {v___x_335_, v_tag_336_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_msgData_337_, lean_object* v___y_338_, lean_object* v___y_339_, lean_object* v___y_340_){
_start:
{
lean_object* v_res_341_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2(v_msgData_337_, v___y_338_, v___y_339_);
v_res_341_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_341_, 0, _res.v0);
}
lean_dec(v___y_339_);
lean_dec_ref(v___y_338_);
return v_res_341_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1___redArg(lean_object* v_msg_342_, lean_object* v___y_343_, lean_object* v___y_344_){
_start:
{
lean_object* v_ref_346_; lean_object* v___y_347_; uint8_t v___y_348_; lean_object* v___x_349_; uint8_t v_tag_350_; 
v_ref_346_ = lean_ctor_get(v___y_343_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2(v_msg_342_, v___y_343_, v___y_344_);
v___y_347_ = _res.v0;
v___y_348_ = _res.v1;
}
lean_inc(v_ref_346_);
v___x_349_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_349_, 0, v_ref_346_);
lean_ctor_set(v___x_349_, 1, v___y_347_);
v_tag_350_ = 1;
struct lean_results_1 _res = {v___x_349_, v_tag_350_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_msg_351_, lean_object* v___y_352_, lean_object* v___y_353_, lean_object* v___y_354_){
_start:
{
lean_object* v_res_355_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1___redArg(v_msg_351_, v___y_352_, v___y_353_);
v_res_355_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_355_, 0, _res.v0);
}
lean_dec(v___y_353_);
lean_dec_ref(v___y_352_);
return v_res_355_;
}
}
static lean_object* _init_l_Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0___closed__1(void){
_start:
{
lean_object* v___x_357_; lean_object* v___x_358_; 
v___x_357_ = ((lean_object*)(l_Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0___closed__0));
v___x_358_ = l_Lean_stringToMessageData(v___x_357_);
return v___x_358_;
}
}
static lean_object* _init_l_Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0___closed__3(void){
_start:
{
lean_object* v___x_360_; lean_object* v___x_361_; 
v___x_360_ = ((lean_object*)(l_Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0___closed__2));
v___x_361_ = l_Lean_stringToMessageData(v___x_360_);
return v___x_361_;
}
}
static lean_object* _init_l_Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0___closed__5(void){
_start:
{
lean_object* v___x_363_; lean_object* v___x_364_; 
v___x_363_ = ((lean_object*)(l_Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0___closed__4));
v___x_364_ = l_Lean_stringToMessageData(v___x_363_);
return v___x_364_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0(lean_object* v_declName_365_, lean_object* v_reservedName_366_, lean_object* v___y_367_, lean_object* v___y_368_){
_start:
{
lean_object* v___x_370_; uint8_t v___x_371_; lean_object* v___x_372_; lean_object* v___x_373_; lean_object* v___x_374_; lean_object* v___x_375_; uint8_t v___x_376_; lean_object* v___x_377_; lean_object* v___x_378_; lean_object* v___x_379_; lean_object* v___x_380_; 
v___x_370_ = lean_obj_once(&l_Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0___closed__1, &l_Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0___closed__1_once, _init_l_Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0___closed__1);
v___x_371_ = 0;
v___x_372_ = l_Lean_MessageData_ofConstName(v_declName_365_, v___x_371_);
v___x_373_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_373_, 0, v___x_370_);
lean_ctor_set(v___x_373_, 1, v___x_372_);
v___x_374_ = lean_obj_once(&l_Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0___closed__3, &l_Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0___closed__3_once, _init_l_Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0___closed__3);
v___x_375_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_375_, 0, v___x_373_);
lean_ctor_set(v___x_375_, 1, v___x_374_);
v___x_376_ = 1;
v___x_377_ = l_Lean_MessageData_ofConstName(v_reservedName_366_, v___x_376_);
v___x_378_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_378_, 0, v___x_375_);
lean_ctor_set(v___x_378_, 1, v___x_377_);
v___x_379_ = lean_obj_once(&l_Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0___closed__5, &l_Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0___closed__5_once, _init_l_Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0___closed__5);
v___x_380_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_380_, 0, v___x_378_);
lean_ctor_set(v___x_380_, 1, v___x_379_);
return l_Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1___redArg(v___x_380_, v___y_367_, v___y_368_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0___boxed(lean_object* v_declName_383_, lean_object* v_reservedName_384_, lean_object* v___y_385_, lean_object* v___y_386_, lean_object* v___y_387_){
_start:
{
lean_object* v_res_388_; 
{
struct lean_results_1 _res = l_Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0(v_declName_383_, v_reservedName_384_, v___y_385_, v___y_386_);
v_res_388_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_388_, 0, _res.v0);
}
lean_dec(v___y_386_);
lean_dec_ref(v___y_385_);
return v_res_388_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0(lean_object* v_declName_389_, lean_object* v_suffix_390_, lean_object* v___y_391_, lean_object* v___y_392_){
_start:
{
lean_object* v_reservedName_394_; lean_object* v___x_395_; lean_object* v_env_396_; uint8_t v___x_397_; uint8_t v___x_398_; 
lean_inc(v_declName_389_);
v_reservedName_394_ = l_Lean_Name_str___override(v_declName_389_, v_suffix_390_);
v___x_395_ = lean_st_ref_get(v___y_392_);
v_env_396_ = lean_ctor_get(v___x_395_, 0);
lean_inc_ref(v_env_396_);
lean_dec(v___x_395_);
v___x_397_ = 1;
v___x_398_ = l_Lean_Environment_contains(v_env_396_, v_reservedName_394_, v___x_397_);
lean_dec_ref(v_env_396_);
if (v___x_398_ == 0)
{
lean_object* v___x_399_; uint8_t v_tag_400_; 
lean_dec(v_reservedName_394_);
lean_dec(v_declName_389_);
v___x_399_ = lean_box(0);
v_tag_400_ = 0;
struct lean_results_1 _res = {v___x_399_, v_tag_400_};
return _res;
}
else
{
return l_Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0(v_declName_389_, v_reservedName_394_, v___y_391_, v___y_392_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0___boxed(lean_object* v_declName_403_, lean_object* v_suffix_404_, lean_object* v___y_405_, lean_object* v___y_406_, lean_object* v___y_407_){
_start:
{
lean_object* v_res_408_; 
{
struct lean_results_1 _res = l_Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0(v_declName_403_, v_suffix_404_, v___y_405_, v___y_406_);
v_res_408_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_408_, 0, _res.v0);
}
lean_dec(v___y_406_);
lean_dec_ref(v___y_405_);
return v_res_408_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ensureEqnReservedNamesAvailable(lean_object* v_declName_409_, lean_object* v_a_410_, lean_object* v_a_411_){
_start:
{
lean_object* v___x_413_; lean_object* v___y_414_; uint8_t v___y_415_; 
v___x_413_ = ((lean_object*)(l_Lean_Meta_eqUnfoldThmSuffix___closed__0));
lean_inc(v_declName_409_);
{
struct lean_results_1 _res = l_Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0(v_declName_409_, v___x_413_, v_a_410_, v_a_411_);
v___y_414_ = _res.v0;
v___y_415_ = _res.v1;
}
if (v___y_415_ == 0)
{
lean_object* v___x_416_; lean_object* v___y_417_; uint8_t v___y_418_; 
lean_dec(v___y_414_);
v___x_416_ = ((lean_object*)(l_Lean_Meta_unfoldThmSuffix___closed__0));
lean_inc(v_declName_409_);
{
struct lean_results_1 _res = l_Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0(v_declName_409_, v___x_416_, v_a_410_, v_a_411_);
v___y_417_ = _res.v0;
v___y_418_ = _res.v1;
}
if (v___y_418_ == 0)
{
lean_object* v___x_419_; 
lean_dec(v___y_417_);
v___x_419_ = ((lean_object*)(l_Lean_Meta_eqn1ThmSuffix___closed__0));
return l_Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0(v_declName_409_, v___x_419_, v_a_410_, v_a_411_);
}
else
{
lean_dec(v_declName_409_);
struct lean_results_1 _res = {v___y_417_, v___y_418_};
return _res;
}
}
else
{
lean_dec(v_declName_409_);
struct lean_results_1 _res = {v___y_414_, v___y_415_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ensureEqnReservedNamesAvailable___boxed(lean_object* v_declName_422_, lean_object* v_a_423_, lean_object* v_a_424_, lean_object* v_a_425_){
_start:
{
lean_object* v_res_426_; 
{
struct lean_results_1 _res = l_Lean_Meta_ensureEqnReservedNamesAvailable(v_declName_422_, v_a_423_, v_a_424_);
v_res_426_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_426_, 0, _res.v0);
}
lean_dec(v_a_424_);
lean_dec_ref(v_a_423_);
return v_res_426_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_427_, lean_object* v_msg_428_, lean_object* v___y_429_, lean_object* v___y_430_){
_start:
{
return l_Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1___redArg(v_msg_428_, v___y_429_, v___y_430_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b1_434_, lean_object* v_msg_435_, lean_object* v___y_436_, lean_object* v___y_437_, lean_object* v___y_438_){
_start:
{
lean_object* v_res_439_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1(v_00_u03b1_434_, v_msg_435_, v___y_436_, v___y_437_);
v_res_439_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_439_, 0, _res.v0);
}
lean_dec(v___y_437_);
lean_dec_ref(v___y_436_);
return v_res_439_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Eqns_293013915____hygCtx___hyg_2_(lean_object* v_env_440_, lean_object* v_n_441_){
_start:
{
lean_object* v___x_442_; 
lean_inc(v_n_441_);
lean_inc_ref(v_env_440_);
v___x_442_ = l_Lean_Meta_declFromEqLikeName(v_env_440_, v_n_441_);
if (lean_obj_tag(v___x_442_) == 1)
{
lean_object* v_val_443_; lean_object* v_fst_444_; lean_object* v_snd_445_; lean_object* v___x_446_; uint8_t v___x_447_; 
v_val_443_ = lean_ctor_get(v___x_442_, 0);
lean_inc(v_val_443_);
lean_dec_ref_known(v___x_442_, 1);
v_fst_444_ = lean_ctor_get(v_val_443_, 0);
lean_inc(v_fst_444_);
v_snd_445_ = lean_ctor_get(v_val_443_, 1);
lean_inc(v_snd_445_);
lean_dec(v_val_443_);
v___x_446_ = l_Lean_Meta_mkEqLikeNameFor(v_env_440_, v_fst_444_, v_snd_445_);
v___x_447_ = lean_name_eq(v_n_441_, v___x_446_);
lean_dec(v___x_446_);
lean_dec(v_n_441_);
return v___x_447_;
}
else
{
uint8_t v___x_448_; 
lean_dec(v___x_442_);
lean_dec(v_n_441_);
lean_dec_ref(v_env_440_);
v___x_448_ = 0;
return v___x_448_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Eqns_293013915____hygCtx___hyg_2____boxed(lean_object* v_env_449_, lean_object* v_n_450_){
_start:
{
uint8_t v_res_451_; lean_object* v_r_452_; 
v_res_451_ = l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Eqns_293013915____hygCtx___hyg_2_(v_env_449_, v_n_450_);
v_r_452_ = lean_box(v_res_451_);
return v_r_452_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_293013915____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_456_; lean_object* v___x_457_; 
v___f_456_ = ((lean_object*)(l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Eqns_293013915____hygCtx___hyg_2_));
v___x_457_ = ((lean_object*)(l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Eqns_293013915____hygCtx___hyg_2_));
return l_Lean_registerReservedNamePredicate(v___x_457_, v___f_456_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_293013915____hygCtx___hyg_2____boxed(lean_object* v_a_460_){
_start:
{
lean_object* v_res_461_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_293013915____hygCtx___hyg_2_();
v_res_461_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_461_, 0, _res.v0);
}
return v_res_461_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3508565914____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_463_; lean_object* v___x_464_; uint8_t v_tag_465_; 
v___x_463_ = lean_box(0);
v___x_464_ = lean_st_mk_ref(v___x_463_);
v_tag_465_ = 0;
struct lean_results_1 _res = {v___x_464_, v_tag_465_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3508565914____hygCtx___hyg_2____boxed(lean_object* v_a_466_){
_start:
{
lean_object* v_res_467_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3508565914____hygCtx___hyg_2_();
v_res_467_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_467_, 0, _res.v0);
}
return v_res_467_;
}
}
static lean_object* _init_l_Lean_Meta_registerGetEqnsFn___closed__1(void){
_start:
{
lean_object* v___x_469_; lean_object* v___x_470_; 
v___x_469_ = ((lean_object*)(l_Lean_Meta_registerGetEqnsFn___closed__0));
v___x_470_ = lean_mk_io_user_error(v___x_469_);
return v___x_470_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_registerGetEqnsFn(lean_object* v_f_471_){
_start:
{
uint8_t v___x_473_; 
v___x_473_ = l_Lean_initializing();
if (v___x_473_ == 0)
{
lean_object* v___x_474_; uint8_t v_tag_475_; 
lean_dec_ref(v_f_471_);
v___x_474_ = lean_obj_once(&l_Lean_Meta_registerGetEqnsFn___closed__1, &l_Lean_Meta_registerGetEqnsFn___closed__1_once, _init_l_Lean_Meta_registerGetEqnsFn___closed__1);
v_tag_475_ = 1;
struct lean_results_1 _res = {v___x_474_, v_tag_475_};
return _res;
}
else
{
lean_object* v___x_476_; lean_object* v___x_477_; lean_object* v___x_478_; lean_object* v___x_479_; uint8_t v_tag_480_; 
v___x_476_ = l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFnsRef;
v___x_477_ = lean_st_ref_take(v___x_476_);
v___x_478_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_478_, 0, v_f_471_);
lean_ctor_set(v___x_478_, 1, v___x_477_);
v___x_479_ = lean_st_ref_put(v___x_476_, v___x_478_);
v_tag_480_ = 0;
struct lean_results_1 _res = {v___x_479_, v_tag_480_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_registerGetEqnsFn___boxed(lean_object* v_f_481_, lean_object* v_a_482_){
_start:
{
lean_object* v_res_483_; 
{
struct lean_results_1 _res = l_Lean_Meta_registerGetEqnsFn(v_f_481_);
v_res_483_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_483_, 0, _res.v0);
}
return v_res_483_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Eqns_0__Lean_Meta_shouldGenerateEqnThms(lean_object* v_declName_484_, lean_object* v_a_485_, lean_object* v_a_486_, lean_object* v_a_487_, lean_object* v_a_488_){
_start:
{
lean_object* v___x_494_; lean_object* v_env_495_; uint8_t v___x_496_; lean_object* v___x_497_; 
v___x_494_ = lean_st_ref_get(v_a_488_);
v_env_495_ = lean_ctor_get(v___x_494_, 0);
lean_inc_ref(v_env_495_);
lean_dec(v___x_494_);
v___x_496_ = 0;
v___x_497_ = l_Lean_Environment_findAsync_x3f(v_env_495_, v_declName_484_, v___x_496_);
lean_dec_ref(v_env_495_);
if (lean_obj_tag(v___x_497_) == 1)
{
lean_object* v_val_498_; uint8_t v_kind_499_; 
v_val_498_ = lean_ctor_get(v___x_497_, 0);
lean_inc(v_val_498_);
lean_dec_ref_known(v___x_497_, 1);
v_kind_499_ = lean_ctor_get_uint8(v_val_498_, sizeof(void*)*3);
if (v_kind_499_ == 0)
{
lean_object* v_sig_500_; lean_object* v___x_501_; lean_object* v_env_502_; uint8_t v___x_503_; 
v_sig_500_ = lean_ctor_get(v_val_498_, 1);
lean_inc_ref(v_sig_500_);
lean_dec(v_val_498_);
v___x_501_ = lean_st_ref_get(v_a_488_);
v_env_502_ = lean_ctor_get(v___x_501_, 0);
lean_inc_ref(v_env_502_);
lean_dec(v___x_501_);
v___x_503_ = l_Lean_Meta_isMatcherCore(v_env_502_, v_declName_484_);
lean_dec_ref(v_env_502_);
if (v___x_503_ == 0)
{
lean_object* v___x_504_; lean_object* v_type_505_; lean_object* v___y_506_; uint8_t v___y_507_; 
v___x_504_ = lean_task_get_own(v_sig_500_);
v_type_505_ = lean_ctor_get(v___x_504_, 2);
lean_inc_ref(v_type_505_);
lean_dec(v___x_504_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v_type_505_, v_a_485_, v_a_486_, v_a_487_, v_a_488_);
v___y_506_ = _res.v0;
v___y_507_ = _res.v1;
}
if (v___y_507_ == 0)
{
uint8_t v___x_508_; 
v___x_508_ = lean_unbox(v___y_506_);
lean_dec(v___y_506_);
if (v___x_508_ == 0)
{
uint8_t v___x_509_; uint8_t v_tag_510_; lean_object* v___x_511_; 
v___x_509_ = 1;
v_tag_510_ = 0;
v___x_511_ = lean_box(v___x_509_);
struct lean_results_1 _res = {v___x_511_, v_tag_510_};
return _res;
}
else
{
uint8_t v_tag_512_; lean_object* v___x_513_; 
v_tag_512_ = 0;
v___x_513_ = lean_box(v___x_503_);
struct lean_results_1 _res = {v___x_513_, v_tag_512_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_506_, v___y_507_};
return _res;
}
}
else
{
uint8_t v_tag_514_; lean_object* v___x_515_; 
lean_dec_ref(v_sig_500_);
v_tag_514_ = 0;
v___x_515_ = lean_box(v___x_496_);
struct lean_results_1 _res = {v___x_515_, v_tag_514_};
return _res;
}
}
else
{
lean_dec(v_val_498_);
lean_dec(v_declName_484_);
goto v___jp_490_;
}
}
else
{
lean_dec(v___x_497_);
lean_dec(v_declName_484_);
goto v___jp_490_;
}
v___jp_490_:
{
uint8_t v___x_491_; uint8_t v_tag_492_; lean_object* v___x_493_; 
v___x_491_ = 0;
v_tag_492_ = 0;
v___x_493_ = lean_box(v___x_491_);
struct lean_results_1 _res = {v___x_493_, v_tag_492_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_shouldGenerateEqnThms___boxed(lean_object* v_declName_516_, lean_object* v_a_517_, lean_object* v_a_518_, lean_object* v_a_519_, lean_object* v_a_520_, lean_object* v_a_521_){
_start:
{
lean_object* v_res_522_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Eqns_0__Lean_Meta_shouldGenerateEqnThms(v_declName_516_, v_a_517_, v_a_518_, v_a_519_, v_a_520_);
v_res_522_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_522_, 0, _res.v0);
}
lean_dec(v_a_520_);
lean_dec_ref(v_a_519_);
lean_dec(v_a_518_);
lean_dec_ref(v_a_517_);
return v_res_522_;
}
}
static lean_object* _init_l_Lean_Meta_instInhabitedEqnsExtState_default___closed__0(void){
_start:
{
lean_object* v___x_523_; lean_object* v___x_524_; 
v___x_523_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__0);
v___x_524_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_524_, 0, v___x_523_);
return v___x_524_;
}
}
static lean_object* _init_l_Lean_Meta_instInhabitedEqnsExtState_default(void){
_start:
{
lean_object* v___x_525_; 
v___x_525_ = lean_obj_once(&l_Lean_Meta_instInhabitedEqnsExtState_default___closed__0, &l_Lean_Meta_instInhabitedEqnsExtState_default___closed__0_once, _init_l_Lean_Meta_instInhabitedEqnsExtState_default___closed__0);
return v___x_525_;
}
}
static lean_object* _init_l_Lean_Meta_instInhabitedEqnsExtState(void){
_start:
{
lean_object* v___x_526_; 
v___x_526_ = l_Lean_Meta_instInhabitedEqnsExtState_default;
return v___x_526_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Eqns_222358314____hygCtx___hyg_2_(lean_object* v___x_527_){
_start:
{
uint8_t v_tag_529_; 
v_tag_529_ = 0;
struct lean_results_1 _res = {v___x_527_, v_tag_529_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Eqns_222358314____hygCtx___hyg_2____boxed(lean_object* v___x_530_, lean_object* v___y_531_){
_start:
{
lean_object* v_res_532_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Eqns_222358314____hygCtx___hyg_2_(v___x_530_);
v_res_532_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_532_, 0, _res.v0);
}
return v_res_532_;
}
}
static lean_object* _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Eqns_222358314____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_533_; lean_object* v___f_534_; 
v___x_533_ = lean_obj_once(&l_Lean_Meta_instInhabitedEqnsExtState_default___closed__0, &l_Lean_Meta_instInhabitedEqnsExtState_default___closed__0_once, _init_l_Lean_Meta_instInhabitedEqnsExtState_default___closed__0);
v___f_534_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Eqns_222358314____hygCtx___hyg_2____boxed), 2, 1);
lean_closure_set(v___f_534_, 0, v___x_533_);
return v___f_534_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_222358314____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_541_; lean_object* v___x_542_; lean_object* v___x_543_; lean_object* v___x_544_; uint8_t v___x_545_; uint8_t v___x_546_; 
v___f_541_ = lean_obj_once(&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Eqns_222358314____hygCtx___hyg_2_, &l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Eqns_222358314____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Eqns_222358314____hygCtx___hyg_2_);
v___x_542_ = lean_box(0);
v___x_543_ = lean_box(1);
v___x_544_ = ((lean_object*)(l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Eqns_222358314____hygCtx___hyg_2_));
v___x_545_ = 0;
v___x_546_ = 1;
return l_Lean_registerEnvExtension___redArg(v___f_541_, v___x_542_, v___x_543_, v___x_544_, v___x_545_, v___x_546_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_222358314____hygCtx___hyg_2____boxed(lean_object* v_a_549_){
_start:
{
lean_object* v_res_550_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_222358314____hygCtx___hyg_2_();
v_res_550_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_550_, 0, _res.v0);
}
return v_res_550_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_withEqnOptions_spec__1(lean_object* v_opts_551_, lean_object* v_opt_552_){
_start:
{
lean_object* v_name_553_; lean_object* v_defValue_554_; lean_object* v_map_555_; lean_object* v___x_556_; 
v_name_553_ = lean_ctor_get(v_opt_552_, 0);
v_defValue_554_ = lean_ctor_get(v_opt_552_, 1);
v_map_555_ = lean_ctor_get(v_opts_551_, 0);
v___x_556_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_555_, v_name_553_);
if (!lean_is_scalar(v___x_556_))
{
lean_object* v_val_557_; 
v_val_557_ = lean_ctor_get(v___x_556_, 0);
lean_inc(v_val_557_);
lean_dec_ref_known(v___x_556_, 1);
if (lean_obj_tag(v_val_557_) == 3)
{
lean_object* v_v_558_; 
v_v_558_ = lean_ctor_get(v_val_557_, 0);
lean_inc(v_v_558_);
lean_dec_ref_known(v_val_557_, 1);
return v_v_558_;
}
else
{
lean_dec(v_val_557_);
lean_inc(v_defValue_554_);
return v_defValue_554_;
}
}
else
{
lean_inc(v_defValue_554_);
return v_defValue_554_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_withEqnOptions_spec__1___boxed(lean_object* v_opts_559_, lean_object* v_opt_560_){
_start:
{
lean_object* v_res_561_; 
v_res_561_ = l_Lean_Option_get___at___00Lean_Meta_withEqnOptions_spec__1(v_opts_559_, v_opt_560_);
lean_dec_ref(v_opt_560_);
lean_dec_ref(v_opts_559_);
return v_res_561_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_withEqnOptions_spec__2(lean_object* v_as_565_, size_t v_sz_566_, size_t v_i_567_, lean_object* v_b_568_){
_start:
{
lean_object* v_a_570_; uint8_t v___x_574_; 
v___x_574_ = lean_usize_dec_lt(v_i_567_, v_sz_566_);
if (v___x_574_ == 0)
{
return v_b_568_;
}
else
{
lean_object* v_a_575_; lean_object* v_fst_576_; lean_object* v_snd_577_; lean_object* v_map_578_; uint8_t v_hasTrace_579_; lean_object* v___x_581_; uint8_t v_isShared_582_; uint8_t v_isSharedCheck_592_; 
v_a_575_ = lean_array_uget_borrowed(v_as_565_, v_i_567_);
v_fst_576_ = lean_ctor_get(v_a_575_, 0);
v_snd_577_ = lean_ctor_get(v_a_575_, 1);
v_map_578_ = lean_ctor_get(v_b_568_, 0);
v_hasTrace_579_ = lean_ctor_get_uint8(v_b_568_, sizeof(void*)*1);
v_isSharedCheck_592_ = !lean_is_exclusive(v_b_568_);
if (v_isSharedCheck_592_ == 0)
{
v___x_581_ = v_b_568_;
v_isShared_582_ = v_isSharedCheck_592_;
goto v_resetjp_580_;
}
else
{
lean_inc(v_map_578_);
lean_dec(v_b_568_);
v___x_581_ = lean_box(0);
v_isShared_582_ = v_isSharedCheck_592_;
goto v_resetjp_580_;
}
v_resetjp_580_:
{
lean_object* v___x_583_; 
lean_inc(v_snd_577_);
lean_inc(v_fst_576_);
v___x_583_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_fst_576_, v_snd_577_, v_map_578_);
if (v_hasTrace_579_ == 0)
{
lean_object* v___x_584_; uint8_t v___x_585_; lean_object* v___x_587_; 
v___x_584_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_withEqnOptions_spec__2___closed__1));
v___x_585_ = l_Lean_Name_isPrefixOf(v___x_584_, v_fst_576_);
if (v_isShared_582_ == 0)
{
lean_ctor_set(v___x_581_, 0, v___x_583_);
v___x_587_ = v___x_581_;
goto v_reusejp_586_;
}
else
{
lean_object* v_reuseFailAlloc_588_; 
v_reuseFailAlloc_588_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_588_, 0, v___x_583_);
v___x_587_ = v_reuseFailAlloc_588_;
goto v_reusejp_586_;
}
v_reusejp_586_:
{
lean_ctor_set_uint8(v___x_587_, sizeof(void*)*1, v___x_585_);
v_a_570_ = v___x_587_;
goto v___jp_569_;
}
}
else
{
lean_object* v___x_590_; 
if (v_isShared_582_ == 0)
{
lean_ctor_set(v___x_581_, 0, v___x_583_);
v___x_590_ = v___x_581_;
goto v_reusejp_589_;
}
else
{
lean_object* v_reuseFailAlloc_591_; 
v_reuseFailAlloc_591_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_591_, 0, v___x_583_);
lean_ctor_set_uint8(v_reuseFailAlloc_591_, sizeof(void*)*1, v_hasTrace_579_);
v___x_590_ = v_reuseFailAlloc_591_;
goto v_reusejp_589_;
}
v_reusejp_589_:
{
v_a_570_ = v___x_590_;
goto v___jp_569_;
}
}
}
}
v___jp_569_:
{
size_t v___x_571_; size_t v___x_572_; 
v___x_571_ = ((size_t)1ULL);
v___x_572_ = lean_usize_add(v_i_567_, v___x_571_);
v_i_567_ = v___x_572_;
v_b_568_ = v_a_570_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_withEqnOptions_spec__2___boxed(lean_object* v_as_593_, lean_object* v_sz_594_, lean_object* v_i_595_, lean_object* v_b_596_){
_start:
{
size_t v_sz_boxed_597_; size_t v_i_boxed_598_; lean_object* v_res_599_; 
v_sz_boxed_597_ = lean_unbox_usize(v_sz_594_);
lean_dec(v_sz_594_);
v_i_boxed_598_ = lean_unbox_usize(v_i_595_);
lean_dec(v_i_595_);
v_res_599_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_withEqnOptions_spec__2(v_as_593_, v_sz_boxed_597_, v_i_boxed_598_, v_b_596_);
lean_dec_ref(v_as_593_);
return v_res_599_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_withEqnOptions_spec__0_spec__0(lean_object* v_o_600_, lean_object* v_k_601_, uint8_t v_v_602_){
_start:
{
lean_object* v_map_603_; uint8_t v_hasTrace_604_; lean_object* v___x_606_; uint8_t v_isShared_607_; uint8_t v_isSharedCheck_618_; 
v_map_603_ = lean_ctor_get(v_o_600_, 0);
v_hasTrace_604_ = lean_ctor_get_uint8(v_o_600_, sizeof(void*)*1);
v_isSharedCheck_618_ = !lean_is_exclusive(v_o_600_);
if (v_isSharedCheck_618_ == 0)
{
v___x_606_ = v_o_600_;
v_isShared_607_ = v_isSharedCheck_618_;
goto v_resetjp_605_;
}
else
{
lean_inc(v_map_603_);
lean_dec(v_o_600_);
v___x_606_ = lean_box(0);
v_isShared_607_ = v_isSharedCheck_618_;
goto v_resetjp_605_;
}
v_resetjp_605_:
{
lean_object* v___x_608_; lean_object* v___x_609_; 
v___x_608_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_608_, 0, v_v_602_);
lean_inc(v_k_601_);
v___x_609_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_601_, v___x_608_, v_map_603_);
if (v_hasTrace_604_ == 0)
{
lean_object* v___x_610_; uint8_t v___x_611_; lean_object* v___x_613_; 
v___x_610_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_withEqnOptions_spec__2___closed__1));
v___x_611_ = l_Lean_Name_isPrefixOf(v___x_610_, v_k_601_);
lean_dec(v_k_601_);
if (v_isShared_607_ == 0)
{
lean_ctor_set(v___x_606_, 0, v___x_609_);
v___x_613_ = v___x_606_;
goto v_reusejp_612_;
}
else
{
lean_object* v_reuseFailAlloc_614_; 
v_reuseFailAlloc_614_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_614_, 0, v___x_609_);
v___x_613_ = v_reuseFailAlloc_614_;
goto v_reusejp_612_;
}
v_reusejp_612_:
{
lean_ctor_set_uint8(v___x_613_, sizeof(void*)*1, v___x_611_);
return v___x_613_;
}
}
else
{
lean_object* v___x_616_; 
lean_dec(v_k_601_);
if (v_isShared_607_ == 0)
{
lean_ctor_set(v___x_606_, 0, v___x_609_);
v___x_616_ = v___x_606_;
goto v_reusejp_615_;
}
else
{
lean_object* v_reuseFailAlloc_617_; 
v_reuseFailAlloc_617_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_617_, 0, v___x_609_);
lean_ctor_set_uint8(v_reuseFailAlloc_617_, sizeof(void*)*1, v_hasTrace_604_);
v___x_616_ = v_reuseFailAlloc_617_;
goto v_reusejp_615_;
}
v_reusejp_615_:
{
return v___x_616_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_withEqnOptions_spec__0_spec__0___boxed(lean_object* v_o_619_, lean_object* v_k_620_, lean_object* v_v_621_){
_start:
{
uint8_t v_v_boxed_622_; lean_object* v_res_623_; 
v_v_boxed_622_ = lean_unbox(v_v_621_);
v_res_623_ = l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_withEqnOptions_spec__0_spec__0(v_o_619_, v_k_620_, v_v_boxed_622_);
return v_res_623_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Meta_withEqnOptions_spec__0(lean_object* v_opts_624_, lean_object* v_opt_625_, uint8_t v_val_626_){
_start:
{
lean_object* v_name_627_; lean_object* v___x_628_; 
v_name_627_ = lean_ctor_get(v_opt_625_, 0);
lean_inc(v_name_627_);
lean_dec_ref(v_opt_625_);
v___x_628_ = l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_withEqnOptions_spec__0_spec__0(v_opts_624_, v_name_627_, v_val_626_);
return v___x_628_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Meta_withEqnOptions_spec__0___boxed(lean_object* v_opts_629_, lean_object* v_opt_630_, lean_object* v_val_631_){
_start:
{
uint8_t v_val_boxed_632_; lean_object* v_res_633_; 
v_val_boxed_632_ = lean_unbox(v_val_631_);
v_res_633_ = l_Lean_Option_set___at___00Lean_Meta_withEqnOptions_spec__0(v_opts_629_, v_opt_630_, v_val_boxed_632_);
return v_res_633_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_withEqnOptions_spec__3(lean_object* v_as_634_, size_t v_i_635_, size_t v_stop_636_, lean_object* v_b_637_){
_start:
{
uint8_t v___x_638_; 
v___x_638_ = lean_usize_dec_eq(v_i_635_, v_stop_636_);
if (v___x_638_ == 0)
{
lean_object* v___x_639_; lean_object* v_defValue_640_; uint8_t v___x_641_; lean_object* v___x_642_; size_t v___x_643_; size_t v___x_644_; 
v___x_639_ = lean_array_uget_borrowed(v_as_634_, v_i_635_);
v_defValue_640_ = lean_ctor_get(v___x_639_, 1);
v___x_641_ = lean_unbox(v_defValue_640_);
lean_inc(v___x_639_);
v___x_642_ = l_Lean_Option_set___at___00Lean_Meta_withEqnOptions_spec__0(v_b_637_, v___x_639_, v___x_641_);
v___x_643_ = ((size_t)1ULL);
v___x_644_ = lean_usize_add(v_i_635_, v___x_643_);
v_i_635_ = v___x_644_;
v_b_637_ = v___x_642_;
goto _start;
}
else
{
return v_b_637_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_withEqnOptions_spec__3___boxed(lean_object* v_as_646_, lean_object* v_i_647_, lean_object* v_stop_648_, lean_object* v_b_649_){
_start:
{
size_t v_i_boxed_650_; size_t v_stop_boxed_651_; lean_object* v_res_652_; 
v_i_boxed_650_ = lean_unbox_usize(v_i_647_);
lean_dec(v_i_647_);
v_stop_boxed_651_ = lean_unbox_usize(v_stop_648_);
lean_dec(v_stop_648_);
v_res_652_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_withEqnOptions_spec__3(v_as_646_, v_i_boxed_650_, v_stop_boxed_651_, v_b_649_);
lean_dec_ref(v_as_646_);
return v_res_652_;
}
}
static lean_object* _init_l_Lean_Meta_withEqnOptions___redArg___closed__0(void){
_start:
{
lean_object* v___x_653_; lean_object* v___x_654_; 
v___x_653_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__0);
v___x_654_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_654_, 0, v___x_653_);
return v___x_654_;
}
}
static lean_object* _init_l_Lean_Meta_withEqnOptions___redArg___closed__1(void){
_start:
{
lean_object* v___x_655_; lean_object* v___x_656_; 
v___x_655_ = lean_obj_once(&l_Lean_Meta_withEqnOptions___redArg___closed__0, &l_Lean_Meta_withEqnOptions___redArg___closed__0_once, _init_l_Lean_Meta_withEqnOptions___redArg___closed__0);
v___x_656_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_656_, 0, v___x_655_);
lean_ctor_set(v___x_656_, 1, v___x_655_);
return v___x_656_;
}
}
static lean_object* _init_l_Lean_Meta_withEqnOptions___redArg___closed__2(void){
_start:
{
lean_object* v___x_657_; lean_object* v___x_658_; 
v___x_657_ = l_Lean_Meta_eqnAffectingOptions;
v___x_658_ = lean_array_get_size(v___x_657_);
return v___x_658_;
}
}
static uint8_t _init_l_Lean_Meta_withEqnOptions___redArg___closed__3(void){
_start:
{
lean_object* v___x_659_; lean_object* v___x_660_; uint8_t v___x_661_; 
v___x_659_ = lean_obj_once(&l_Lean_Meta_withEqnOptions___redArg___closed__2, &l_Lean_Meta_withEqnOptions___redArg___closed__2_once, _init_l_Lean_Meta_withEqnOptions___redArg___closed__2);
v___x_660_ = lean_unsigned_to_nat(0u);
v___x_661_ = lean_nat_dec_lt(v___x_660_, v___x_659_);
return v___x_661_;
}
}
static size_t _init_l_Lean_Meta_withEqnOptions___redArg___closed__4(void){
_start:
{
lean_object* v___x_662_; size_t v___x_663_; 
v___x_662_ = lean_obj_once(&l_Lean_Meta_withEqnOptions___redArg___closed__2, &l_Lean_Meta_withEqnOptions___redArg___closed__2_once, _init_l_Lean_Meta_withEqnOptions___redArg___closed__2);
v___x_663_ = lean_usize_of_nat(v___x_662_);
return v___x_663_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withEqnOptions___redArg(lean_object* v_declName_664_, lean_object* v_act_665_, lean_object* v_a_666_, lean_object* v_a_667_, lean_object* v_a_668_, lean_object* v_a_669_){
_start:
{
uint16_t v___y_672_; lean_object* v___y_673_; lean_object* v_fileName_674_; lean_object* v_fileMap_675_; lean_object* v_currNamespace_676_; lean_object* v_openDecls_677_; lean_object* v_initHeartbeats_678_; lean_object* v_maxHeartbeats_679_; lean_object* v_quotContext_680_; lean_object* v_currMacroScope_681_; lean_object* v_cancelTk_x3f_682_; lean_object* v_inheritedTraceOptions_683_; lean_object* v_currRecDepth_684_; lean_object* v_ref_685_; uint8_t v_suppressElabErrors_686_; uint8_t v_checkDeprecated_687_; uint8_t v_isRecordingDeps_688_; lean_object* v___y_689_; uint16_t v___y_696_; uint8_t v___y_697_; lean_object* v___y_698_; lean_object* v___x_736_; lean_object* v_toCold_737_; lean_object* v_currRecDepth_738_; lean_object* v_ref_739_; uint8_t v_suppressElabErrors_740_; uint8_t v_checkDeprecated_741_; uint8_t v_isRecordingDeps_742_; lean_object* v_fileName_743_; lean_object* v_fileMap_744_; lean_object* v_options_745_; lean_object* v_currNamespace_746_; lean_object* v_openDecls_747_; lean_object* v_initHeartbeats_748_; lean_object* v_maxHeartbeats_749_; lean_object* v_quotContext_750_; lean_object* v_currMacroScope_751_; lean_object* v_cancelTk_x3f_752_; lean_object* v_inheritedTraceOptions_753_; lean_object* v___y_755_; 
v___x_736_ = lean_st_ref_get(v_a_669_);
v_toCold_737_ = lean_ctor_get(v_a_668_, 0);
v_currRecDepth_738_ = lean_ctor_get(v_a_668_, 1);
v_ref_739_ = lean_ctor_get(v_a_668_, 2);
v_suppressElabErrors_740_ = lean_ctor_get_uint8(v_a_668_, sizeof(void*)*3 + 2);
v_checkDeprecated_741_ = lean_ctor_get_uint8(v_a_668_, sizeof(void*)*3 + 3);
v_isRecordingDeps_742_ = lean_ctor_get_uint8(v_a_668_, sizeof(void*)*3 + 4);
v_fileName_743_ = lean_ctor_get(v_toCold_737_, 0);
v_fileMap_744_ = lean_ctor_get(v_toCold_737_, 1);
v_options_745_ = lean_ctor_get(v_toCold_737_, 2);
v_currNamespace_746_ = lean_ctor_get(v_toCold_737_, 4);
v_openDecls_747_ = lean_ctor_get(v_toCold_737_, 5);
v_initHeartbeats_748_ = lean_ctor_get(v_toCold_737_, 6);
v_maxHeartbeats_749_ = lean_ctor_get(v_toCold_737_, 7);
v_quotContext_750_ = lean_ctor_get(v_toCold_737_, 8);
v_currMacroScope_751_ = lean_ctor_get(v_toCold_737_, 9);
v_cancelTk_x3f_752_ = lean_ctor_get(v_toCold_737_, 10);
v_inheritedTraceOptions_753_ = lean_ctor_get(v_toCold_737_, 11);
if (v_isRecordingDeps_742_ == 0)
{
lean_object* v_env_766_; lean_object* v___x_767_; lean_object* v_toEnvExtension_768_; lean_object* v_asyncMode_769_; uint8_t v___x_770_; lean_object* v___x_771_; 
v_env_766_ = lean_ctor_get(v___x_736_, 0);
lean_inc_ref(v_env_766_);
lean_dec(v___x_736_);
v___x_767_ = l_Lean_Meta_eqnOptionsExt;
v_toEnvExtension_768_ = lean_ctor_get(v___x_767_, 0);
v_asyncMode_769_ = lean_ctor_get(v_toEnvExtension_768_, 2);
v___x_770_ = 0;
v___x_771_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v___x_767_, v_env_766_, v_declName_664_, v_asyncMode_769_, v___x_770_);
lean_dec_ref(v_env_766_);
if (lean_obj_tag(v___x_771_) == 1)
{
lean_object* v_val_772_; lean_object* v___y_774_; lean_object* v___x_778_; uint8_t v___x_779_; 
v_val_772_ = lean_ctor_get(v___x_771_, 0);
lean_inc(v_val_772_);
lean_dec_ref_known(v___x_771_, 1);
v___x_778_ = l_Lean_Meta_eqnAffectingOptions;
v___x_779_ = lean_uint8_once(&l_Lean_Meta_withEqnOptions___redArg___closed__3, &l_Lean_Meta_withEqnOptions___redArg___closed__3_once, _init_l_Lean_Meta_withEqnOptions___redArg___closed__3);
if (v___x_779_ == 0)
{
lean_inc_ref(v_options_745_);
v___y_774_ = v_options_745_;
goto v___jp_773_;
}
else
{
size_t v___x_780_; size_t v___x_781_; lean_object* v___x_782_; 
v___x_780_ = ((size_t)0ULL);
v___x_781_ = lean_usize_once(&l_Lean_Meta_withEqnOptions___redArg___closed__4, &l_Lean_Meta_withEqnOptions___redArg___closed__4_once, _init_l_Lean_Meta_withEqnOptions___redArg___closed__4);
lean_inc_ref(v_options_745_);
v___x_782_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_withEqnOptions_spec__3(v___x_778_, v___x_780_, v___x_781_, v_options_745_);
v___y_774_ = v___x_782_;
goto v___jp_773_;
}
v___jp_773_:
{
size_t v_sz_775_; size_t v___x_776_; lean_object* v___x_777_; 
v_sz_775_ = lean_array_size(v_val_772_);
v___x_776_ = ((size_t)0ULL);
v___x_777_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_withEqnOptions_spec__2(v_val_772_, v_sz_775_, v___x_776_, v___y_774_);
lean_dec(v_val_772_);
v___y_755_ = v___x_777_;
goto v___jp_754_;
}
}
else
{
lean_object* v___x_783_; uint8_t v___x_784_; 
lean_dec(v___x_771_);
v___x_783_ = l_Lean_Meta_eqnAffectingOptions;
v___x_784_ = lean_uint8_once(&l_Lean_Meta_withEqnOptions___redArg___closed__3, &l_Lean_Meta_withEqnOptions___redArg___closed__3_once, _init_l_Lean_Meta_withEqnOptions___redArg___closed__3);
if (v___x_784_ == 0)
{
lean_inc_ref(v_options_745_);
v___y_755_ = v_options_745_;
goto v___jp_754_;
}
else
{
size_t v___x_785_; size_t v___x_786_; lean_object* v___x_787_; 
v___x_785_ = ((size_t)0ULL);
v___x_786_ = lean_usize_once(&l_Lean_Meta_withEqnOptions___redArg___closed__4, &l_Lean_Meta_withEqnOptions___redArg___closed__4_once, _init_l_Lean_Meta_withEqnOptions___redArg___closed__4);
lean_inc_ref(v_options_745_);
v___x_787_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_withEqnOptions_spec__3(v___x_783_, v___x_785_, v___x_786_, v_options_745_);
v___y_755_ = v___x_787_;
goto v___jp_754_;
}
}
}
else
{
lean_object* v___x_788_; 
lean_dec(v___x_736_);
lean_dec(v_declName_664_);
lean_inc_ref(v_options_745_);
v___x_788_ = l_Lean_Core_instMonadWithOptionsCoreM_reportViolation(v_options_745_);
v___y_755_ = v___x_788_;
goto v___jp_754_;
}
v___jp_671_:
{
lean_object* v___x_690_; lean_object* v___x_691_; lean_object* v___x_692_; lean_object* v___x_693_; lean_object* v___x_694_; 
v___x_690_ = l_Lean_maxRecDepth;
v___x_691_ = l_Lean_Option_get___at___00Lean_Meta_withEqnOptions_spec__1(v___y_673_, v___x_690_);
v___x_692_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_692_, 0, v_fileName_674_);
lean_ctor_set(v___x_692_, 1, v_fileMap_675_);
lean_ctor_set(v___x_692_, 2, v___y_673_);
lean_ctor_set(v___x_692_, 3, v___x_691_);
lean_ctor_set(v___x_692_, 4, v_currNamespace_676_);
lean_ctor_set(v___x_692_, 5, v_openDecls_677_);
lean_ctor_set(v___x_692_, 6, v_initHeartbeats_678_);
lean_ctor_set(v___x_692_, 7, v_maxHeartbeats_679_);
lean_ctor_set(v___x_692_, 8, v_quotContext_680_);
lean_ctor_set(v___x_692_, 9, v_currMacroScope_681_);
lean_ctor_set(v___x_692_, 10, v_cancelTk_x3f_682_);
lean_ctor_set(v___x_692_, 11, v_inheritedTraceOptions_683_);
lean_inc(v_ref_685_);
lean_inc(v_currRecDepth_684_);
v___x_693_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_693_, 0, v___x_692_);
lean_ctor_set(v___x_693_, 1, v_currRecDepth_684_);
lean_ctor_set(v___x_693_, 2, v_ref_685_);
lean_ctor_set_uint16(v___x_693_, sizeof(void*)*3, v___y_672_);
lean_ctor_set_uint8(v___x_693_, sizeof(void*)*3 + 2, v_suppressElabErrors_686_);
lean_ctor_set_uint8(v___x_693_, sizeof(void*)*3 + 3, v_checkDeprecated_687_);
lean_ctor_set_uint8(v___x_693_, sizeof(void*)*3 + 4, v_isRecordingDeps_688_);
lean_inc(v___y_689_);
lean_inc(v_a_667_);
lean_inc_ref(v_a_666_);
v___x_694_ = lean_apply_5(v_act_665_, v_a_666_, v_a_667_, v___x_693_, v___y_689_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_694_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_694_);
lean_dec_ref(v___x_694_);
return _res;
}
v___jp_695_:
{
lean_object* v___x_699_; lean_object* v_env_700_; lean_object* v_nextMacroScope_701_; lean_object* v_ngen_702_; lean_object* v_auxDeclNGen_703_; lean_object* v_traceState_704_; lean_object* v_recordedDeps_705_; lean_object* v_messages_706_; lean_object* v_infoState_707_; lean_object* v_snapshotTasks_708_; lean_object* v___x_710_; uint8_t v_isShared_711_; uint8_t v_isSharedCheck_734_; 
v___x_699_ = lean_st_ref_take(v_a_669_);
v_env_700_ = lean_ctor_get(v___x_699_, 0);
v_nextMacroScope_701_ = lean_ctor_get(v___x_699_, 1);
v_ngen_702_ = lean_ctor_get(v___x_699_, 2);
v_auxDeclNGen_703_ = lean_ctor_get(v___x_699_, 3);
v_traceState_704_ = lean_ctor_get(v___x_699_, 4);
v_recordedDeps_705_ = lean_ctor_get(v___x_699_, 6);
v_messages_706_ = lean_ctor_get(v___x_699_, 7);
v_infoState_707_ = lean_ctor_get(v___x_699_, 8);
v_snapshotTasks_708_ = lean_ctor_get(v___x_699_, 9);
v_isSharedCheck_734_ = !lean_is_exclusive(v___x_699_);
if (v_isSharedCheck_734_ == 0)
{
lean_object* v_unused_735_; 
v_unused_735_ = lean_ctor_get(v___x_699_, 5);
lean_dec(v_unused_735_);
v___x_710_ = v___x_699_;
v_isShared_711_ = v_isSharedCheck_734_;
goto v_resetjp_709_;
}
else
{
lean_inc(v_snapshotTasks_708_);
lean_inc(v_infoState_707_);
lean_inc(v_messages_706_);
lean_inc(v_recordedDeps_705_);
lean_inc(v_traceState_704_);
lean_inc(v_auxDeclNGen_703_);
lean_inc(v_ngen_702_);
lean_inc(v_nextMacroScope_701_);
lean_inc(v_env_700_);
lean_dec(v___x_699_);
v___x_710_ = lean_box(0);
v_isShared_711_ = v_isSharedCheck_734_;
goto v_resetjp_709_;
}
v_resetjp_709_:
{
lean_object* v___x_712_; lean_object* v___x_713_; lean_object* v___x_715_; 
v___x_712_ = l_Lean_Kernel_enableDiag(v_env_700_, v___y_697_);
v___x_713_ = lean_obj_once(&l_Lean_Meta_withEqnOptions___redArg___closed__1, &l_Lean_Meta_withEqnOptions___redArg___closed__1_once, _init_l_Lean_Meta_withEqnOptions___redArg___closed__1);
if (v_isShared_711_ == 0)
{
lean_ctor_set(v___x_710_, 5, v___x_713_);
lean_ctor_set(v___x_710_, 0, v___x_712_);
v___x_715_ = v___x_710_;
goto v_reusejp_714_;
}
else
{
lean_object* v_reuseFailAlloc_733_; 
v_reuseFailAlloc_733_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_733_, 0, v___x_712_);
lean_ctor_set(v_reuseFailAlloc_733_, 1, v_nextMacroScope_701_);
lean_ctor_set(v_reuseFailAlloc_733_, 2, v_ngen_702_);
lean_ctor_set(v_reuseFailAlloc_733_, 3, v_auxDeclNGen_703_);
lean_ctor_set(v_reuseFailAlloc_733_, 4, v_traceState_704_);
lean_ctor_set(v_reuseFailAlloc_733_, 5, v___x_713_);
lean_ctor_set(v_reuseFailAlloc_733_, 6, v_recordedDeps_705_);
lean_ctor_set(v_reuseFailAlloc_733_, 7, v_messages_706_);
lean_ctor_set(v_reuseFailAlloc_733_, 8, v_infoState_707_);
lean_ctor_set(v_reuseFailAlloc_733_, 9, v_snapshotTasks_708_);
v___x_715_ = v_reuseFailAlloc_733_;
goto v_reusejp_714_;
}
v_reusejp_714_:
{
lean_object* v___x_716_; lean_object* v_toCold_717_; lean_object* v_currRecDepth_718_; lean_object* v_ref_719_; uint8_t v_suppressElabErrors_720_; uint8_t v_checkDeprecated_721_; uint8_t v_isRecordingDeps_722_; lean_object* v_fileName_723_; lean_object* v_fileMap_724_; lean_object* v_currNamespace_725_; lean_object* v_openDecls_726_; lean_object* v_initHeartbeats_727_; lean_object* v_maxHeartbeats_728_; lean_object* v_quotContext_729_; lean_object* v_currMacroScope_730_; lean_object* v_cancelTk_x3f_731_; lean_object* v_inheritedTraceOptions_732_; 
v___x_716_ = lean_st_ref_put(v_a_669_, v___x_715_);
v_toCold_717_ = lean_ctor_get(v_a_668_, 0);
v_currRecDepth_718_ = lean_ctor_get(v_a_668_, 1);
v_ref_719_ = lean_ctor_get(v_a_668_, 2);
v_suppressElabErrors_720_ = lean_ctor_get_uint8(v_a_668_, sizeof(void*)*3 + 2);
v_checkDeprecated_721_ = lean_ctor_get_uint8(v_a_668_, sizeof(void*)*3 + 3);
v_isRecordingDeps_722_ = lean_ctor_get_uint8(v_a_668_, sizeof(void*)*3 + 4);
v_fileName_723_ = lean_ctor_get(v_toCold_717_, 0);
v_fileMap_724_ = lean_ctor_get(v_toCold_717_, 1);
v_currNamespace_725_ = lean_ctor_get(v_toCold_717_, 4);
v_openDecls_726_ = lean_ctor_get(v_toCold_717_, 5);
v_initHeartbeats_727_ = lean_ctor_get(v_toCold_717_, 6);
v_maxHeartbeats_728_ = lean_ctor_get(v_toCold_717_, 7);
v_quotContext_729_ = lean_ctor_get(v_toCold_717_, 8);
v_currMacroScope_730_ = lean_ctor_get(v_toCold_717_, 9);
v_cancelTk_x3f_731_ = lean_ctor_get(v_toCold_717_, 10);
v_inheritedTraceOptions_732_ = lean_ctor_get(v_toCold_717_, 11);
lean_inc_ref(v_inheritedTraceOptions_732_);
lean_inc(v_cancelTk_x3f_731_);
lean_inc(v_currMacroScope_730_);
lean_inc(v_quotContext_729_);
lean_inc(v_maxHeartbeats_728_);
lean_inc(v_initHeartbeats_727_);
lean_inc(v_openDecls_726_);
lean_inc(v_currNamespace_725_);
lean_inc_ref(v_fileMap_724_);
lean_inc_ref(v_fileName_723_);
v___y_672_ = v___y_696_;
v___y_673_ = v___y_698_;
v_fileName_674_ = v_fileName_723_;
v_fileMap_675_ = v_fileMap_724_;
v_currNamespace_676_ = v_currNamespace_725_;
v_openDecls_677_ = v_openDecls_726_;
v_initHeartbeats_678_ = v_initHeartbeats_727_;
v_maxHeartbeats_679_ = v_maxHeartbeats_728_;
v_quotContext_680_ = v_quotContext_729_;
v_currMacroScope_681_ = v_currMacroScope_730_;
v_cancelTk_x3f_682_ = v_cancelTk_x3f_731_;
v_inheritedTraceOptions_683_ = v_inheritedTraceOptions_732_;
v_currRecDepth_684_ = v_currRecDepth_718_;
v_ref_685_ = v_ref_719_;
v_suppressElabErrors_686_ = v_suppressElabErrors_720_;
v_checkDeprecated_687_ = v_checkDeprecated_721_;
v_isRecordingDeps_688_ = v_isRecordingDeps_722_;
v___y_689_ = v_a_669_;
goto v___jp_671_;
}
}
}
v___jp_754_:
{
uint16_t v___x_756_; lean_object* v___x_757_; lean_object* v_env_758_; uint8_t v___x_759_; uint16_t v___x_760_; uint16_t v___x_761_; uint16_t v___x_762_; uint8_t v___x_763_; 
v___x_756_ = l_Lean_OptionFlags_ofOptions(v___y_755_);
v___x_757_ = lean_st_ref_get(v_a_669_);
v_env_758_ = lean_ctor_get(v___x_757_, 0);
lean_inc_ref(v_env_758_);
lean_dec(v___x_757_);
v___x_759_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_758_);
lean_dec_ref(v_env_758_);
v___x_760_ = 512;
v___x_761_ = lean_uint16_land(v___x_756_, v___x_760_);
v___x_762_ = 0;
v___x_763_ = lean_uint16_dec_eq(v___x_761_, v___x_762_);
if (v___x_763_ == 0)
{
if (v___x_759_ == 0)
{
uint8_t v___x_764_; 
v___x_764_ = 1;
v___y_696_ = v___x_756_;
v___y_697_ = v___x_764_;
v___y_698_ = v___y_755_;
goto v___jp_695_;
}
else
{
lean_inc_ref(v_inheritedTraceOptions_753_);
lean_inc(v_cancelTk_x3f_752_);
lean_inc(v_currMacroScope_751_);
lean_inc(v_quotContext_750_);
lean_inc(v_maxHeartbeats_749_);
lean_inc(v_initHeartbeats_748_);
lean_inc(v_openDecls_747_);
lean_inc(v_currNamespace_746_);
lean_inc_ref(v_fileMap_744_);
lean_inc_ref(v_fileName_743_);
v___y_672_ = v___x_756_;
v___y_673_ = v___y_755_;
v_fileName_674_ = v_fileName_743_;
v_fileMap_675_ = v_fileMap_744_;
v_currNamespace_676_ = v_currNamespace_746_;
v_openDecls_677_ = v_openDecls_747_;
v_initHeartbeats_678_ = v_initHeartbeats_748_;
v_maxHeartbeats_679_ = v_maxHeartbeats_749_;
v_quotContext_680_ = v_quotContext_750_;
v_currMacroScope_681_ = v_currMacroScope_751_;
v_cancelTk_x3f_682_ = v_cancelTk_x3f_752_;
v_inheritedTraceOptions_683_ = v_inheritedTraceOptions_753_;
v_currRecDepth_684_ = v_currRecDepth_738_;
v_ref_685_ = v_ref_739_;
v_suppressElabErrors_686_ = v_suppressElabErrors_740_;
v_checkDeprecated_687_ = v_checkDeprecated_741_;
v_isRecordingDeps_688_ = v_isRecordingDeps_742_;
v___y_689_ = v_a_669_;
goto v___jp_671_;
}
}
else
{
if (v___x_759_ == 0)
{
lean_inc_ref(v_inheritedTraceOptions_753_);
lean_inc(v_cancelTk_x3f_752_);
lean_inc(v_currMacroScope_751_);
lean_inc(v_quotContext_750_);
lean_inc(v_maxHeartbeats_749_);
lean_inc(v_initHeartbeats_748_);
lean_inc(v_openDecls_747_);
lean_inc(v_currNamespace_746_);
lean_inc_ref(v_fileMap_744_);
lean_inc_ref(v_fileName_743_);
v___y_672_ = v___x_756_;
v___y_673_ = v___y_755_;
v_fileName_674_ = v_fileName_743_;
v_fileMap_675_ = v_fileMap_744_;
v_currNamespace_676_ = v_currNamespace_746_;
v_openDecls_677_ = v_openDecls_747_;
v_initHeartbeats_678_ = v_initHeartbeats_748_;
v_maxHeartbeats_679_ = v_maxHeartbeats_749_;
v_quotContext_680_ = v_quotContext_750_;
v_currMacroScope_681_ = v_currMacroScope_751_;
v_cancelTk_x3f_682_ = v_cancelTk_x3f_752_;
v_inheritedTraceOptions_683_ = v_inheritedTraceOptions_753_;
v_currRecDepth_684_ = v_currRecDepth_738_;
v_ref_685_ = v_ref_739_;
v_suppressElabErrors_686_ = v_suppressElabErrors_740_;
v_checkDeprecated_687_ = v_checkDeprecated_741_;
v_isRecordingDeps_688_ = v_isRecordingDeps_742_;
v___y_689_ = v_a_669_;
goto v___jp_671_;
}
else
{
uint8_t v___x_765_; 
v___x_765_ = 0;
v___y_696_ = v___x_756_;
v___y_697_ = v___x_765_;
v___y_698_ = v___y_755_;
goto v___jp_695_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withEqnOptions___redArg___boxed(lean_object* v_declName_789_, lean_object* v_act_790_, lean_object* v_a_791_, lean_object* v_a_792_, lean_object* v_a_793_, lean_object* v_a_794_, lean_object* v_a_795_){
_start:
{
lean_object* v_res_796_; 
{
struct lean_results_1 _res = l_Lean_Meta_withEqnOptions___redArg(v_declName_789_, v_act_790_, v_a_791_, v_a_792_, v_a_793_, v_a_794_);
v_res_796_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_796_, 0, _res.v0);
}
lean_dec(v_a_794_);
lean_dec_ref(v_a_793_);
lean_dec(v_a_792_);
lean_dec_ref(v_a_791_);
return v_res_796_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withEqnOptions(lean_object* v_00_u03b1_797_, lean_object* v_declName_798_, lean_object* v_act_799_, lean_object* v_a_800_, lean_object* v_a_801_, lean_object* v_a_802_, lean_object* v_a_803_){
_start:
{
return l_Lean_Meta_withEqnOptions___redArg(v_declName_798_, v_act_799_, v_a_800_, v_a_801_, v_a_802_, v_a_803_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withEqnOptions___boxed(lean_object* v_00_u03b1_807_, lean_object* v_declName_808_, lean_object* v_act_809_, lean_object* v_a_810_, lean_object* v_a_811_, lean_object* v_a_812_, lean_object* v_a_813_, lean_object* v_a_814_){
_start:
{
lean_object* v_res_815_; 
{
struct lean_results_1 _res = l_Lean_Meta_withEqnOptions(v_00_u03b1_807_, v_declName_808_, v_act_809_, v_a_810_, v_a_811_, v_a_812_, v_a_813_);
v_res_815_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_815_, 0, _res.v0);
}
lean_dec(v_a_813_);
lean_dec_ref(v_a_812_);
lean_dec(v_a_811_);
lean_dec_ref(v_a_810_);
return v_res_815_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_mkSimpleEqThm_doRealize_spec__1___redArg(lean_object* v_thm_816_, lean_object* v___y_817_){
_start:
{
lean_object* v___x_819_; lean_object* v_env_820_; lean_object* v_toConstantVal_821_; lean_object* v_value_822_; lean_object* v_all_823_; lean_object* v_type_830_; uint8_t v___x_831_; 
v___x_819_ = lean_st_ref_get(v___y_817_);
v_env_820_ = lean_ctor_get(v___x_819_, 0);
lean_inc_ref_n(v_env_820_, 2);
lean_dec(v___x_819_);
v_toConstantVal_821_ = lean_ctor_get(v_thm_816_, 0);
v_value_822_ = lean_ctor_get(v_thm_816_, 1);
v_all_823_ = lean_ctor_get(v_thm_816_, 2);
v_type_830_ = lean_ctor_get(v_toConstantVal_821_, 2);
v___x_831_ = l_Lean_Environment_hasUnsafe(v_env_820_, v_type_830_);
if (v___x_831_ == 0)
{
uint8_t v___x_832_; 
v___x_832_ = l_Lean_Environment_hasUnsafe(v_env_820_, v_value_822_);
if (v___x_832_ == 0)
{
lean_object* v___x_833_; uint8_t v_tag_834_; 
v___x_833_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_833_, 0, v_thm_816_);
v_tag_834_ = 0;
struct lean_results_1 _res = {v___x_833_, v_tag_834_};
return _res;
}
else
{
lean_inc(v_all_823_);
lean_inc_ref(v_value_822_);
lean_inc_ref(v_toConstantVal_821_);
lean_dec_ref(v_thm_816_);
goto v___jp_824_;
}
}
else
{
lean_inc(v_all_823_);
lean_inc_ref(v_value_822_);
lean_inc_ref(v_toConstantVal_821_);
lean_dec_ref(v_env_820_);
lean_dec_ref(v_thm_816_);
goto v___jp_824_;
}
v___jp_824_:
{
lean_object* v___x_825_; uint8_t v___x_826_; lean_object* v___x_827_; lean_object* v___x_828_; uint8_t v_tag_829_; 
v___x_825_ = lean_box(0);
v___x_826_ = 0;
v___x_827_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_827_, 0, v_toConstantVal_821_);
lean_ctor_set(v___x_827_, 1, v_value_822_);
lean_ctor_set(v___x_827_, 2, v___x_825_);
lean_ctor_set(v___x_827_, 3, v_all_823_);
lean_ctor_set_uint8(v___x_827_, sizeof(void*)*4, v___x_826_);
v___x_828_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_828_, 0, v___x_827_);
v_tag_829_ = 0;
struct lean_results_1 _res = {v___x_828_, v_tag_829_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_mkSimpleEqThm_doRealize_spec__1___redArg___boxed(lean_object* v_thm_835_, lean_object* v___y_836_, lean_object* v___y_837_){
_start:
{
lean_object* v_res_838_; 
{
struct lean_results_1 _res = l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_mkSimpleEqThm_doRealize_spec__1___redArg(v_thm_835_, v___y_836_);
v_res_838_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_838_, 0, _res.v0);
}
lean_dec(v___y_836_);
return v_res_838_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_mkSimpleEqThm_doRealize_spec__1(lean_object* v_thm_839_, lean_object* v___y_840_, lean_object* v___y_841_, lean_object* v___y_842_, lean_object* v___y_843_){
_start:
{
return l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_mkSimpleEqThm_doRealize_spec__1___redArg(v_thm_839_, v___y_843_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_mkSimpleEqThm_doRealize_spec__1___boxed(lean_object* v_thm_847_, lean_object* v___y_848_, lean_object* v___y_849_, lean_object* v___y_850_, lean_object* v___y_851_, lean_object* v___y_852_){
_start:
{
lean_object* v_res_853_; 
{
struct lean_results_1 _res = l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_mkSimpleEqThm_doRealize_spec__1(v_thm_847_, v___y_848_, v___y_849_, v___y_850_, v___y_851_);
v_res_853_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_853_, 0, _res.v0);
}
lean_dec(v___y_851_);
lean_dec_ref(v___y_850_);
lean_dec(v___y_849_);
lean_dec_ref(v___y_848_);
return v_res_853_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_mkSimpleEqThm_doRealize_spec__2___redArg___lam__0(lean_object* v_k_854_, lean_object* v_b_855_, lean_object* v_c_856_, lean_object* v___y_857_, lean_object* v___y_858_, lean_object* v___y_859_, lean_object* v___y_860_){
_start:
{
lean_object* v___x_862_; 
lean_inc(v___y_860_);
lean_inc_ref(v___y_859_);
lean_inc(v___y_858_);
lean_inc_ref(v___y_857_);
v___x_862_ = lean_apply_7(v_k_854_, v_b_855_, v_c_856_, v___y_857_, v___y_858_, v___y_859_, v___y_860_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_862_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_862_);
lean_dec_ref(v___x_862_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_mkSimpleEqThm_doRealize_spec__2___redArg___lam__0___boxed(lean_object* v_k_863_, lean_object* v_b_864_, lean_object* v_c_865_, lean_object* v___y_866_, lean_object* v___y_867_, lean_object* v___y_868_, lean_object* v___y_869_, lean_object* v___y_870_){
_start:
{
lean_object* v_res_871_; 
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_mkSimpleEqThm_doRealize_spec__2___redArg___lam__0(v_k_863_, v_b_864_, v_c_865_, v___y_866_, v___y_867_, v___y_868_, v___y_869_);
v_res_871_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_871_, 0, _res.v0);
}
lean_dec(v___y_869_);
lean_dec_ref(v___y_868_);
lean_dec(v___y_867_);
lean_dec_ref(v___y_866_);
return v_res_871_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_mkSimpleEqThm_doRealize_spec__2___redArg(lean_object* v_e_872_, lean_object* v_k_873_, uint8_t v_cleanupAnnotations_874_, lean_object* v___y_875_, lean_object* v___y_876_, lean_object* v___y_877_, lean_object* v___y_878_){
_start:
{
lean_object* v___f_880_; uint8_t v___x_881_; uint8_t v___x_882_; lean_object* v___x_883_; lean_object* v___y_884_; uint8_t v___y_885_; 
v___f_880_ = lean_alloc_closure((void*)(l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_mkSimpleEqThm_doRealize_spec__2___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_880_, 0, v_k_873_);
v___x_881_ = 1;
v___x_882_ = 0;
v___x_883_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_box(0), v_e_872_, v___x_881_, v___x_882_, v___x_881_, v___x_882_, v___x_883_, v___f_880_, v_cleanupAnnotations_874_, v___y_875_, v___y_876_, v___y_877_, v___y_878_);
v___y_884_ = _res.v0;
v___y_885_ = _res.v1;
}
if (v___y_885_ == 0)
{
uint8_t v_tag_886_; 
v_tag_886_ = 0;
struct lean_results_1 _res = {v___y_884_, v_tag_886_};
return _res;
}
else
{
uint8_t v_tag_887_; 
v_tag_887_ = 1;
struct lean_results_1 _res = {v___y_884_, v_tag_887_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_mkSimpleEqThm_doRealize_spec__2___redArg___boxed(lean_object* v_e_888_, lean_object* v_k_889_, lean_object* v_cleanupAnnotations_890_, lean_object* v___y_891_, lean_object* v___y_892_, lean_object* v___y_893_, lean_object* v___y_894_, lean_object* v___y_895_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_896_; lean_object* v_res_897_; 
v_cleanupAnnotations_boxed_896_ = lean_unbox(v_cleanupAnnotations_890_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_mkSimpleEqThm_doRealize_spec__2___redArg(v_e_888_, v_k_889_, v_cleanupAnnotations_boxed_896_, v___y_891_, v___y_892_, v___y_893_, v___y_894_);
v_res_897_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_897_, 0, _res.v0);
}
lean_dec(v___y_894_);
lean_dec_ref(v___y_893_);
lean_dec(v___y_892_);
lean_dec_ref(v___y_891_);
return v_res_897_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_mkSimpleEqThm_doRealize_spec__2(lean_object* v_00_u03b1_898_, lean_object* v_e_899_, lean_object* v_k_900_, uint8_t v_cleanupAnnotations_901_, lean_object* v___y_902_, lean_object* v___y_903_, lean_object* v___y_904_, lean_object* v___y_905_){
_start:
{
return l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_mkSimpleEqThm_doRealize_spec__2___redArg(v_e_899_, v_k_900_, v_cleanupAnnotations_901_, v___y_902_, v___y_903_, v___y_904_, v___y_905_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_mkSimpleEqThm_doRealize_spec__2___boxed(lean_object* v_00_u03b1_909_, lean_object* v_e_910_, lean_object* v_k_911_, lean_object* v_cleanupAnnotations_912_, lean_object* v___y_913_, lean_object* v___y_914_, lean_object* v___y_915_, lean_object* v___y_916_, lean_object* v___y_917_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_918_; lean_object* v_res_919_; 
v_cleanupAnnotations_boxed_918_ = lean_unbox(v_cleanupAnnotations_912_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_mkSimpleEqThm_doRealize_spec__2(v_00_u03b1_909_, v_e_910_, v_k_911_, v_cleanupAnnotations_boxed_918_, v___y_913_, v___y_914_, v___y_915_, v___y_916_);
v_res_919_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_919_, 0, _res.v0);
}
lean_dec(v___y_916_);
lean_dec_ref(v___y_915_);
lean_dec(v___y_914_);
lean_dec_ref(v___y_913_);
return v_res_919_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_mkSimpleEqThm_doRealize_spec__0(lean_object* v_a_920_, lean_object* v_a_921_){
_start:
{
if (!lean_is_scalar(v_a_920_))
{
lean_object* v_head_923_; lean_object* v_tail_924_; lean_object* v___x_926_; uint8_t v_isShared_927_; uint8_t v_isSharedCheck_933_; 
v_head_923_ = lean_ctor_get(v_a_920_, 0);
v_tail_924_ = lean_ctor_get(v_a_920_, 1);
v_isSharedCheck_933_ = !lean_is_exclusive(v_a_920_);
if (v_isSharedCheck_933_ == 0)
{
v___x_926_ = v_a_920_;
v_isShared_927_ = v_isSharedCheck_933_;
goto v_resetjp_925_;
}
else
{
lean_inc(v_tail_924_);
lean_inc(v_head_923_);
lean_dec(v_a_920_);
v___x_926_ = lean_box(0);
v_isShared_927_ = v_isSharedCheck_933_;
goto v_resetjp_925_;
}
v_resetjp_925_:
{
lean_object* v___x_928_; lean_object* v___x_930_; 
v___x_928_ = l_Lean_mkLevelParam(v_head_923_);
if (v_isShared_927_ == 0)
{
lean_ctor_set(v___x_926_, 1, v_a_921_);
lean_ctor_set(v___x_926_, 0, v___x_928_);
v___x_930_ = v___x_926_;
goto v_reusejp_929_;
}
else
{
lean_object* v_reuseFailAlloc_932_; 
v_reuseFailAlloc_932_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_932_, 0, v___x_928_);
lean_ctor_set(v_reuseFailAlloc_932_, 1, v_a_921_);
v___x_930_ = v_reuseFailAlloc_932_;
goto v_reusejp_929_;
}
v_reusejp_929_:
{
v_a_920_ = v_tail_924_;
v_a_921_ = v___x_930_;
goto _start;
}
}
}
else
{
lean_object* v___x_922_; 
v___x_922_ = l_List_reverse___redArg(v_a_921_);
return v___x_922_;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Eqns_0__Lean_Meta_mkSimpleEqThm_doRealize___lam__0(lean_object* v_toConstantVal_934_, lean_object* v_name_935_, lean_object* v_xs_936_, lean_object* v_body_937_, lean_object* v___y_938_, lean_object* v___y_939_, lean_object* v___y_940_, lean_object* v___y_941_){
_start:
{
lean_object* v_name_943_; lean_object* v_levelParams_944_; lean_object* v___x_946_; uint8_t v_isShared_947_; uint8_t v_isSharedCheck_981_; 
v_name_943_ = lean_ctor_get(v_toConstantVal_934_, 0);
v_levelParams_944_ = lean_ctor_get(v_toConstantVal_934_, 1);
v_isSharedCheck_981_ = !lean_is_exclusive(v_toConstantVal_934_);
if (v_isSharedCheck_981_ == 0)
{
lean_object* v_unused_982_; 
v_unused_982_ = lean_ctor_get(v_toConstantVal_934_, 2);
lean_dec(v_unused_982_);
v___x_946_ = v_toConstantVal_934_;
v_isShared_947_ = v_isSharedCheck_981_;
goto v_resetjp_945_;
}
else
{
lean_inc(v_levelParams_944_);
lean_inc(v_name_943_);
lean_dec(v_toConstantVal_934_);
v___x_946_ = lean_box(0);
v_isShared_947_ = v_isSharedCheck_981_;
goto v_resetjp_945_;
}
v_resetjp_945_:
{
lean_object* v___x_948_; lean_object* v___x_949_; lean_object* v___x_950_; lean_object* v_lhs_951_; lean_object* v___y_952_; uint8_t v___y_953_; 
v___x_948_ = lean_box(0);
lean_inc(v_levelParams_944_);
v___x_949_ = l_List_mapTR_loop___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_mkSimpleEqThm_doRealize_spec__0(v_levelParams_944_, v___x_948_);
v___x_950_ = l_Lean_mkConst(v_name_943_, v___x_949_);
v_lhs_951_ = l_Lean_mkAppN(v___x_950_, v_xs_936_);
lean_inc_ref(v_lhs_951_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v_lhs_951_, v_body_937_, v___y_938_, v___y_939_, v___y_940_, v___y_941_);
v___y_952_ = _res.v0;
v___y_953_ = _res.v1;
}
if (v___y_953_ == 0)
{
uint8_t v___x_954_; uint8_t v___x_955_; uint8_t v___x_956_; lean_object* v___y_957_; uint8_t v___y_958_; 
v___x_954_ = 0;
v___x_955_ = 1;
v___x_956_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v_xs_936_, v___y_952_, v___x_954_, v___x_955_, v___x_955_, v___x_956_, v___y_938_, v___y_939_, v___y_940_, v___y_941_);
v___y_957_ = _res.v0;
v___y_958_ = _res.v1;
}
if (v___y_958_ == 0)
{
lean_object* v___y_959_; uint8_t v___y_960_; 
{
struct lean_results_1 _res = l_Lean_Meta_letToHave(v___y_957_, v___y_938_, v___y_939_, v___y_940_, v___y_941_);
v___y_959_ = _res.v0;
v___y_960_ = _res.v1;
}
if (v___y_960_ == 0)
{
lean_object* v___y_961_; uint8_t v___y_962_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEqRefl(v_lhs_951_, v___y_938_, v___y_939_, v___y_940_, v___y_941_);
v___y_961_ = _res.v0;
v___y_962_ = _res.v1;
}
if (v___y_962_ == 0)
{
lean_object* v___y_963_; uint8_t v___y_964_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_xs_936_, v___y_961_, v___x_954_, v___x_955_, v___x_954_, v___x_955_, v___x_956_, v___y_938_, v___y_939_, v___y_940_, v___y_941_);
v___y_963_ = _res.v0;
v___y_964_ = _res.v1;
}
if (v___y_964_ == 0)
{
lean_object* v___x_966_; 
lean_inc(v_name_935_);
if (v_isShared_947_ == 0)
{
lean_ctor_set(v___x_946_, 2, v___y_959_);
lean_ctor_set(v___x_946_, 0, v_name_935_);
v___x_966_ = v___x_946_;
goto v_reusejp_965_;
}
else
{
lean_object* v_reuseFailAlloc_975_; 
v_reuseFailAlloc_975_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_975_, 0, v_name_935_);
lean_ctor_set(v_reuseFailAlloc_975_, 1, v_levelParams_944_);
lean_ctor_set(v_reuseFailAlloc_975_, 2, v___y_959_);
v___x_966_ = v_reuseFailAlloc_975_;
goto v_reusejp_965_;
}
v_reusejp_965_:
{
lean_object* v___x_967_; lean_object* v___x_968_; lean_object* v___y_969_; uint8_t v___y_970_; lean_object* v___y_971_; uint8_t v___y_972_; 
lean_inc(v_name_935_);
v___x_967_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_967_, 0, v_name_935_);
lean_ctor_set(v___x_967_, 1, v___x_948_);
v___x_968_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_968_, 0, v___x_966_);
lean_ctor_set(v___x_968_, 1, v___y_963_);
lean_ctor_set(v___x_968_, 2, v___x_967_);
{
struct lean_results_1 _res = l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_mkSimpleEqThm_doRealize_spec__1___redArg(v___x_968_, v___y_941_);
v___y_969_ = _res.v0;
v___y_970_ = _res.v1;
}
{
struct lean_results_1 _res = l_Lean_addDecl(v___y_969_, v___x_954_, v___y_940_, v___y_941_);
v___y_971_ = _res.v0;
v___y_972_ = _res.v1;
}
if (v___y_972_ == 0)
{
lean_dec(v___y_971_);
return l_Lean_inferDefEqAttr(v_name_935_, v___y_938_, v___y_939_, v___y_940_, v___y_941_);
}
else
{
lean_dec(v_name_935_);
struct lean_results_1 _res = {v___y_971_, v___y_972_};
return _res;
}
}
}
else
{
uint8_t v_tag_976_; 
lean_dec(v___y_959_);
lean_del_object(v___x_946_);
lean_dec(v_levelParams_944_);
lean_dec(v_name_935_);
v_tag_976_ = 1;
struct lean_results_1 _res = {v___y_963_, v_tag_976_};
return _res;
}
}
else
{
uint8_t v_tag_977_; 
lean_dec(v___y_959_);
lean_del_object(v___x_946_);
lean_dec(v_levelParams_944_);
lean_dec(v_name_935_);
v_tag_977_ = 1;
struct lean_results_1 _res = {v___y_961_, v_tag_977_};
return _res;
}
}
else
{
uint8_t v_tag_978_; 
lean_dec_ref(v_lhs_951_);
lean_del_object(v___x_946_);
lean_dec(v_levelParams_944_);
lean_dec(v_name_935_);
v_tag_978_ = 1;
struct lean_results_1 _res = {v___y_959_, v_tag_978_};
return _res;
}
}
else
{
uint8_t v_tag_979_; 
lean_dec_ref(v_lhs_951_);
lean_del_object(v___x_946_);
lean_dec(v_levelParams_944_);
lean_dec(v_name_935_);
v_tag_979_ = 1;
struct lean_results_1 _res = {v___y_957_, v_tag_979_};
return _res;
}
}
else
{
uint8_t v_tag_980_; 
lean_dec_ref(v_lhs_951_);
lean_del_object(v___x_946_);
lean_dec(v_levelParams_944_);
lean_dec(v_name_935_);
v_tag_980_ = 1;
struct lean_results_1 _res = {v___y_952_, v_tag_980_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_mkSimpleEqThm_doRealize___lam__0___boxed(lean_object* v_toConstantVal_983_, lean_object* v_name_984_, lean_object* v_xs_985_, lean_object* v_body_986_, lean_object* v___y_987_, lean_object* v___y_988_, lean_object* v___y_989_, lean_object* v___y_990_, lean_object* v___y_991_){
_start:
{
lean_object* v_res_992_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Eqns_0__Lean_Meta_mkSimpleEqThm_doRealize___lam__0(v_toConstantVal_983_, v_name_984_, v_xs_985_, v_body_986_, v___y_987_, v___y_988_, v___y_989_, v___y_990_);
v_res_992_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_992_, 0, _res.v0);
}
lean_dec(v___y_990_);
lean_dec_ref(v___y_989_);
lean_dec(v___y_988_);
lean_dec_ref(v___y_987_);
lean_dec_ref(v_xs_985_);
return v_res_992_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Eqns_0__Lean_Meta_mkSimpleEqThm_doRealize(lean_object* v_name_993_, lean_object* v_info_994_, lean_object* v_a_995_, lean_object* v_a_996_, lean_object* v_a_997_, lean_object* v_a_998_){
_start:
{
lean_object* v_toConstantVal_1000_; lean_object* v_value_1001_; lean_object* v___f_1002_; uint8_t v___x_1003_; 
v_toConstantVal_1000_ = lean_ctor_get(v_info_994_, 0);
lean_inc_ref(v_toConstantVal_1000_);
v_value_1001_ = lean_ctor_get(v_info_994_, 1);
lean_inc_ref(v_value_1001_);
lean_dec_ref(v_info_994_);
v___f_1002_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Eqns_0__Lean_Meta_mkSimpleEqThm_doRealize___lam__0___boxed), 9, 2);
lean_closure_set(v___f_1002_, 0, v_toConstantVal_1000_);
lean_closure_set(v___f_1002_, 1, v_name_993_);
v___x_1003_ = 1;
return l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_mkSimpleEqThm_doRealize_spec__2___redArg(v_value_1001_, v___f_1002_, v___x_1003_, v_a_995_, v_a_996_, v_a_997_, v_a_998_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_mkSimpleEqThm_doRealize___boxed(lean_object* v_name_1006_, lean_object* v_info_1007_, lean_object* v_a_1008_, lean_object* v_a_1009_, lean_object* v_a_1010_, lean_object* v_a_1011_, lean_object* v_a_1012_){
_start:
{
lean_object* v_res_1013_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Eqns_0__Lean_Meta_mkSimpleEqThm_doRealize(v_name_1006_, v_info_1007_, v_a_1008_, v_a_1009_, v_a_1010_, v_a_1011_);
v_res_1013_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1013_, 0, _res.v0);
}
lean_dec(v_a_1011_);
lean_dec_ref(v_a_1010_);
lean_dec(v_a_1009_);
lean_dec_ref(v_a_1008_);
return v_res_1013_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkSimpleEqThm(lean_object* v_declName_1014_, lean_object* v_name_1015_, lean_object* v_a_1016_, lean_object* v_a_1017_, lean_object* v_a_1018_, lean_object* v_a_1019_){
_start:
{
lean_object* v___x_1024_; lean_object* v_env_1025_; uint8_t v___x_1026_; lean_object* v___x_1027_; 
v___x_1024_ = lean_st_ref_get(v_a_1019_);
v_env_1025_ = lean_ctor_get(v___x_1024_, 0);
lean_inc_ref(v_env_1025_);
lean_dec(v___x_1024_);
v___x_1026_ = 0;
v___x_1027_ = l_Lean_Environment_find_x3f(v_env_1025_, v_declName_1014_, v___x_1026_);
lean_dec_ref(v_env_1025_);
if (lean_obj_tag(v___x_1027_) == 1)
{
lean_object* v_val_1028_; lean_object* v___x_1030_; uint8_t v_isShared_1031_; uint8_t v_isSharedCheck_1042_; 
v_val_1028_ = lean_ctor_get(v___x_1027_, 0);
v_isSharedCheck_1042_ = !lean_is_exclusive(v___x_1027_);
if (v_isSharedCheck_1042_ == 0)
{
v___x_1030_ = v___x_1027_;
v_isShared_1031_ = v_isSharedCheck_1042_;
goto v_resetjp_1029_;
}
else
{
lean_inc(v_val_1028_);
lean_dec(v___x_1027_);
v___x_1030_ = lean_box(0);
v_isShared_1031_ = v_isSharedCheck_1042_;
goto v_resetjp_1029_;
}
v_resetjp_1029_:
{
if (lean_obj_tag(v_val_1028_) == 1)
{
lean_object* v_val_1032_; lean_object* v___x_1033_; lean_object* v___x_1034_; lean_object* v___y_1035_; uint8_t v___y_1036_; 
v_val_1032_ = lean_ctor_get(v_val_1028_, 0);
lean_inc_ref(v_val_1032_);
lean_dec_ref_known(v_val_1028_, 1);
lean_inc_n(v_name_1015_, 2);
v___x_1033_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Eqns_0__Lean_Meta_mkSimpleEqThm_doRealize___boxed), 7, 2);
lean_closure_set(v___x_1033_, 0, v_name_1015_);
lean_closure_set(v___x_1033_, 1, v_val_1032_);
lean_inc(v_declName_1014_);
v___x_1034_ = lean_alloc_closure((void*)(l_Lean_Meta_withEqnOptions___boxed), 8, 3);
lean_closure_set(v___x_1034_, 0, lean_box(0));
lean_closure_set(v___x_1034_, 1, v_declName_1014_);
lean_closure_set(v___x_1034_, 2, v___x_1033_);
{
struct lean_results_1 _res = l_Lean_Meta_realizeConst(v_declName_1014_, v_name_1015_, v___x_1034_, v_a_1016_, v_a_1017_, v_a_1018_, v_a_1019_);
v___y_1035_ = _res.v0;
v___y_1036_ = _res.v1;
}
if (v___y_1036_ == 0)
{
lean_object* v___x_1038_; 
lean_dec(v___y_1035_);
if (v_isShared_1031_ == 0)
{
lean_ctor_set(v___x_1030_, 0, v_name_1015_);
v___x_1038_ = v___x_1030_;
goto v_reusejp_1037_;
}
else
{
lean_object* v_reuseFailAlloc_1040_; 
v_reuseFailAlloc_1040_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1040_, 0, v_name_1015_);
v___x_1038_ = v_reuseFailAlloc_1040_;
goto v_reusejp_1037_;
}
v_reusejp_1037_:
{
uint8_t v_tag_1039_; 
v_tag_1039_ = 0;
struct lean_results_1 _res = {v___x_1038_, v_tag_1039_};
return _res;
}
}
else
{
uint8_t v_tag_1041_; 
lean_del_object(v___x_1030_);
lean_dec(v_name_1015_);
v_tag_1041_ = 1;
struct lean_results_1 _res = {v___y_1035_, v_tag_1041_};
return _res;
}
}
else
{
lean_del_object(v___x_1030_);
lean_dec(v_val_1028_);
lean_dec(v_name_1015_);
lean_dec(v_declName_1014_);
goto v___jp_1021_;
}
}
}
else
{
lean_dec(v___x_1027_);
lean_dec(v_name_1015_);
lean_dec(v_declName_1014_);
goto v___jp_1021_;
}
v___jp_1021_:
{
lean_object* v___x_1022_; uint8_t v_tag_1023_; 
v___x_1022_ = lean_box(0);
v_tag_1023_ = 0;
struct lean_results_1 _res = {v___x_1022_, v_tag_1023_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkSimpleEqThm___boxed(lean_object* v_declName_1043_, lean_object* v_name_1044_, lean_object* v_a_1045_, lean_object* v_a_1046_, lean_object* v_a_1047_, lean_object* v_a_1048_, lean_object* v_a_1049_){
_start:
{
lean_object* v_res_1050_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkSimpleEqThm(v_declName_1043_, v_name_1044_, v_a_1045_, v_a_1046_, v_a_1047_, v_a_1048_);
v_res_1050_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1050_, 0, _res.v0);
}
lean_dec(v_a_1048_);
lean_dec_ref(v_a_1047_);
lean_dec(v_a_1046_);
lean_dec_ref(v_a_1045_);
return v_res_1050_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_isEqnThm_x3f_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_1051_, lean_object* v_vals_1052_, lean_object* v_k_1053_, lean_object* v_miss_1054_, size_t v_i_1055_){
_start:
{
size_t v___x_1056_; uint8_t v___x_1057_; 
v___x_1056_ = lean_array_size(v_keys_1051_);
v___x_1057_ = lean_usize_dec_lt(v_i_1055_, v___x_1056_);
if (v___x_1057_ == 0)
{
lean_inc(v_miss_1054_);
return v_miss_1054_;
}
else
{
lean_object* v_key_1058_; uint8_t v___x_1059_; 
v_key_1058_ = lean_array_uget_borrowed(v_keys_1051_, v_i_1055_);
v___x_1059_ = lean_name_eq(v_k_1053_, v_key_1058_);
if (v___x_1059_ == 0)
{
size_t v___x_1060_; size_t v___x_1061_; 
v___x_1060_ = ((size_t)1ULL);
v___x_1061_ = lean_usize_add(v_i_1055_, v___x_1060_);
v_i_1055_ = v___x_1061_;
goto _start;
}
else
{
lean_object* v___x_1063_; lean_object* v___x_1064_; 
v___x_1063_ = lean_array_uget_borrowed(v_vals_1052_, v_i_1055_);
lean_inc(v___x_1063_);
v___x_1064_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1064_, 0, v___x_1063_);
return v___x_1064_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_isEqnThm_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_1065_, lean_object* v_vals_1066_, lean_object* v_k_1067_, lean_object* v_miss_1068_, lean_object* v_i_1069_){
_start:
{
size_t v_i_boxed_1070_; lean_object* v_res_1071_; 
v_i_boxed_1070_ = lean_unbox_usize(v_i_1069_);
lean_dec(v_i_1069_);
v_res_1071_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_isEqnThm_x3f_spec__0_spec__0_spec__1___redArg(v_keys_1065_, v_vals_1066_, v_k_1067_, v_miss_1068_, v_i_boxed_1070_);
lean_dec(v_miss_1068_);
lean_dec(v_k_1067_);
lean_dec_ref(v_vals_1066_);
lean_dec_ref(v_keys_1065_);
return v_res_1071_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_isEqnThm_x3f_spec__0_spec__0___redArg(lean_object* v_x_1072_, size_t v_x_1073_, lean_object* v_x_1074_){
_start:
{
if (lean_ptr_tag(v_x_1072_) == 0)
{
lean_object* v_es_1075_; lean_object* v___x_1076_; size_t v___x_1077_; size_t v___x_1078_; lean_object* v_j_1079_; lean_object* v___x_1080_; 
v_es_1075_ = lean_ctor_get(v_x_1072_, 0);
v___x_1076_ = lean_box(2);
v___x_1077_ = ((size_t)31ULL);
v___x_1078_ = lean_usize_land(v_x_1073_, v___x_1077_);
v_j_1079_ = lean_usize_to_nat(v___x_1078_);
v___x_1080_ = lean_array_get_borrowed(v___x_1076_, v_es_1075_, v_j_1079_);
lean_dec(v_j_1079_);
switch(lean_obj_tag(v___x_1080_))
{
case 0:
{
lean_object* v_key_1081_; lean_object* v_val_1082_; uint8_t v___x_1083_; 
v_key_1081_ = lean_ctor_get(v___x_1080_, 0);
v_val_1082_ = lean_ctor_get(v___x_1080_, 1);
v___x_1083_ = lean_name_eq(v_x_1074_, v_key_1081_);
if (v___x_1083_ == 0)
{
lean_object* v___x_1084_; 
v___x_1084_ = lean_box(0);
return v___x_1084_;
}
else
{
lean_object* v___x_1085_; 
lean_inc(v_val_1082_);
v___x_1085_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1085_, 0, v_val_1082_);
return v___x_1085_;
}
}
case 1:
{
lean_object* v_node_1086_; size_t v___x_1087_; size_t v___x_1088_; 
v_node_1086_ = lean_ctor_get(v___x_1080_, 0);
v___x_1087_ = ((size_t)5ULL);
v___x_1088_ = lean_usize_shift_right(v_x_1073_, v___x_1087_);
v_x_1072_ = v_node_1086_;
v_x_1073_ = v___x_1088_;
goto _start;
}
case 2:
{
lean_object* v___x_1090_; 
v___x_1090_ = lean_box(0);
return v___x_1090_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_1091_; lean_object* v_vs_1092_; lean_object* v___x_1093_; size_t v_i_1094_; lean_object* v___x_1095_; 
v_ks_1091_ = lean_ctor_get(v_x_1072_, 0);
v_vs_1092_ = lean_ctor_get(v_x_1072_, 1);
v___x_1093_ = lean_box(0);
v_i_1094_ = ((size_t)0ULL);
v___x_1095_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_isEqnThm_x3f_spec__0_spec__0_spec__1___redArg(v_ks_1091_, v_vs_1092_, v_x_1074_, v___x_1093_, v_i_1094_);
return v___x_1095_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_isEqnThm_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_x_1096_, lean_object* v_x_1097_, lean_object* v_x_1098_){
_start:
{
size_t v_x_258__boxed_1099_; lean_object* v_res_1100_; 
v_x_258__boxed_1099_ = lean_unbox_usize(v_x_1097_);
lean_dec(v_x_1097_);
v_res_1100_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_isEqnThm_x3f_spec__0_spec__0___redArg(v_x_1096_, v_x_258__boxed_1099_, v_x_1098_);
lean_dec(v_x_1098_);
lean_dec_ref(v_x_1096_);
return v_res_1100_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_isEqnThm_x3f_spec__0___redArg(lean_object* v_x_1101_, lean_object* v_x_1102_){
_start:
{
uint64_t v___y_1104_; 
if (lean_obj_tag(v_x_1102_) == 0)
{
uint64_t v___x_1107_; 
v___x_1107_ = 1723ULL;
v___y_1104_ = v___x_1107_;
goto v___jp_1103_;
}
else
{
uint64_t v_hash_1108_; 
v_hash_1108_ = lean_ctor_get_uint64(v_x_1102_, sizeof(void*)*2);
v___y_1104_ = v_hash_1108_;
goto v___jp_1103_;
}
v___jp_1103_:
{
size_t v___x_1105_; lean_object* v___x_1106_; 
v___x_1105_ = lean_uint64_to_usize(v___y_1104_);
v___x_1106_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_isEqnThm_x3f_spec__0_spec__0___redArg(v_x_1101_, v___x_1105_, v_x_1102_);
return v___x_1106_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_isEqnThm_x3f_spec__0___redArg___boxed(lean_object* v_x_1109_, lean_object* v_x_1110_){
_start:
{
lean_object* v_res_1111_; 
v_res_1111_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_isEqnThm_x3f_spec__0___redArg(v_x_1109_, v_x_1110_);
lean_dec(v_x_1110_);
lean_dec_ref(v_x_1109_);
return v_res_1111_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_isEqnThm_x3f___redArg(lean_object* v_thmName_1112_, lean_object* v_a_1113_){
_start:
{
lean_object* v___x_1115_; lean_object* v___x_1116_; lean_object* v_env_1117_; lean_object* v___x_1118_; lean_object* v_asyncMode_1119_; lean_object* v___x_1120_; uint8_t v___x_1121_; lean_object* v___x_1122_; lean_object* v___x_1123_; uint8_t v_tag_1124_; 
v___x_1115_ = l_Lean_Meta_instInhabitedEqnsExtState_default;
v___x_1116_ = lean_st_ref_get(v_a_1113_);
v_env_1117_ = lean_ctor_get(v___x_1116_, 0);
lean_inc_ref(v_env_1117_);
lean_dec(v___x_1116_);
v___x_1118_ = l_Lean_Meta_eqnsExt;
v_asyncMode_1119_ = lean_ctor_get(v___x_1118_, 2);
v___x_1120_ = lean_box(0);
v___x_1121_ = 0;
v___x_1122_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1115_, v___x_1118_, v_env_1117_, v_asyncMode_1119_, v___x_1120_, v___x_1121_);
lean_dec_ref(v_env_1117_);
v___x_1123_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_isEqnThm_x3f_spec__0___redArg(v___x_1122_, v_thmName_1112_);
lean_dec(v___x_1122_);
v_tag_1124_ = 0;
struct lean_results_1 _res = {v___x_1123_, v_tag_1124_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isEqnThm_x3f___redArg___boxed(lean_object* v_thmName_1125_, lean_object* v_a_1126_, lean_object* v_a_1127_){
_start:
{
lean_object* v_res_1128_; 
{
struct lean_results_1 _res = l_Lean_Meta_isEqnThm_x3f___redArg(v_thmName_1125_, v_a_1126_);
v_res_1128_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1128_, 0, _res.v0);
}
lean_dec(v_a_1126_);
lean_dec(v_thmName_1125_);
return v_res_1128_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_isEqnThm_x3f(lean_object* v_thmName_1129_, lean_object* v_a_1130_, lean_object* v_a_1131_){
_start:
{
return l_Lean_Meta_isEqnThm_x3f___redArg(v_thmName_1129_, v_a_1131_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isEqnThm_x3f___boxed(lean_object* v_thmName_1135_, lean_object* v_a_1136_, lean_object* v_a_1137_, lean_object* v_a_1138_){
_start:
{
lean_object* v_res_1139_; 
{
struct lean_results_1 _res = l_Lean_Meta_isEqnThm_x3f(v_thmName_1135_, v_a_1136_, v_a_1137_);
v_res_1139_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1139_, 0, _res.v0);
}
lean_dec(v_a_1137_);
lean_dec_ref(v_a_1136_);
lean_dec(v_thmName_1135_);
return v_res_1139_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_isEqnThm_x3f_spec__0(lean_object* v_00_u03b2_1140_, lean_object* v_x_1141_, lean_object* v_x_1142_){
_start:
{
lean_object* v___x_1143_; 
v___x_1143_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_isEqnThm_x3f_spec__0___redArg(v_x_1141_, v_x_1142_);
return v___x_1143_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_isEqnThm_x3f_spec__0___boxed(lean_object* v_00_u03b2_1144_, lean_object* v_x_1145_, lean_object* v_x_1146_){
_start:
{
lean_object* v_res_1147_; 
v_res_1147_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_isEqnThm_x3f_spec__0(v_00_u03b2_1144_, v_x_1145_, v_x_1146_);
lean_dec(v_x_1146_);
lean_dec_ref(v_x_1145_);
return v_res_1147_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_isEqnThm_x3f_spec__0_spec__0(lean_object* v_00_u03b2_1148_, lean_object* v_x_1149_, size_t v_x_1150_, lean_object* v_x_1151_){
_start:
{
lean_object* v___x_1152_; 
v___x_1152_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_isEqnThm_x3f_spec__0_spec__0___redArg(v_x_1149_, v_x_1150_, v_x_1151_);
return v___x_1152_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_isEqnThm_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1153_, lean_object* v_x_1154_, lean_object* v_x_1155_, lean_object* v_x_1156_){
_start:
{
size_t v_x_358__boxed_1157_; lean_object* v_res_1158_; 
v_x_358__boxed_1157_ = lean_unbox_usize(v_x_1155_);
lean_dec(v_x_1155_);
v_res_1158_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_isEqnThm_x3f_spec__0_spec__0(v_00_u03b2_1153_, v_x_1154_, v_x_358__boxed_1157_, v_x_1156_);
lean_dec(v_x_1156_);
lean_dec_ref(v_x_1154_);
return v_res_1158_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_isEqnThm_x3f_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1159_, lean_object* v_keys_1160_, lean_object* v_vals_1161_, lean_object* v_heq_1162_, lean_object* v_k_1163_, lean_object* v_miss_1164_, size_t v_i_1165_){
_start:
{
lean_object* v___x_1166_; 
v___x_1166_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_isEqnThm_x3f_spec__0_spec__0_spec__1___redArg(v_keys_1160_, v_vals_1161_, v_k_1163_, v_miss_1164_, v_i_1165_);
return v___x_1166_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_isEqnThm_x3f_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1167_, lean_object* v_keys_1168_, lean_object* v_vals_1169_, lean_object* v_heq_1170_, lean_object* v_k_1171_, lean_object* v_miss_1172_, lean_object* v_i_1173_){
_start:
{
size_t v_i_boxed_1174_; lean_object* v_res_1175_; 
v_i_boxed_1174_ = lean_unbox_usize(v_i_1173_);
lean_dec(v_i_1173_);
v_res_1175_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_isEqnThm_x3f_spec__0_spec__0_spec__1(v_00_u03b2_1167_, v_keys_1168_, v_vals_1169_, v_heq_1170_, v_k_1171_, v_miss_1172_, v_i_boxed_1174_);
lean_dec(v_miss_1172_);
lean_dec(v_k_1171_);
lean_dec_ref(v_vals_1169_);
lean_dec_ref(v_keys_1168_);
return v_res_1175_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_isEqnThm_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_1176_, lean_object* v_k_1177_, uint8_t v_miss_1178_, size_t v_i_1179_){
_start:
{
size_t v___x_1180_; uint8_t v___x_1181_; 
v___x_1180_ = lean_array_size(v_keys_1176_);
v___x_1181_ = lean_usize_dec_lt(v_i_1179_, v___x_1180_);
if (v___x_1181_ == 0)
{
return v_miss_1178_;
}
else
{
lean_object* v_key_1182_; uint8_t v___x_1183_; 
v_key_1182_ = lean_array_uget_borrowed(v_keys_1176_, v_i_1179_);
v___x_1183_ = lean_name_eq(v_k_1177_, v_key_1182_);
if (v___x_1183_ == 0)
{
size_t v___x_1184_; size_t v___x_1185_; 
v___x_1184_ = ((size_t)1ULL);
v___x_1185_ = lean_usize_add(v_i_1179_, v___x_1184_);
v_i_1179_ = v___x_1185_;
goto _start;
}
else
{
return v___x_1183_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_isEqnThm_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_1187_, lean_object* v_k_1188_, lean_object* v_miss_1189_, lean_object* v_i_1190_){
_start:
{
uint8_t v_miss_boxed_1191_; size_t v_i_boxed_1192_; uint8_t v_res_1193_; lean_object* v_r_1194_; 
v_miss_boxed_1191_ = lean_unbox(v_miss_1189_);
v_i_boxed_1192_ = lean_unbox_usize(v_i_1190_);
lean_dec(v_i_1190_);
v_res_1193_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_isEqnThm_spec__0_spec__0_spec__1___redArg(v_keys_1187_, v_k_1188_, v_miss_boxed_1191_, v_i_boxed_1192_);
lean_dec(v_k_1188_);
lean_dec_ref(v_keys_1187_);
v_r_1194_ = lean_box(v_res_1193_);
return v_r_1194_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_isEqnThm_spec__0_spec__0___redArg(lean_object* v_x_1195_, size_t v_x_1196_, lean_object* v_x_1197_){
_start:
{
if (lean_ptr_tag(v_x_1195_) == 0)
{
lean_object* v_es_1198_; lean_object* v___x_1199_; size_t v___x_1200_; size_t v___x_1201_; lean_object* v_j_1202_; lean_object* v___x_1203_; 
v_es_1198_ = lean_ctor_get(v_x_1195_, 0);
v___x_1199_ = lean_box(2);
v___x_1200_ = ((size_t)31ULL);
v___x_1201_ = lean_usize_land(v_x_1196_, v___x_1200_);
v_j_1202_ = lean_usize_to_nat(v___x_1201_);
v___x_1203_ = lean_array_get_borrowed(v___x_1199_, v_es_1198_, v_j_1202_);
lean_dec(v_j_1202_);
switch(lean_obj_tag(v___x_1203_))
{
case 0:
{
lean_object* v_key_1204_; uint8_t v___x_1205_; 
v_key_1204_ = lean_ctor_get(v___x_1203_, 0);
v___x_1205_ = lean_name_eq(v_x_1197_, v_key_1204_);
return v___x_1205_;
}
case 1:
{
lean_object* v_node_1206_; size_t v___x_1207_; size_t v___x_1208_; 
v_node_1206_ = lean_ctor_get(v___x_1203_, 0);
v___x_1207_ = ((size_t)5ULL);
v___x_1208_ = lean_usize_shift_right(v_x_1196_, v___x_1207_);
v_x_1195_ = v_node_1206_;
v_x_1196_ = v___x_1208_;
goto _start;
}
case 2:
{
uint8_t v___x_1210_; 
v___x_1210_ = 0;
return v___x_1210_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_1211_; uint8_t v___x_1212_; size_t v_i_1213_; uint8_t v___x_1214_; 
v_ks_1211_ = lean_ctor_get(v_x_1195_, 0);
v___x_1212_ = 0;
v_i_1213_ = ((size_t)0ULL);
v___x_1214_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_isEqnThm_spec__0_spec__0_spec__1___redArg(v_ks_1211_, v_x_1197_, v___x_1212_, v_i_1213_);
return v___x_1214_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_isEqnThm_spec__0_spec__0___redArg___boxed(lean_object* v_x_1215_, lean_object* v_x_1216_, lean_object* v_x_1217_){
_start:
{
size_t v_x_253__boxed_1218_; uint8_t v_res_1219_; lean_object* v_r_1220_; 
v_x_253__boxed_1218_ = lean_unbox_usize(v_x_1216_);
lean_dec(v_x_1216_);
v_res_1219_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_isEqnThm_spec__0_spec__0___redArg(v_x_1215_, v_x_253__boxed_1218_, v_x_1217_);
lean_dec(v_x_1217_);
lean_dec_ref(v_x_1215_);
v_r_1220_ = lean_box(v_res_1219_);
return v_r_1220_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Meta_isEqnThm_spec__0___redArg(lean_object* v_x_1221_, lean_object* v_x_1222_){
_start:
{
uint64_t v___y_1224_; 
if (lean_obj_tag(v_x_1222_) == 0)
{
uint64_t v___x_1227_; 
v___x_1227_ = 1723ULL;
v___y_1224_ = v___x_1227_;
goto v___jp_1223_;
}
else
{
uint64_t v_hash_1228_; 
v_hash_1228_ = lean_ctor_get_uint64(v_x_1222_, sizeof(void*)*2);
v___y_1224_ = v_hash_1228_;
goto v___jp_1223_;
}
v___jp_1223_:
{
size_t v___x_1225_; uint8_t v___x_1226_; 
v___x_1225_ = lean_uint64_to_usize(v___y_1224_);
v___x_1226_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_isEqnThm_spec__0_spec__0___redArg(v_x_1221_, v___x_1225_, v_x_1222_);
return v___x_1226_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Meta_isEqnThm_spec__0___redArg___boxed(lean_object* v_x_1229_, lean_object* v_x_1230_){
_start:
{
uint8_t v_res_1231_; lean_object* v_r_1232_; 
v_res_1231_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_isEqnThm_spec__0___redArg(v_x_1229_, v_x_1230_);
lean_dec(v_x_1230_);
lean_dec_ref(v_x_1229_);
v_r_1232_ = lean_box(v_res_1231_);
return v_r_1232_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_isEqnThm___redArg(lean_object* v_thmName_1233_, lean_object* v_a_1234_){
_start:
{
lean_object* v___x_1236_; lean_object* v___x_1237_; lean_object* v_env_1238_; lean_object* v___x_1239_; lean_object* v_asyncMode_1240_; lean_object* v___x_1241_; uint8_t v___x_1242_; lean_object* v___x_1243_; uint8_t v___x_1244_; uint8_t v_tag_1245_; lean_object* v___x_1246_; 
v___x_1236_ = l_Lean_Meta_instInhabitedEqnsExtState_default;
v___x_1237_ = lean_st_ref_get(v_a_1234_);
v_env_1238_ = lean_ctor_get(v___x_1237_, 0);
lean_inc_ref(v_env_1238_);
lean_dec(v___x_1237_);
v___x_1239_ = l_Lean_Meta_eqnsExt;
v_asyncMode_1240_ = lean_ctor_get(v___x_1239_, 2);
v___x_1241_ = lean_box(0);
v___x_1242_ = 0;
v___x_1243_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1236_, v___x_1239_, v_env_1238_, v_asyncMode_1240_, v___x_1241_, v___x_1242_);
lean_dec_ref(v_env_1238_);
v___x_1244_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_isEqnThm_spec__0___redArg(v___x_1243_, v_thmName_1233_);
lean_dec(v___x_1243_);
v_tag_1245_ = 0;
v___x_1246_ = lean_box(v___x_1244_);
struct lean_results_1 _res = {v___x_1246_, v_tag_1245_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isEqnThm___redArg___boxed(lean_object* v_thmName_1247_, lean_object* v_a_1248_, lean_object* v_a_1249_){
_start:
{
lean_object* v_res_1250_; 
{
struct lean_results_1 _res = l_Lean_Meta_isEqnThm___redArg(v_thmName_1247_, v_a_1248_);
v_res_1250_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1250_, 0, _res.v0);
}
lean_dec(v_a_1248_);
lean_dec(v_thmName_1247_);
return v_res_1250_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_isEqnThm(lean_object* v_thmName_1251_, lean_object* v_a_1252_, lean_object* v_a_1253_){
_start:
{
return l_Lean_Meta_isEqnThm___redArg(v_thmName_1251_, v_a_1253_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isEqnThm___boxed(lean_object* v_thmName_1257_, lean_object* v_a_1258_, lean_object* v_a_1259_, lean_object* v_a_1260_){
_start:
{
lean_object* v_res_1261_; 
{
struct lean_results_1 _res = l_Lean_Meta_isEqnThm(v_thmName_1257_, v_a_1258_, v_a_1259_);
v_res_1261_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1261_, 0, _res.v0);
}
lean_dec(v_a_1259_);
lean_dec_ref(v_a_1258_);
lean_dec(v_thmName_1257_);
return v_res_1261_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Meta_isEqnThm_spec__0(lean_object* v_00_u03b2_1262_, lean_object* v_x_1263_, lean_object* v_x_1264_){
_start:
{
uint8_t v___x_1265_; 
v___x_1265_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_isEqnThm_spec__0___redArg(v_x_1263_, v_x_1264_);
return v___x_1265_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Meta_isEqnThm_spec__0___boxed(lean_object* v_00_u03b2_1266_, lean_object* v_x_1267_, lean_object* v_x_1268_){
_start:
{
uint8_t v_res_1269_; lean_object* v_r_1270_; 
v_res_1269_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_isEqnThm_spec__0(v_00_u03b2_1266_, v_x_1267_, v_x_1268_);
lean_dec(v_x_1268_);
lean_dec_ref(v_x_1267_);
v_r_1270_ = lean_box(v_res_1269_);
return v_r_1270_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_isEqnThm_spec__0_spec__0(lean_object* v_00_u03b2_1271_, lean_object* v_x_1272_, size_t v_x_1273_, lean_object* v_x_1274_){
_start:
{
uint8_t v___x_1275_; 
v___x_1275_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_isEqnThm_spec__0_spec__0___redArg(v_x_1272_, v_x_1273_, v_x_1274_);
return v___x_1275_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_isEqnThm_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1276_, lean_object* v_x_1277_, lean_object* v_x_1278_, lean_object* v_x_1279_){
_start:
{
size_t v_x_349__boxed_1280_; uint8_t v_res_1281_; lean_object* v_r_1282_; 
v_x_349__boxed_1280_ = lean_unbox_usize(v_x_1278_);
lean_dec(v_x_1278_);
v_res_1281_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_isEqnThm_spec__0_spec__0(v_00_u03b2_1276_, v_x_1277_, v_x_349__boxed_1280_, v_x_1279_);
lean_dec(v_x_1279_);
lean_dec_ref(v_x_1277_);
v_r_1282_ = lean_box(v_res_1281_);
return v_r_1282_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_isEqnThm_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1283_, lean_object* v_keys_1284_, lean_object* v_vals_1285_, lean_object* v_heq_1286_, lean_object* v_k_1287_, uint8_t v_miss_1288_, size_t v_i_1289_){
_start:
{
uint8_t v___x_1290_; 
v___x_1290_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_isEqnThm_spec__0_spec__0_spec__1___redArg(v_keys_1284_, v_k_1287_, v_miss_1288_, v_i_1289_);
return v___x_1290_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_isEqnThm_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1291_, lean_object* v_keys_1292_, lean_object* v_vals_1293_, lean_object* v_heq_1294_, lean_object* v_k_1295_, lean_object* v_miss_1296_, lean_object* v_i_1297_){
_start:
{
uint8_t v_miss_boxed_1298_; size_t v_i_boxed_1299_; uint8_t v_res_1300_; lean_object* v_r_1301_; 
v_miss_boxed_1298_ = lean_unbox(v_miss_1296_);
v_i_boxed_1299_ = lean_unbox_usize(v_i_1297_);
lean_dec(v_i_1297_);
v_res_1300_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_isEqnThm_spec__0_spec__0_spec__1(v_00_u03b2_1291_, v_keys_1292_, v_vals_1293_, v_heq_1294_, v_k_1295_, v_miss_boxed_1298_, v_i_boxed_1299_);
lean_dec(v_k_1295_);
lean_dec_ref(v_vals_1293_);
lean_dec_ref(v_keys_1292_);
v_r_1301_ = lean_box(v_res_1300_);
return v_r_1301_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__1(lean_object* v_x1_1302_, lean_object* v_msg_1303_){
_start:
{
lean_object* v___x_1304_; 
v___x_1304_ = lean_panic_fn_borrowed(v_x1_1302_, v_msg_1303_);
return v___x_1304_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__1___boxed(lean_object* v_x1_1305_, lean_object* v_msg_1306_){
_start:
{
lean_object* v_res_1307_; 
v_res_1307_ = l_panic___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__1(v_x1_1305_, v_msg_1306_);
lean_dec_ref(v_x1_1305_);
return v_res_1307_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__0_spec__0_spec__2_spec__4___redArg(lean_object* v_x_1308_, lean_object* v_x_1309_, lean_object* v_x_1310_, lean_object* v_x_1311_){
_start:
{
lean_object* v_ks_1312_; lean_object* v_vs_1313_; lean_object* v___x_1315_; uint8_t v_isShared_1316_; uint8_t v_isSharedCheck_1337_; 
v_ks_1312_ = lean_ctor_get(v_x_1308_, 0);
v_vs_1313_ = lean_ctor_get(v_x_1308_, 1);
v_isSharedCheck_1337_ = !lean_is_exclusive(v_x_1308_);
if (v_isSharedCheck_1337_ == 0)
{
v___x_1315_ = v_x_1308_;
v_isShared_1316_ = v_isSharedCheck_1337_;
goto v_resetjp_1314_;
}
else
{
lean_inc(v_vs_1313_);
lean_inc(v_ks_1312_);
lean_dec(v_x_1308_);
v___x_1315_ = lean_box(0);
v_isShared_1316_ = v_isSharedCheck_1337_;
goto v_resetjp_1314_;
}
v_resetjp_1314_:
{
lean_object* v___x_1317_; uint8_t v___x_1318_; 
v___x_1317_ = lean_array_get_size(v_ks_1312_);
v___x_1318_ = lean_nat_dec_lt(v_x_1309_, v___x_1317_);
if (v___x_1318_ == 0)
{
lean_object* v___x_1319_; lean_object* v___x_1320_; lean_object* v___x_1322_; 
lean_dec(v_x_1309_);
v___x_1319_ = lean_array_push(v_ks_1312_, v_x_1310_);
v___x_1320_ = lean_array_push(v_vs_1313_, v_x_1311_);
if (v_isShared_1316_ == 0)
{
lean_ctor_set(v___x_1315_, 1, v___x_1320_);
lean_ctor_set(v___x_1315_, 0, v___x_1319_);
v___x_1322_ = v___x_1315_;
goto v_reusejp_1321_;
}
else
{
lean_object* v_reuseFailAlloc_1323_; 
v_reuseFailAlloc_1323_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1323_, 0, v___x_1319_);
lean_ctor_set(v_reuseFailAlloc_1323_, 1, v___x_1320_);
v___x_1322_ = v_reuseFailAlloc_1323_;
goto v_reusejp_1321_;
}
v_reusejp_1321_:
{
return v___x_1322_;
}
}
else
{
lean_object* v_k_x27_1324_; uint8_t v___x_1325_; 
v_k_x27_1324_ = lean_array_fget_borrowed(v_ks_1312_, v_x_1309_);
v___x_1325_ = lean_name_eq(v_x_1310_, v_k_x27_1324_);
if (v___x_1325_ == 0)
{
lean_object* v___x_1327_; 
if (v_isShared_1316_ == 0)
{
v___x_1327_ = v___x_1315_;
goto v_reusejp_1326_;
}
else
{
lean_object* v_reuseFailAlloc_1331_; 
v_reuseFailAlloc_1331_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1331_, 0, v_ks_1312_);
lean_ctor_set(v_reuseFailAlloc_1331_, 1, v_vs_1313_);
v___x_1327_ = v_reuseFailAlloc_1331_;
goto v_reusejp_1326_;
}
v_reusejp_1326_:
{
lean_object* v___x_1328_; lean_object* v___x_1329_; 
v___x_1328_ = lean_unsigned_to_nat(1u);
v___x_1329_ = lean_nat_add(v_x_1309_, v___x_1328_);
lean_dec(v_x_1309_);
v_x_1308_ = v___x_1327_;
v_x_1309_ = v___x_1329_;
goto _start;
}
}
else
{
lean_object* v___x_1332_; lean_object* v___x_1333_; lean_object* v___x_1335_; 
v___x_1332_ = lean_array_fset(v_ks_1312_, v_x_1309_, v_x_1310_);
v___x_1333_ = lean_array_fset(v_vs_1313_, v_x_1309_, v_x_1311_);
lean_dec(v_x_1309_);
if (v_isShared_1316_ == 0)
{
lean_ctor_set(v___x_1315_, 1, v___x_1333_);
lean_ctor_set(v___x_1315_, 0, v___x_1332_);
v___x_1335_ = v___x_1315_;
goto v_reusejp_1334_;
}
else
{
lean_object* v_reuseFailAlloc_1336_; 
v_reuseFailAlloc_1336_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1336_, 0, v___x_1332_);
lean_ctor_set(v_reuseFailAlloc_1336_, 1, v___x_1333_);
v___x_1335_ = v_reuseFailAlloc_1336_;
goto v_reusejp_1334_;
}
v_reusejp_1334_:
{
return v___x_1335_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__0_spec__0_spec__2___redArg(lean_object* v_n_1338_, lean_object* v_k_1339_, lean_object* v_v_1340_){
_start:
{
lean_object* v___x_1341_; lean_object* v___x_1342_; 
v___x_1341_ = lean_unsigned_to_nat(0u);
v___x_1342_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__0_spec__0_spec__2_spec__4___redArg(v_n_1338_, v___x_1341_, v_k_1339_, v_v_1340_);
return v___x_1342_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_1343_; 
v___x_1343_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_1343_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__0_spec__0___redArg(lean_object* v_x_1344_, size_t v_x_1345_, size_t v_x_1346_, lean_object* v_x_1347_, lean_object* v_x_1348_){
_start:
{
if (lean_ptr_tag(v_x_1344_) == 0)
{
lean_object* v_es_1349_; size_t v___x_1350_; size_t v___x_1351_; lean_object* v_j_1352_; lean_object* v___x_1353_; uint8_t v___x_1354_; 
v_es_1349_ = lean_ctor_get(v_x_1344_, 0);
v___x_1350_ = ((size_t)31ULL);
v___x_1351_ = lean_usize_land(v_x_1345_, v___x_1350_);
v_j_1352_ = lean_usize_to_nat(v___x_1351_);
v___x_1353_ = lean_array_get_size(v_es_1349_);
v___x_1354_ = lean_nat_dec_lt(v_j_1352_, v___x_1353_);
if (v___x_1354_ == 0)
{
lean_dec(v_j_1352_);
lean_dec(v_x_1348_);
lean_dec(v_x_1347_);
return v_x_1344_;
}
else
{
lean_object* v___x_1356_; uint8_t v_isShared_1357_; uint8_t v_isSharedCheck_1394_; 
lean_inc_ref(v_es_1349_);
v_isSharedCheck_1394_ = !lean_is_exclusive(v_x_1344_);
if (v_isSharedCheck_1394_ == 0)
{
lean_object* v_unused_1395_; 
v_unused_1395_ = lean_ctor_get(v_x_1344_, 0);
lean_dec(v_unused_1395_);
v___x_1356_ = v_x_1344_;
v_isShared_1357_ = v_isSharedCheck_1394_;
goto v_resetjp_1355_;
}
else
{
lean_dec(v_x_1344_);
v___x_1356_ = lean_box(0);
v_isShared_1357_ = v_isSharedCheck_1394_;
goto v_resetjp_1355_;
}
v_resetjp_1355_:
{
lean_object* v_xs_1358_; lean_object* v_v_1359_; lean_object* v___x_1360_; lean_object* v_xs_x27_1361_; lean_object* v___y_1363_; 
v_xs_1358_ = lean_ensure_exclusive_array(v_es_1349_);
v_v_1359_ = lean_array_fget_borrowed(v_xs_1358_, v_j_1352_);
v___x_1360_ = lean_box(0);
v_xs_x27_1361_ = lean_array_fset_exclusive_no_dec(v_xs_1358_, v_j_1352_, v___x_1360_);
switch(lean_obj_tag(v_v_1359_))
{
case 0:
{
lean_object* v_key_1368_; lean_object* v_val_1369_; lean_object* v___x_1371_; uint8_t v_isShared_1372_; uint8_t v_isSharedCheck_1379_; 
v_key_1368_ = lean_ctor_get(v_v_1359_, 0);
v_val_1369_ = lean_ctor_get(v_v_1359_, 1);
v_isSharedCheck_1379_ = !lean_is_exclusive(v_v_1359_);
if (v_isSharedCheck_1379_ == 0)
{
v___x_1371_ = v_v_1359_;
v_isShared_1372_ = v_isSharedCheck_1379_;
goto v_resetjp_1370_;
}
else
{
lean_inc(v_val_1369_);
lean_inc(v_key_1368_);
lean_dec(v_v_1359_);
v___x_1371_ = lean_box(0);
v_isShared_1372_ = v_isSharedCheck_1379_;
goto v_resetjp_1370_;
}
v_resetjp_1370_:
{
uint8_t v___x_1373_; 
v___x_1373_ = lean_name_eq(v_x_1347_, v_key_1368_);
if (v___x_1373_ == 0)
{
lean_object* v___x_1374_; lean_object* v___x_1375_; 
lean_del_object(v___x_1371_);
v___x_1374_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_1368_, v_val_1369_, v_x_1347_, v_x_1348_);
v___x_1375_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1375_, 0, v___x_1374_);
v___y_1363_ = v___x_1375_;
goto v___jp_1362_;
}
else
{
lean_object* v___x_1377_; 
lean_dec(v_val_1369_);
lean_dec(v_key_1368_);
if (v_isShared_1372_ == 0)
{
lean_ctor_set(v___x_1371_, 1, v_x_1348_);
lean_ctor_set(v___x_1371_, 0, v_x_1347_);
v___x_1377_ = v___x_1371_;
goto v_reusejp_1376_;
}
else
{
lean_object* v_reuseFailAlloc_1378_; 
v_reuseFailAlloc_1378_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1378_, 0, v_x_1347_);
lean_ctor_set(v_reuseFailAlloc_1378_, 1, v_x_1348_);
v___x_1377_ = v_reuseFailAlloc_1378_;
goto v_reusejp_1376_;
}
v_reusejp_1376_:
{
v___y_1363_ = v___x_1377_;
goto v___jp_1362_;
}
}
}
}
case 1:
{
lean_object* v_node_1380_; lean_object* v___x_1382_; uint8_t v_isShared_1383_; uint8_t v_isSharedCheck_1392_; 
v_node_1380_ = lean_ctor_get(v_v_1359_, 0);
v_isSharedCheck_1392_ = !lean_is_exclusive(v_v_1359_);
if (v_isSharedCheck_1392_ == 0)
{
v___x_1382_ = v_v_1359_;
v_isShared_1383_ = v_isSharedCheck_1392_;
goto v_resetjp_1381_;
}
else
{
lean_inc(v_node_1380_);
lean_dec(v_v_1359_);
v___x_1382_ = lean_box(0);
v_isShared_1383_ = v_isSharedCheck_1392_;
goto v_resetjp_1381_;
}
v_resetjp_1381_:
{
size_t v___x_1384_; size_t v___x_1385_; size_t v___x_1386_; size_t v___x_1387_; lean_object* v___x_1388_; lean_object* v___x_1390_; 
v___x_1384_ = ((size_t)5ULL);
v___x_1385_ = lean_usize_shift_right(v_x_1345_, v___x_1384_);
v___x_1386_ = ((size_t)1ULL);
v___x_1387_ = lean_usize_add(v_x_1346_, v___x_1386_);
v___x_1388_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__0_spec__0___redArg(v_node_1380_, v___x_1385_, v___x_1387_, v_x_1347_, v_x_1348_);
if (v_isShared_1383_ == 0)
{
lean_ctor_set(v___x_1382_, 0, v___x_1388_);
v___x_1390_ = v___x_1382_;
goto v_reusejp_1389_;
}
else
{
lean_object* v_reuseFailAlloc_1391_; 
v_reuseFailAlloc_1391_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1391_, 0, v___x_1388_);
v___x_1390_ = v_reuseFailAlloc_1391_;
goto v_reusejp_1389_;
}
v_reusejp_1389_:
{
v___y_1363_ = v___x_1390_;
goto v___jp_1362_;
}
}
}
case 2:
{
lean_object* v___x_1393_; 
v___x_1393_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1393_, 0, v_x_1347_);
lean_ctor_set(v___x_1393_, 1, v_x_1348_);
v___y_1363_ = v___x_1393_;
goto v___jp_1362_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1362_:
{
lean_object* v___x_1364_; lean_object* v___x_1366_; 
v___x_1364_ = lean_array_fset(v_xs_x27_1361_, v_j_1352_, v___y_1363_);
lean_dec(v_j_1352_);
if (v_isShared_1357_ == 0)
{
lean_ctor_set(v___x_1356_, 0, v___x_1364_);
v___x_1366_ = v___x_1356_;
goto v_reusejp_1365_;
}
else
{
lean_object* v_reuseFailAlloc_1367_; 
v_reuseFailAlloc_1367_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1367_, 0, v___x_1364_);
v___x_1366_ = v_reuseFailAlloc_1367_;
goto v_reusejp_1365_;
}
v_reusejp_1365_:
{
return v___x_1366_;
}
}
}
}
}
else
{
lean_object* v_ks_1396_; lean_object* v_vs_1397_; lean_object* v___x_1399_; uint8_t v_isShared_1400_; uint8_t v_isSharedCheck_1415_; 
v_ks_1396_ = lean_ctor_get(v_x_1344_, 0);
v_vs_1397_ = lean_ctor_get(v_x_1344_, 1);
v_isSharedCheck_1415_ = !lean_is_exclusive(v_x_1344_);
if (v_isSharedCheck_1415_ == 0)
{
v___x_1399_ = v_x_1344_;
v_isShared_1400_ = v_isSharedCheck_1415_;
goto v_resetjp_1398_;
}
else
{
lean_inc(v_vs_1397_);
lean_inc(v_ks_1396_);
lean_dec(v_x_1344_);
v___x_1399_ = lean_box(0);
v_isShared_1400_ = v_isSharedCheck_1415_;
goto v_resetjp_1398_;
}
v_resetjp_1398_:
{
lean_object* v___x_1402_; 
if (v_isShared_1400_ == 0)
{
v___x_1402_ = v___x_1399_;
goto v_reusejp_1401_;
}
else
{
lean_object* v_reuseFailAlloc_1414_; 
v_reuseFailAlloc_1414_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1414_, 0, v_ks_1396_);
lean_ctor_set(v_reuseFailAlloc_1414_, 1, v_vs_1397_);
v___x_1402_ = v_reuseFailAlloc_1414_;
goto v_reusejp_1401_;
}
v_reusejp_1401_:
{
lean_object* v_newNode_1403_; size_t v___x_1404_; uint8_t v___x_1405_; 
v_newNode_1403_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__0_spec__0_spec__2___redArg(v___x_1402_, v_x_1347_, v_x_1348_);
v___x_1404_ = ((size_t)7ULL);
v___x_1405_ = lean_usize_dec_le(v___x_1404_, v_x_1346_);
if (v___x_1405_ == 0)
{
lean_object* v___x_1406_; lean_object* v___x_1407_; uint8_t v___x_1408_; 
v___x_1406_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_1403_);
v___x_1407_ = lean_unsigned_to_nat(4u);
v___x_1408_ = lean_nat_dec_lt(v___x_1406_, v___x_1407_);
lean_dec(v___x_1406_);
if (v___x_1408_ == 0)
{
lean_object* v_ks_1409_; lean_object* v_vs_1410_; lean_object* v___x_1411_; lean_object* v___x_1412_; lean_object* v___x_1413_; 
v_ks_1409_ = lean_ctor_get(v_newNode_1403_, 0);
lean_inc_ref(v_ks_1409_);
v_vs_1410_ = lean_ctor_get(v_newNode_1403_, 1);
lean_inc_ref(v_vs_1410_);
lean_dec_ref(v_newNode_1403_);
v___x_1411_ = lean_unsigned_to_nat(0u);
v___x_1412_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__0_spec__0___redArg___closed__0);
v___x_1413_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__0_spec__0_spec__3___redArg(v_x_1346_, v_ks_1409_, v_vs_1410_, v___x_1411_, v___x_1412_);
lean_dec_ref(v_vs_1410_);
lean_dec_ref(v_ks_1409_);
return v___x_1413_;
}
else
{
return v_newNode_1403_;
}
}
else
{
return v_newNode_1403_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__0_spec__0_spec__3___redArg(size_t v_depth_1416_, lean_object* v_keys_1417_, lean_object* v_vals_1418_, lean_object* v_i_1419_, lean_object* v_entries_1420_){
_start:
{
lean_object* v___x_1421_; uint8_t v___x_1422_; 
v___x_1421_ = lean_array_get_size(v_keys_1417_);
v___x_1422_ = lean_nat_dec_lt(v_i_1419_, v___x_1421_);
if (v___x_1422_ == 0)
{
lean_dec(v_i_1419_);
return v_entries_1420_;
}
else
{
lean_object* v_k_1423_; lean_object* v_v_1424_; uint64_t v___y_1426_; 
v_k_1423_ = lean_array_fget_borrowed(v_keys_1417_, v_i_1419_);
v_v_1424_ = lean_array_fget_borrowed(v_vals_1418_, v_i_1419_);
if (lean_obj_tag(v_k_1423_) == 0)
{
uint64_t v___x_1437_; 
v___x_1437_ = 1723ULL;
v___y_1426_ = v___x_1437_;
goto v___jp_1425_;
}
else
{
uint64_t v_hash_1438_; 
v_hash_1438_ = lean_ctor_get_uint64(v_k_1423_, sizeof(void*)*2);
v___y_1426_ = v_hash_1438_;
goto v___jp_1425_;
}
v___jp_1425_:
{
size_t v_h_1427_; size_t v___x_1428_; lean_object* v___x_1429_; size_t v___x_1430_; size_t v___x_1431_; size_t v___x_1432_; size_t v_h_1433_; lean_object* v___x_1434_; lean_object* v___x_1435_; 
v_h_1427_ = lean_uint64_to_usize(v___y_1426_);
v___x_1428_ = ((size_t)5ULL);
v___x_1429_ = lean_unsigned_to_nat(1u);
v___x_1430_ = ((size_t)1ULL);
v___x_1431_ = lean_usize_sub(v_depth_1416_, v___x_1430_);
v___x_1432_ = lean_usize_mul(v___x_1428_, v___x_1431_);
v_h_1433_ = lean_usize_shift_right(v_h_1427_, v___x_1432_);
v___x_1434_ = lean_nat_add(v_i_1419_, v___x_1429_);
lean_dec(v_i_1419_);
lean_inc(v_v_1424_);
lean_inc(v_k_1423_);
v___x_1435_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__0_spec__0___redArg(v_entries_1420_, v_h_1433_, v_depth_1416_, v_k_1423_, v_v_1424_);
v_i_1419_ = v___x_1434_;
v_entries_1420_ = v___x_1435_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__0_spec__0_spec__3___redArg___boxed(lean_object* v_depth_1439_, lean_object* v_keys_1440_, lean_object* v_vals_1441_, lean_object* v_i_1442_, lean_object* v_entries_1443_){
_start:
{
size_t v_depth_boxed_1444_; lean_object* v_res_1445_; 
v_depth_boxed_1444_ = lean_unbox_usize(v_depth_1439_);
lean_dec(v_depth_1439_);
v_res_1445_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__0_spec__0_spec__3___redArg(v_depth_boxed_1444_, v_keys_1440_, v_vals_1441_, v_i_1442_, v_entries_1443_);
lean_dec_ref(v_vals_1441_);
lean_dec_ref(v_keys_1440_);
return v_res_1445_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__0_spec__0___redArg___boxed(lean_object* v_x_1446_, lean_object* v_x_1447_, lean_object* v_x_1448_, lean_object* v_x_1449_, lean_object* v_x_1450_){
_start:
{
size_t v_x_833__boxed_1451_; size_t v_x_834__boxed_1452_; lean_object* v_res_1453_; 
v_x_833__boxed_1451_ = lean_unbox_usize(v_x_1447_);
lean_dec(v_x_1447_);
v_x_834__boxed_1452_ = lean_unbox_usize(v_x_1448_);
lean_dec(v_x_1448_);
v_res_1453_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__0_spec__0___redArg(v_x_1446_, v_x_833__boxed_1451_, v_x_834__boxed_1452_, v_x_1449_, v_x_1450_);
return v_res_1453_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__0___redArg(lean_object* v_x_1454_, lean_object* v_x_1455_, lean_object* v_x_1456_){
_start:
{
uint64_t v___y_1458_; 
if (lean_obj_tag(v_x_1455_) == 0)
{
uint64_t v___x_1462_; 
v___x_1462_ = 1723ULL;
v___y_1458_ = v___x_1462_;
goto v___jp_1457_;
}
else
{
uint64_t v_hash_1463_; 
v_hash_1463_ = lean_ctor_get_uint64(v_x_1455_, sizeof(void*)*2);
v___y_1458_ = v_hash_1463_;
goto v___jp_1457_;
}
v___jp_1457_:
{
size_t v___x_1459_; size_t v___x_1460_; lean_object* v___x_1461_; 
v___x_1459_ = lean_uint64_to_usize(v___y_1458_);
v___x_1460_ = ((size_t)1ULL);
v___x_1461_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__0_spec__0___redArg(v_x_1454_, v___x_1459_, v___x_1460_, v_x_1455_, v_x_1456_);
return v___x_1461_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__2(lean_object* v_declName_1469_, lean_object* v_as_1470_, size_t v_i_1471_, size_t v_stop_1472_, lean_object* v_b_1473_){
_start:
{
lean_object* v___y_1475_; uint8_t v___x_1479_; 
v___x_1479_ = lean_usize_dec_eq(v_i_1471_, v_stop_1472_);
if (v___x_1479_ == 0)
{
lean_object* v___x_1480_; lean_object* v___x_1481_; 
v___x_1480_ = lean_array_uget_borrowed(v_as_1470_, v_i_1471_);
v___x_1481_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_isEqnThm_x3f_spec__0___redArg(v_b_1473_, v___x_1480_);
if (!lean_is_scalar(v___x_1481_))
{
lean_object* v_val_1483_; uint8_t v___x_1484_; 
v_val_1483_ = lean_ctor_get(v___x_1481_, 0);
lean_inc(v_val_1483_);
lean_dec_ref_known(v___x_1481_, 1);
v___x_1484_ = lean_name_eq(v_val_1483_, v_declName_1469_);
if (v___x_1484_ == 0)
{
uint8_t v___x_1485_; lean_object* v___x_1486_; lean_object* v___x_1487_; lean_object* v___x_1488_; lean_object* v___x_1489_; lean_object* v___x_1490_; lean_object* v___x_1491_; lean_object* v___x_1492_; lean_object* v___x_1493_; lean_object* v___x_1494_; lean_object* v___x_1495_; lean_object* v___x_1496_; lean_object* v___x_1497_; lean_object* v___x_1498_; lean_object* v___x_1499_; lean_object* v___x_1500_; 
v___x_1485_ = 1;
v___x_1486_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__2___closed__0));
v___x_1487_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__2___closed__1));
v___x_1488_ = lean_unsigned_to_nat(231u);
v___x_1489_ = lean_unsigned_to_nat(10u);
v___x_1490_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__2___closed__2));
lean_inc(v___x_1480_);
v___x_1491_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1480_, v___x_1485_);
v___x_1492_ = lean_string_append(v___x_1490_, v___x_1491_);
lean_dec_ref(v___x_1491_);
v___x_1493_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__2___closed__3));
v___x_1494_ = lean_string_append(v___x_1492_, v___x_1493_);
v___x_1495_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_val_1483_, v___x_1485_);
v___x_1496_ = lean_string_append(v___x_1494_, v___x_1495_);
lean_dec_ref(v___x_1495_);
v___x_1497_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__2___closed__4));
v___x_1498_ = lean_string_append(v___x_1496_, v___x_1497_);
v___x_1499_ = l_mkPanicMessageWithDecl(v___x_1486_, v___x_1487_, v___x_1488_, v___x_1489_, v___x_1498_);
lean_dec_ref(v___x_1498_);
v___x_1500_ = lean_panic_fn_borrowed(v_b_1473_, v___x_1499_);
lean_dec_ref(v_b_1473_);
v___y_1475_ = v___x_1500_;
goto v___jp_1474_;
}
else
{
lean_dec(v_val_1483_);
v___y_1475_ = v_b_1473_;
goto v___jp_1474_;
}
}
else
{
lean_object* v___x_1482_; 
lean_inc(v_declName_1469_);
lean_inc(v___x_1480_);
v___x_1482_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__0___redArg(v_b_1473_, v___x_1480_, v_declName_1469_);
v___y_1475_ = v___x_1482_;
goto v___jp_1474_;
}
}
else
{
lean_dec(v_declName_1469_);
return v_b_1473_;
}
v___jp_1474_:
{
size_t v___x_1476_; size_t v___x_1477_; 
v___x_1476_ = ((size_t)1ULL);
v___x_1477_ = lean_usize_add(v_i_1471_, v___x_1476_);
v_i_1471_ = v___x_1477_;
v_b_1473_ = v___y_1475_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__2___boxed(lean_object* v_declName_1501_, lean_object* v_as_1502_, lean_object* v_i_1503_, lean_object* v_stop_1504_, lean_object* v_b_1505_){
_start:
{
size_t v_i_boxed_1506_; size_t v_stop_boxed_1507_; lean_object* v_res_1508_; 
v_i_boxed_1506_ = lean_unbox_usize(v_i_1503_);
lean_dec(v_i_1503_);
v_stop_boxed_1507_ = lean_unbox_usize(v_stop_1504_);
lean_dec(v_stop_1504_);
v_res_1508_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__2(v_declName_1501_, v_as_1502_, v_i_boxed_1506_, v_stop_boxed_1507_, v_b_1505_);
lean_dec_ref(v_as_1502_);
return v_res_1508_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms___redArg___lam__0(lean_object* v_eqThms_1509_, lean_object* v_declName_1510_, lean_object* v_s_1511_){
_start:
{
lean_object* v___x_1512_; lean_object* v___x_1513_; uint8_t v___x_1514_; 
v___x_1512_ = lean_unsigned_to_nat(0u);
v___x_1513_ = lean_array_get_size(v_eqThms_1509_);
v___x_1514_ = lean_nat_dec_lt(v___x_1512_, v___x_1513_);
if (v___x_1514_ == 0)
{
lean_dec(v_declName_1510_);
return v_s_1511_;
}
else
{
size_t v___x_1515_; size_t v___x_1516_; lean_object* v___x_1517_; 
v___x_1515_ = ((size_t)0ULL);
v___x_1516_ = lean_usize_of_nat(v___x_1513_);
v___x_1517_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__2(v_declName_1510_, v_eqThms_1509_, v___x_1515_, v___x_1516_, v_s_1511_);
return v___x_1517_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms___redArg___lam__0___boxed(lean_object* v_eqThms_1518_, lean_object* v_declName_1519_, lean_object* v_s_1520_){
_start:
{
lean_object* v_res_1521_; 
v_res_1521_ = l___private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms___redArg___lam__0(v_eqThms_1518_, v_declName_1519_, v_s_1520_);
lean_dec_ref(v_eqThms_1518_);
return v_res_1521_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms___redArg(lean_object* v_declName_1522_, lean_object* v_eqThms_1523_, lean_object* v_a_1524_){
_start:
{
lean_object* v___f_1526_; lean_object* v___x_1527_; lean_object* v_env_1528_; lean_object* v_nextMacroScope_1529_; lean_object* v_ngen_1530_; lean_object* v_auxDeclNGen_1531_; lean_object* v_traceState_1532_; lean_object* v_recordedDeps_1533_; lean_object* v_messages_1534_; lean_object* v_infoState_1535_; lean_object* v_snapshotTasks_1536_; lean_object* v___x_1538_; uint8_t v_isShared_1539_; uint8_t v_isSharedCheck_1552_; 
v___f_1526_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1526_, 0, v_eqThms_1523_);
lean_closure_set(v___f_1526_, 1, v_declName_1522_);
v___x_1527_ = lean_st_ref_take(v_a_1524_);
v_env_1528_ = lean_ctor_get(v___x_1527_, 0);
v_nextMacroScope_1529_ = lean_ctor_get(v___x_1527_, 1);
v_ngen_1530_ = lean_ctor_get(v___x_1527_, 2);
v_auxDeclNGen_1531_ = lean_ctor_get(v___x_1527_, 3);
v_traceState_1532_ = lean_ctor_get(v___x_1527_, 4);
v_recordedDeps_1533_ = lean_ctor_get(v___x_1527_, 6);
v_messages_1534_ = lean_ctor_get(v___x_1527_, 7);
v_infoState_1535_ = lean_ctor_get(v___x_1527_, 8);
v_snapshotTasks_1536_ = lean_ctor_get(v___x_1527_, 9);
v_isSharedCheck_1552_ = !lean_is_exclusive(v___x_1527_);
if (v_isSharedCheck_1552_ == 0)
{
lean_object* v_unused_1553_; 
v_unused_1553_ = lean_ctor_get(v___x_1527_, 5);
lean_dec(v_unused_1553_);
v___x_1538_ = v___x_1527_;
v_isShared_1539_ = v_isSharedCheck_1552_;
goto v_resetjp_1537_;
}
else
{
lean_inc(v_snapshotTasks_1536_);
lean_inc(v_infoState_1535_);
lean_inc(v_messages_1534_);
lean_inc(v_recordedDeps_1533_);
lean_inc(v_traceState_1532_);
lean_inc(v_auxDeclNGen_1531_);
lean_inc(v_ngen_1530_);
lean_inc(v_nextMacroScope_1529_);
lean_inc(v_env_1528_);
lean_dec(v___x_1527_);
v___x_1538_ = lean_box(0);
v_isShared_1539_ = v_isSharedCheck_1552_;
goto v_resetjp_1537_;
}
v_resetjp_1537_:
{
lean_object* v___x_1540_; lean_object* v_asyncMode_1541_; lean_object* v___x_1542_; lean_object* v___x_1543_; uint8_t v___x_1544_; lean_object* v___x_1545_; lean_object* v___x_1546_; lean_object* v___x_1548_; 
v___x_1540_ = l_Lean_Meta_eqnsExt;
v_asyncMode_1541_ = lean_ctor_get(v___x_1540_, 2);
v___x_1542_ = lean_box(0);
v___x_1543_ = lean_box(0);
v___x_1544_ = 1;
v___x_1545_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v___x_1540_, v_env_1528_, v___f_1526_, v_asyncMode_1541_, v___x_1543_, v___x_1544_);
v___x_1546_ = lean_obj_once(&l_Lean_Meta_withEqnOptions___redArg___closed__1, &l_Lean_Meta_withEqnOptions___redArg___closed__1_once, _init_l_Lean_Meta_withEqnOptions___redArg___closed__1);
if (v_isShared_1539_ == 0)
{
lean_ctor_set(v___x_1538_, 5, v___x_1546_);
lean_ctor_set(v___x_1538_, 0, v___x_1545_);
v___x_1548_ = v___x_1538_;
goto v_reusejp_1547_;
}
else
{
lean_object* v_reuseFailAlloc_1551_; 
v_reuseFailAlloc_1551_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1551_, 0, v___x_1545_);
lean_ctor_set(v_reuseFailAlloc_1551_, 1, v_nextMacroScope_1529_);
lean_ctor_set(v_reuseFailAlloc_1551_, 2, v_ngen_1530_);
lean_ctor_set(v_reuseFailAlloc_1551_, 3, v_auxDeclNGen_1531_);
lean_ctor_set(v_reuseFailAlloc_1551_, 4, v_traceState_1532_);
lean_ctor_set(v_reuseFailAlloc_1551_, 5, v___x_1546_);
lean_ctor_set(v_reuseFailAlloc_1551_, 6, v_recordedDeps_1533_);
lean_ctor_set(v_reuseFailAlloc_1551_, 7, v_messages_1534_);
lean_ctor_set(v_reuseFailAlloc_1551_, 8, v_infoState_1535_);
lean_ctor_set(v_reuseFailAlloc_1551_, 9, v_snapshotTasks_1536_);
v___x_1548_ = v_reuseFailAlloc_1551_;
goto v_reusejp_1547_;
}
v_reusejp_1547_:
{
lean_object* v___x_1549_; uint8_t v_tag_1550_; 
v___x_1549_ = lean_st_ref_put(v_a_1524_, v___x_1548_);
v_tag_1550_ = 0;
struct lean_results_1 _res = {v___x_1542_, v_tag_1550_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms___redArg___boxed(lean_object* v_declName_1554_, lean_object* v_eqThms_1555_, lean_object* v_a_1556_, lean_object* v_a_1557_){
_start:
{
lean_object* v_res_1558_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms___redArg(v_declName_1554_, v_eqThms_1555_, v_a_1556_);
v_res_1558_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1558_, 0, _res.v0);
}
lean_dec(v_a_1556_);
return v_res_1558_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms(lean_object* v_declName_1559_, lean_object* v_eqThms_1560_, lean_object* v_a_1561_, lean_object* v_a_1562_){
_start:
{
return l___private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms___redArg(v_declName_1559_, v_eqThms_1560_, v_a_1562_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms___boxed(lean_object* v_declName_1566_, lean_object* v_eqThms_1567_, lean_object* v_a_1568_, lean_object* v_a_1569_, lean_object* v_a_1570_){
_start:
{
lean_object* v_res_1571_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms(v_declName_1566_, v_eqThms_1567_, v_a_1568_, v_a_1569_);
v_res_1571_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1571_, 0, _res.v0);
}
lean_dec(v_a_1569_);
lean_dec_ref(v_a_1568_);
return v_res_1571_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__0(lean_object* v_00_u03b2_1572_, lean_object* v_x_1573_, lean_object* v_x_1574_, lean_object* v_x_1575_){
_start:
{
lean_object* v___x_1576_; 
v___x_1576_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__0___redArg(v_x_1573_, v_x_1574_, v_x_1575_);
return v___x_1576_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__0_spec__0(lean_object* v_00_u03b2_1577_, lean_object* v_x_1578_, size_t v_x_1579_, size_t v_x_1580_, lean_object* v_x_1581_, lean_object* v_x_1582_){
_start:
{
lean_object* v___x_1583_; 
v___x_1583_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__0_spec__0___redArg(v_x_1578_, v_x_1579_, v_x_1580_, v_x_1581_, v_x_1582_);
return v___x_1583_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1584_, lean_object* v_x_1585_, lean_object* v_x_1586_, lean_object* v_x_1587_, lean_object* v_x_1588_, lean_object* v_x_1589_){
_start:
{
size_t v_x_1154__boxed_1590_; size_t v_x_1155__boxed_1591_; lean_object* v_res_1592_; 
v_x_1154__boxed_1590_ = lean_unbox_usize(v_x_1586_);
lean_dec(v_x_1586_);
v_x_1155__boxed_1591_ = lean_unbox_usize(v_x_1587_);
lean_dec(v_x_1587_);
v_res_1592_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__0_spec__0(v_00_u03b2_1584_, v_x_1585_, v_x_1154__boxed_1590_, v_x_1155__boxed_1591_, v_x_1588_, v_x_1589_);
return v_res_1592_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_1593_, lean_object* v_n_1594_, lean_object* v_k_1595_, lean_object* v_v_1596_){
_start:
{
lean_object* v___x_1597_; 
v___x_1597_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__0_spec__0_spec__2___redArg(v_n_1594_, v_k_1595_, v_v_1596_);
return v___x_1597_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__0_spec__0_spec__3(lean_object* v_00_u03b2_1598_, size_t v_depth_1599_, lean_object* v_keys_1600_, lean_object* v_vals_1601_, lean_object* v_heq_1602_, lean_object* v_i_1603_, lean_object* v_entries_1604_){
_start:
{
lean_object* v___x_1605_; 
v___x_1605_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__0_spec__0_spec__3___redArg(v_depth_1599_, v_keys_1600_, v_vals_1601_, v_i_1603_, v_entries_1604_);
return v___x_1605_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__0_spec__0_spec__3___boxed(lean_object* v_00_u03b2_1606_, lean_object* v_depth_1607_, lean_object* v_keys_1608_, lean_object* v_vals_1609_, lean_object* v_heq_1610_, lean_object* v_i_1611_, lean_object* v_entries_1612_){
_start:
{
size_t v_depth_boxed_1613_; lean_object* v_res_1614_; 
v_depth_boxed_1613_ = lean_unbox_usize(v_depth_1607_);
lean_dec(v_depth_1607_);
v_res_1614_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__0_spec__0_spec__3(v_00_u03b2_1606_, v_depth_boxed_1613_, v_keys_1608_, v_vals_1609_, v_heq_1610_, v_i_1611_, v_entries_1612_);
lean_dec_ref(v_vals_1609_);
lean_dec_ref(v_keys_1608_);
return v_res_1614_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__0_spec__0_spec__2_spec__4(lean_object* v_00_u03b2_1615_, lean_object* v_x_1616_, lean_object* v_x_1617_, lean_object* v_x_1618_, lean_object* v_x_1619_){
_start:
{
lean_object* v___x_1620_; 
v___x_1620_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__0_spec__0_spec__2_spec__4___redArg(v_x_1616_, v_x_1617_, v_x_1618_, v_x_1619_);
return v___x_1620_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Eqns_0__Lean_Meta_alreadyGenerated_x3f_loop___redArg(lean_object* v_declName_1621_, lean_object* v_env_1622_, lean_object* v_idx_1623_, lean_object* v_eqs_1624_){
_start:
{
lean_object* v___x_1626_; lean_object* v___x_1627_; lean_object* v___x_1628_; lean_object* v___x_1629_; lean_object* v___x_1630_; lean_object* v_nextEq_1631_; uint8_t v___x_1632_; 
v___x_1626_ = ((lean_object*)(l_Lean_Meta_eqnThmSuffixBasePrefix___closed__0));
v___x_1627_ = lean_unsigned_to_nat(1u);
v___x_1628_ = lean_nat_add(v_idx_1623_, v___x_1627_);
lean_dec(v_idx_1623_);
v___x_1629_ = l_Nat_reprFast(v___x_1628_);
v___x_1630_ = lean_string_append(v___x_1626_, v___x_1629_);
lean_dec_ref(v___x_1629_);
lean_inc(v_declName_1621_);
lean_inc_ref(v_env_1622_);
v_nextEq_1631_ = l_Lean_Meta_mkEqLikeNameFor(v_env_1622_, v_declName_1621_, v___x_1630_);
v___x_1632_ = l_Lean_Environment_containsOnBranch(v_env_1622_, v_nextEq_1631_);
if (v___x_1632_ == 0)
{
uint8_t v_tag_1633_; 
lean_dec(v_nextEq_1631_);
lean_dec(v___x_1628_);
lean_dec_ref(v_env_1622_);
lean_dec(v_declName_1621_);
v_tag_1633_ = 0;
struct lean_results_1 _res = {v_eqs_1624_, v_tag_1633_};
return _res;
}
else
{
lean_object* v___x_1634_; 
v___x_1634_ = lean_array_push(v_eqs_1624_, v_nextEq_1631_);
v_idx_1623_ = v___x_1628_;
v_eqs_1624_ = v___x_1634_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_alreadyGenerated_x3f_loop___redArg___boxed(lean_object* v_declName_1637_, lean_object* v_env_1638_, lean_object* v_idx_1639_, lean_object* v_eqs_1640_, lean_object* v_a_1641_){
_start:
{
lean_object* v_res_1642_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Eqns_0__Lean_Meta_alreadyGenerated_x3f_loop___redArg(v_declName_1637_, v_env_1638_, v_idx_1639_, v_eqs_1640_);
v_res_1642_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1642_, 0, _res.v0);
}
return v_res_1642_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Eqns_0__Lean_Meta_alreadyGenerated_x3f_loop(lean_object* v_declName_1643_, lean_object* v_env_1644_, lean_object* v_idx_1645_, lean_object* v_eqs_1646_, lean_object* v_a_1647_, lean_object* v_a_1648_, lean_object* v_a_1649_, lean_object* v_a_1650_){
_start:
{
return l___private_Lean_Meta_Eqns_0__Lean_Meta_alreadyGenerated_x3f_loop___redArg(v_declName_1643_, v_env_1644_, v_idx_1645_, v_eqs_1646_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_alreadyGenerated_x3f_loop___boxed(lean_object* v_declName_1654_, lean_object* v_env_1655_, lean_object* v_idx_1656_, lean_object* v_eqs_1657_, lean_object* v_a_1658_, lean_object* v_a_1659_, lean_object* v_a_1660_, lean_object* v_a_1661_, lean_object* v_a_1662_){
_start:
{
lean_object* v_res_1663_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Eqns_0__Lean_Meta_alreadyGenerated_x3f_loop(v_declName_1654_, v_env_1655_, v_idx_1656_, v_eqs_1657_, v_a_1658_, v_a_1659_, v_a_1660_, v_a_1661_);
v_res_1663_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1663_, 0, _res.v0);
}
lean_dec(v_a_1661_);
lean_dec_ref(v_a_1660_);
lean_dec(v_a_1659_);
lean_dec_ref(v_a_1658_);
return v_res_1663_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_alreadyGenerated_x3f___redArg(lean_object* v_declName_1664_, lean_object* v_a_1665_){
_start:
{
lean_object* v___x_1667_; lean_object* v_env_1668_; lean_object* v___x_1669_; lean_object* v___x_1670_; uint8_t v___x_1671_; uint8_t v___x_1672_; 
v___x_1667_ = lean_st_ref_get(v_a_1665_);
v_env_1668_ = lean_ctor_get(v___x_1667_, 0);
lean_inc_ref_n(v_env_1668_, 2);
lean_dec(v___x_1667_);
v___x_1669_ = ((lean_object*)(l_Lean_Meta_eqn1ThmSuffix___closed__0));
lean_inc(v_declName_1664_);
v___x_1670_ = l_Lean_Meta_mkEqLikeNameFor(v_env_1668_, v_declName_1664_, v___x_1669_);
v___x_1671_ = 1;
v___x_1672_ = l_Lean_Environment_contains(v_env_1668_, v___x_1670_, v___x_1671_);
if (v___x_1672_ == 0)
{
lean_object* v___x_1673_; uint8_t v_tag_1674_; 
lean_dec(v___x_1670_);
lean_dec_ref(v_env_1668_);
lean_dec(v_declName_1664_);
v___x_1673_ = lean_box(0);
v_tag_1674_ = 0;
struct lean_results_1 _res = {v___x_1673_, v_tag_1674_};
return _res;
}
else
{
lean_object* v___x_1675_; lean_object* v___x_1676_; lean_object* v___x_1677_; lean_object* v___y_1678_; uint8_t v___y_1679_; 
v___x_1675_ = lean_unsigned_to_nat(1u);
v___x_1676_ = lean_mk_empty_array_with_capacity(v___x_1675_);
v___x_1677_ = lean_array_push(v___x_1676_, v___x_1670_);
lean_inc(v_declName_1664_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Eqns_0__Lean_Meta_alreadyGenerated_x3f_loop___redArg(v_declName_1664_, v_env_1668_, v___x_1675_, v___x_1677_);
v___y_1678_ = _res.v0;
v___y_1679_ = _res.v1;
}
if (v___y_1679_ == 0)
{
lean_object* v___y_1680_; uint8_t v___y_1681_; lean_object* v___x_1682_; uint8_t v_tag_1683_; 
lean_inc(v___y_1678_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms___redArg(v_declName_1664_, v___y_1678_, v_a_1665_);
v___y_1680_ = _res.v0;
v___y_1681_ = _res.v1;
}
lean_dec(v___y_1680_);
v___x_1682_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1682_, 0, v___y_1678_);
v_tag_1683_ = 0;
struct lean_results_1 _res = {v___x_1682_, v_tag_1683_};
return _res;
}
else
{
uint8_t v_tag_1684_; 
lean_dec(v_declName_1664_);
v_tag_1684_ = 1;
struct lean_results_1 _res = {v___y_1678_, v_tag_1684_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_alreadyGenerated_x3f___redArg___boxed(lean_object* v_declName_1685_, lean_object* v_a_1686_, lean_object* v_a_1687_){
_start:
{
lean_object* v_res_1688_; 
{
struct lean_results_1 _res = l_Lean_Meta_alreadyGenerated_x3f___redArg(v_declName_1685_, v_a_1686_);
v_res_1688_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1688_, 0, _res.v0);
}
lean_dec(v_a_1686_);
return v_res_1688_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_alreadyGenerated_x3f(lean_object* v_declName_1689_, lean_object* v_a_1690_, lean_object* v_a_1691_, lean_object* v_a_1692_, lean_object* v_a_1693_){
_start:
{
return l_Lean_Meta_alreadyGenerated_x3f___redArg(v_declName_1689_, v_a_1693_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_alreadyGenerated_x3f___boxed(lean_object* v_declName_1697_, lean_object* v_a_1698_, lean_object* v_a_1699_, lean_object* v_a_1700_, lean_object* v_a_1701_, lean_object* v_a_1702_){
_start:
{
lean_object* v_res_1703_; 
{
struct lean_results_1 _res = l_Lean_Meta_alreadyGenerated_x3f(v_declName_1697_, v_a_1698_, v_a_1699_, v_a_1700_, v_a_1701_);
v_res_1703_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1703_, 0, _res.v0);
}
lean_dec(v_a_1701_);
lean_dec_ref(v_a_1700_);
lean_dec(v_a_1699_);
lean_dec_ref(v_a_1698_);
return v_res_1703_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore_spec__1___redArg(lean_object* v_lctx_1704_, lean_object* v_localInsts_1705_, lean_object* v_x_1706_, lean_object* v___y_1707_, lean_object* v___y_1708_, lean_object* v___y_1709_, lean_object* v___y_1710_){
_start:
{
lean_object* v___y_1712_; uint8_t v___y_1713_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalContextImp(lean_box(0), v_lctx_1704_, v_localInsts_1705_, v_x_1706_, v___y_1707_, v___y_1708_, v___y_1709_, v___y_1710_);
v___y_1712_ = _res.v0;
v___y_1713_ = _res.v1;
}
if (v___y_1713_ == 0)
{
uint8_t v_tag_1714_; 
v_tag_1714_ = 0;
struct lean_results_1 _res = {v___y_1712_, v_tag_1714_};
return _res;
}
else
{
uint8_t v_tag_1715_; 
v_tag_1715_ = 1;
struct lean_results_1 _res = {v___y_1712_, v_tag_1715_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore_spec__1___redArg___boxed(lean_object* v_lctx_1716_, lean_object* v_localInsts_1717_, lean_object* v_x_1718_, lean_object* v___y_1719_, lean_object* v___y_1720_, lean_object* v___y_1721_, lean_object* v___y_1722_, lean_object* v___y_1723_){
_start:
{
lean_object* v_res_1724_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore_spec__1___redArg(v_lctx_1716_, v_localInsts_1717_, v_x_1718_, v___y_1719_, v___y_1720_, v___y_1721_, v___y_1722_);
v_res_1724_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1724_, 0, _res.v0);
}
lean_dec(v___y_1722_);
lean_dec_ref(v___y_1721_);
lean_dec(v___y_1720_);
lean_dec_ref(v___y_1719_);
return v_res_1724_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore_spec__1(lean_object* v_00_u03b1_1725_, lean_object* v_lctx_1726_, lean_object* v_localInsts_1727_, lean_object* v_x_1728_, lean_object* v___y_1729_, lean_object* v___y_1730_, lean_object* v___y_1731_, lean_object* v___y_1732_){
_start:
{
return l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore_spec__1___redArg(v_lctx_1726_, v_localInsts_1727_, v_x_1728_, v___y_1729_, v___y_1730_, v___y_1731_, v___y_1732_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore_spec__1___boxed(lean_object* v_00_u03b1_1736_, lean_object* v_lctx_1737_, lean_object* v_localInsts_1738_, lean_object* v_x_1739_, lean_object* v___y_1740_, lean_object* v___y_1741_, lean_object* v___y_1742_, lean_object* v___y_1743_, lean_object* v___y_1744_){
_start:
{
lean_object* v_res_1745_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore_spec__1(v_00_u03b1_1736_, v_lctx_1737_, v_localInsts_1738_, v_x_1739_, v___y_1740_, v___y_1741_, v___y_1742_, v___y_1743_);
v_res_1745_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1745_, 0, _res.v0);
}
lean_dec(v___y_1743_);
lean_dec_ref(v___y_1742_);
lean_dec(v___y_1741_);
lean_dec_ref(v___y_1740_);
return v_res_1745_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore_spec__0___redArg(lean_object* v_declName_1749_, lean_object* v_as_x27_1750_, lean_object* v_b_1751_, lean_object* v___y_1752_, lean_object* v___y_1753_, lean_object* v___y_1754_, lean_object* v___y_1755_){
_start:
{
if (!lean_is_scalar(v_as_x27_1750_))
{
lean_object* v_head_1758_; lean_object* v_tail_1759_; lean_object* v___x_1760_; lean_object* v___x_1761_; lean_object* v___x_1762_; 
lean_dec_ref(v_b_1751_);
v_head_1758_ = lean_ctor_get(v_as_x27_1750_, 0);
v_tail_1759_ = lean_ctor_get(v_as_x27_1750_, 1);
v___x_1760_ = lean_box(0);
v___x_1761_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore_spec__0___redArg___closed__0));
lean_inc(v_head_1758_);
lean_inc(v___y_1755_);
lean_inc_ref(v___y_1754_);
lean_inc(v___y_1753_);
lean_inc_ref(v___y_1752_);
lean_inc(v_declName_1749_);
v___x_1762_ = lean_apply_6(v_head_1758_, v_declName_1749_, v___y_1752_, v___y_1753_, v___y_1754_, v___y_1755_, lean_box(0));
if (lean_ptr_tag(v___x_1762_) == 0)
{
lean_object* v_a_1763_; lean_object* v___x_1765_; uint8_t v_isShared_1766_; uint8_t v_isSharedCheck_1777_; 
v_a_1763_ = lean_ctor_get(v___x_1762_, 0);
v_isSharedCheck_1777_ = !lean_is_exclusive(v___x_1762_);
if (v_isSharedCheck_1777_ == 0)
{
v___x_1765_ = v___x_1762_;
v_isShared_1766_ = v_isSharedCheck_1777_;
goto v_resetjp_1764_;
}
else
{
lean_inc(v_a_1763_);
lean_dec(v___x_1762_);
v___x_1765_ = lean_box(0);
v_isShared_1766_ = v_isSharedCheck_1777_;
goto v_resetjp_1764_;
}
v_resetjp_1764_:
{
if (lean_obj_tag(v_a_1763_) == 1)
{
lean_object* v_val_1767_; lean_object* v___y_1768_; uint8_t v___y_1769_; lean_object* v___x_1771_; 
v_val_1767_ = lean_ctor_get(v_a_1763_, 0);
lean_inc(v_val_1767_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms___redArg(v_declName_1749_, v_val_1767_, v___y_1755_);
v___y_1768_ = _res.v0;
v___y_1769_ = _res.v1;
}
lean_dec(v___y_1768_);
if (v_isShared_1766_ == 0)
{
lean_ctor_set_tag(v___x_1765_, 1);
v___x_1771_ = v___x_1765_;
goto v_reusejp_1770_;
}
else
{
lean_object* v_reuseFailAlloc_1774_; 
v_reuseFailAlloc_1774_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1774_, 0, v_a_1763_);
v___x_1771_ = v_reuseFailAlloc_1774_;
goto v_reusejp_1770_;
}
v_reusejp_1770_:
{
lean_object* v___x_1772_; uint8_t v_tag_1773_; 
v___x_1772_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1772_, 0, v___x_1771_);
lean_ctor_set(v___x_1772_, 1, v___x_1760_);
v_tag_1773_ = 0;
struct lean_results_1 _res = {v___x_1772_, v_tag_1773_};
return _res;
}
}
else
{
lean_del_object(v___x_1765_);
lean_dec(v_a_1763_);
v_as_x27_1750_ = v_tail_1759_;
v_b_1751_ = v___x_1761_;
goto _start;
}
}
}
else
{
lean_object* v_a_1778_; uint8_t v_tag_1779_; 
lean_dec(v_declName_1749_);
v_a_1778_ = lean_ctor_get(v___x_1762_, 0);
lean_inc(v_a_1778_);
lean_dec_ref_known(v___x_1762_, 1);
v_tag_1779_ = 1;
struct lean_results_1 _res = {v_a_1778_, v_tag_1779_};
return _res;
}
}
else
{
uint8_t v_tag_1757_; 
lean_dec(v_declName_1749_);
v_tag_1757_ = 0;
struct lean_results_1 _res = {v_b_1751_, v_tag_1757_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore_spec__0___redArg___boxed(lean_object* v_declName_1780_, lean_object* v_as_x27_1781_, lean_object* v_b_1782_, lean_object* v___y_1783_, lean_object* v___y_1784_, lean_object* v___y_1785_, lean_object* v___y_1786_, lean_object* v___y_1787_){
_start:
{
lean_object* v_res_1788_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore_spec__0___redArg(v_declName_1780_, v_as_x27_1781_, v_b_1782_, v___y_1783_, v___y_1784_, v___y_1785_, v___y_1786_);
v_res_1788_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1788_, 0, _res.v0);
}
lean_dec(v___y_1786_);
lean_dec_ref(v___y_1785_);
lean_dec(v___y_1784_);
lean_dec_ref(v___y_1783_);
lean_dec(v_as_x27_1781_);
return v_res_1788_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___lam__0(lean_object* v_declName_1789_, lean_object* v___y_1790_, lean_object* v___y_1791_, lean_object* v___y_1792_, lean_object* v___y_1793_){
_start:
{
lean_object* v___y_1795_; uint8_t v___y_1796_; 
lean_inc(v_declName_1789_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Eqns_0__Lean_Meta_shouldGenerateEqnThms(v_declName_1789_, v___y_1790_, v___y_1791_, v___y_1792_, v___y_1793_);
v___y_1795_ = _res.v0;
v___y_1796_ = _res.v1;
}
if (v___y_1796_ == 0)
{
uint8_t v___x_1797_; 
v___x_1797_ = lean_unbox(v___y_1795_);
lean_dec(v___y_1795_);
if (v___x_1797_ == 0)
{
lean_object* v___x_1798_; uint8_t v_tag_1799_; 
lean_dec(v_declName_1789_);
v___x_1798_ = lean_box(0);
v_tag_1799_ = 0;
struct lean_results_1 _res = {v___x_1798_, v_tag_1799_};
return _res;
}
else
{
lean_object* v___y_1800_; uint8_t v___y_1801_; 
lean_inc(v_declName_1789_);
{
struct lean_results_1 _res = l_Lean_Meta_alreadyGenerated_x3f___redArg(v_declName_1789_, v___y_1793_);
v___y_1800_ = _res.v0;
v___y_1801_ = _res.v1;
}
if (v___y_1801_ == 0)
{
if (lean_obj_tag(v___y_1800_) == 1)
{
lean_dec(v_declName_1789_);
struct lean_results_1 _res = {v___y_1800_, v___y_1801_};
return _res;
}
else
{
lean_object* v___x_1802_; lean_object* v___x_1803_; lean_object* v___x_1804_; lean_object* v___x_1805_; lean_object* v___y_1806_; uint8_t v___y_1807_; 
lean_dec(v___y_1800_);
v___x_1802_ = l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFnsRef;
v___x_1803_ = lean_st_ref_get(v___x_1802_);
v___x_1804_ = lean_box(0);
v___x_1805_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore_spec__0___redArg___closed__0));
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore_spec__0___redArg(v_declName_1789_, v___x_1803_, v___x_1805_, v___y_1790_, v___y_1791_, v___y_1792_, v___y_1793_);
v___y_1806_ = _res.v0;
v___y_1807_ = _res.v1;
}
lean_dec(v___x_1803_);
if (v___y_1807_ == 0)
{
lean_object* v_fst_1808_; 
v_fst_1808_ = lean_ctor_get(v___y_1806_, 0);
lean_inc(v_fst_1808_);
lean_dec(v___y_1806_);
if (!lean_is_scalar(v_fst_1808_))
{
lean_object* v_val_1810_; uint8_t v_tag_1811_; 
v_val_1810_ = lean_ctor_get(v_fst_1808_, 0);
lean_inc(v_val_1810_);
lean_dec_ref_known(v_fst_1808_, 1);
v_tag_1811_ = 0;
struct lean_results_1 _res = {v_val_1810_, v_tag_1811_};
return _res;
}
else
{
uint8_t v_tag_1809_; 
v_tag_1809_ = 0;
struct lean_results_1 _res = {v___x_1804_, v_tag_1809_};
return _res;
}
}
else
{
uint8_t v_tag_1812_; 
v_tag_1812_ = 1;
struct lean_results_1 _res = {v___y_1806_, v_tag_1812_};
return _res;
}
}
}
else
{
lean_dec(v_declName_1789_);
struct lean_results_1 _res = {v___y_1800_, v___y_1801_};
return _res;
}
}
}
else
{
uint8_t v_tag_1813_; 
lean_dec(v_declName_1789_);
v_tag_1813_ = 1;
struct lean_results_1 _res = {v___y_1795_, v_tag_1813_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___lam__0___boxed(lean_object* v_declName_1814_, lean_object* v___y_1815_, lean_object* v___y_1816_, lean_object* v___y_1817_, lean_object* v___y_1818_, lean_object* v___y_1819_){
_start:
{
lean_object* v_res_1820_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___lam__0(v_declName_1814_, v___y_1815_, v___y_1816_, v___y_1817_, v___y_1818_);
v_res_1820_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1820_, 0, _res.v0);
}
lean_dec(v___y_1818_);
lean_dec_ref(v___y_1817_);
lean_dec(v___y_1816_);
lean_dec_ref(v___y_1815_);
return v_res_1820_;
}
}
static lean_object* _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__0(void){
_start:
{
lean_object* v___x_1821_; lean_object* v___x_1822_; 
v___x_1821_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__0);
v___x_1822_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1822_, 0, v___x_1821_);
return v___x_1822_;
}
}
static lean_object* _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__1(void){
_start:
{
lean_object* v___x_1823_; lean_object* v___x_1824_; lean_object* v___x_1825_; lean_object* v___x_1826_; 
v___x_1823_ = lean_box(1);
v___x_1824_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__4);
v___x_1825_ = lean_obj_once(&l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__0, &l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__0_once, _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__0);
v___x_1826_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1826_, 0, v___x_1825_);
lean_ctor_set(v___x_1826_, 1, v___x_1824_);
lean_ctor_set(v___x_1826_, 2, v___x_1823_);
return v___x_1826_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore(lean_object* v_declName_1829_, lean_object* v_a_1830_, lean_object* v_a_1831_, lean_object* v_a_1832_, lean_object* v_a_1833_){
_start:
{
lean_object* v___f_1835_; lean_object* v___x_1836_; lean_object* v___x_1837_; 
v___f_1835_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___lam__0___boxed), 6, 1);
lean_closure_set(v___f_1835_, 0, v_declName_1829_);
v___x_1836_ = lean_obj_once(&l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__1, &l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__1_once, _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__1);
v___x_1837_ = ((lean_object*)(l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__2));
return l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore_spec__1___redArg(v___x_1836_, v___x_1837_, v___f_1835_, v_a_1830_, v_a_1831_, v_a_1832_, v_a_1833_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___boxed(lean_object* v_declName_1840_, lean_object* v_a_1841_, lean_object* v_a_1842_, lean_object* v_a_1843_, lean_object* v_a_1844_, lean_object* v_a_1845_){
_start:
{
lean_object* v_res_1846_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore(v_declName_1840_, v_a_1841_, v_a_1842_, v_a_1843_, v_a_1844_);
v_res_1846_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1846_, 0, _res.v0);
}
lean_dec(v_a_1844_);
lean_dec_ref(v_a_1843_);
lean_dec(v_a_1842_);
lean_dec_ref(v_a_1841_);
return v_res_1846_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore_spec__0(lean_object* v_declName_1847_, lean_object* v_as_1848_, lean_object* v_as_x27_1849_, lean_object* v_b_1850_, lean_object* v_a_1851_, lean_object* v___y_1852_, lean_object* v___y_1853_, lean_object* v___y_1854_, lean_object* v___y_1855_){
_start:
{
return l_List_forIn_x27_loop___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore_spec__0___redArg(v_declName_1847_, v_as_x27_1849_, v_b_1850_, v___y_1852_, v___y_1853_, v___y_1854_, v___y_1855_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore_spec__0___boxed(lean_object* v_declName_1859_, lean_object* v_as_1860_, lean_object* v_as_x27_1861_, lean_object* v_b_1862_, lean_object* v_a_1863_, lean_object* v___y_1864_, lean_object* v___y_1865_, lean_object* v___y_1866_, lean_object* v___y_1867_, lean_object* v___y_1868_){
_start:
{
lean_object* v_res_1869_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore_spec__0(v_declName_1859_, v_as_1860_, v_as_x27_1861_, v_b_1862_, v_a_1863_, v___y_1864_, v___y_1865_, v___y_1866_, v___y_1867_);
v_res_1869_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1869_, 0, _res.v0);
}
lean_dec(v___y_1867_);
lean_dec_ref(v___y_1866_);
lean_dec(v___y_1865_);
lean_dec_ref(v___y_1864_);
lean_dec(v_as_x27_1861_);
lean_dec(v_as_1860_);
return v_res_1869_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getEqnsFor_x3f(lean_object* v_declName_1870_, lean_object* v_a_1871_, lean_object* v_a_1872_, lean_object* v_a_1873_, lean_object* v_a_1874_){
_start:
{
lean_object* v___x_1876_; lean_object* v___x_1877_; lean_object* v___x_1878_; lean_object* v___x_1879_; lean_object* v___x_1880_; lean_object* v___x_1881_; 
v___x_1876_ = lean_unsigned_to_nat(32u);
v___x_1877_ = lean_mk_empty_array_with_capacity(v___x_1876_);
lean_dec_ref(v___x_1877_);
v___x_1878_ = lean_obj_once(&l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__1, &l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__1_once, _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__1);
v___x_1879_ = ((lean_object*)(l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__2));
lean_inc(v_declName_1870_);
v___x_1880_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___boxed), 6, 1);
lean_closure_set(v___x_1880_, 0, v_declName_1870_);
v___x_1881_ = lean_alloc_closure((void*)(l_Lean_Meta_withEqnOptions___boxed), 8, 3);
lean_closure_set(v___x_1881_, 0, lean_box(0));
lean_closure_set(v___x_1881_, 1, v_declName_1870_);
lean_closure_set(v___x_1881_, 2, v___x_1880_);
return l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore_spec__1___redArg(v___x_1878_, v___x_1879_, v___x_1881_, v_a_1871_, v_a_1872_, v_a_1873_, v_a_1874_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getEqnsFor_x3f___boxed(lean_object* v_declName_1884_, lean_object* v_a_1885_, lean_object* v_a_1886_, lean_object* v_a_1887_, lean_object* v_a_1888_, lean_object* v_a_1889_){
_start:
{
lean_object* v_res_1890_; 
{
struct lean_results_1 _res = l_Lean_Meta_getEqnsFor_x3f(v_declName_1884_, v_a_1885_, v_a_1886_, v_a_1887_, v_a_1888_);
v_res_1890_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1890_, 0, _res.v0);
}
lean_dec(v_a_1888_);
lean_dec_ref(v_a_1887_);
lean_dec(v_a_1886_);
lean_dec_ref(v_a_1885_);
return v_res_1890_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Meta_saveEqnAffectingOptions_spec__0(lean_object* v_opts_1891_, lean_object* v_opt_1892_){
_start:
{
lean_object* v_name_1893_; lean_object* v_defValue_1894_; lean_object* v_map_1895_; lean_object* v___x_1896_; 
v_name_1893_ = lean_ctor_get(v_opt_1892_, 0);
v_defValue_1894_ = lean_ctor_get(v_opt_1892_, 1);
v_map_1895_ = lean_ctor_get(v_opts_1891_, 0);
v___x_1896_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1895_, v_name_1893_);
if (!lean_is_scalar(v___x_1896_))
{
lean_object* v_val_1898_; 
v_val_1898_ = lean_ctor_get(v___x_1896_, 0);
lean_inc(v_val_1898_);
lean_dec_ref_known(v___x_1896_, 1);
if (lean_obj_tag(v_val_1898_) == 1)
{
uint8_t v_v_1899_; 
v_v_1899_ = lean_ctor_get_uint8(v_val_1898_, 0);
lean_dec_ref_known(v_val_1898_, 0);
return v_v_1899_;
}
else
{
uint8_t v___x_1900_; 
lean_dec(v_val_1898_);
v___x_1900_ = lean_unbox(v_defValue_1894_);
return v___x_1900_;
}
}
else
{
uint8_t v___x_1897_; 
v___x_1897_ = lean_unbox(v_defValue_1894_);
return v___x_1897_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_saveEqnAffectingOptions_spec__0___boxed(lean_object* v_opts_1901_, lean_object* v_opt_1902_){
_start:
{
uint8_t v_res_1903_; lean_object* v_r_1904_; 
v_res_1903_ = l_Lean_Option_get___at___00Lean_Meta_saveEqnAffectingOptions_spec__0(v_opts_1901_, v_opt_1902_);
lean_dec_ref(v_opt_1902_);
lean_dec_ref(v_opts_1901_);
v_r_1904_ = lean_box(v_res_1903_);
return v_r_1904_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_saveEqnAffectingOptions_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_1905_; lean_object* v___x_1906_; 
v___x_1905_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__0);
v___x_1906_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1906_, 0, v___x_1905_);
return v___x_1906_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_saveEqnAffectingOptions_spec__3___redArg(){
_start:
{
lean_object* v___x_1908_; 
v___x_1908_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_saveEqnAffectingOptions_spec__3___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_saveEqnAffectingOptions_spec__3___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_saveEqnAffectingOptions_spec__3___redArg___closed__0);
return v___x_1908_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_saveEqnAffectingOptions_spec__3___redArg___boxed(lean_object* v___dummy_1909_){
_start:
{
lean_object* v_res_1910_; 
v_res_1910_ = l_Lean_PersistentHashMap_empty___at___00Lean_Meta_saveEqnAffectingOptions_spec__3___redArg();
return v_res_1910_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_saveEqnAffectingOptions_spec__3___closed__0(void){
_start:
{
lean_object* v___x_1911_; 
v___x_1911_ = l_Lean_PersistentHashMap_empty___at___00Lean_Meta_saveEqnAffectingOptions_spec__3___redArg();
return v___x_1911_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_saveEqnAffectingOptions_spec__3(lean_object* v_00_u03b2_1912_){
_start:
{
lean_object* v___x_1913_; 
v___x_1913_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_saveEqnAffectingOptions_spec__3___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_saveEqnAffectingOptions_spec__3___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_saveEqnAffectingOptions_spec__3___closed__0);
return v___x_1913_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_saveEqnAffectingOptions_spec__1___redArg(lean_object* v___x_1914_, lean_object* v_as_1915_, size_t v_sz_1916_, size_t v_i_1917_, lean_object* v_b_1918_){
_start:
{
lean_object* v_a_1921_; uint8_t v___x_1926_; 
v___x_1926_ = lean_usize_dec_lt(v_i_1917_, v_sz_1916_);
if (v___x_1926_ == 0)
{
uint8_t v_tag_1927_; 
v_tag_1927_ = 0;
struct lean_results_1 _res = {v_b_1918_, v_tag_1927_};
return _res;
}
else
{
lean_object* v_a_1928_; lean_object* v_name_1929_; lean_object* v_defValue_1930_; uint8_t v___x_1931_; lean_object* v___x_1933_; uint8_t v_isShared_1934_; uint8_t v_isSharedCheck_1942_; 
v_a_1928_ = lean_array_uget(v_as_1915_, v_i_1917_);
v_name_1929_ = lean_ctor_get(v_a_1928_, 0);
lean_inc(v_name_1929_);
v_defValue_1930_ = lean_ctor_get(v_a_1928_, 1);
lean_inc(v_defValue_1930_);
v___x_1931_ = l_Lean_Option_get___at___00Lean_Meta_saveEqnAffectingOptions_spec__0(v___x_1914_, v_a_1928_);
v_isSharedCheck_1942_ = !lean_is_exclusive(v_a_1928_);
if (v_isSharedCheck_1942_ == 0)
{
lean_object* v_unused_1943_; lean_object* v_unused_1944_; 
v_unused_1943_ = lean_ctor_get(v_a_1928_, 1);
lean_dec(v_unused_1943_);
v_unused_1944_ = lean_ctor_get(v_a_1928_, 0);
lean_dec(v_unused_1944_);
v___x_1933_ = v_a_1928_;
v_isShared_1934_ = v_isSharedCheck_1942_;
goto v_resetjp_1932_;
}
else
{
lean_dec(v_a_1928_);
v___x_1933_ = lean_box(0);
v_isShared_1934_ = v_isSharedCheck_1942_;
goto v_resetjp_1932_;
}
v_resetjp_1932_:
{
uint8_t v___x_1941_; 
v___x_1941_ = lean_unbox(v_defValue_1930_);
lean_dec(v_defValue_1930_);
if (v___x_1941_ == 0)
{
if (v___x_1931_ == 0)
{
lean_del_object(v___x_1933_);
lean_dec(v_name_1929_);
v_a_1921_ = v_b_1918_;
goto v___jp_1920_;
}
else
{
goto v___jp_1935_;
}
}
else
{
if (v___x_1931_ == 0)
{
goto v___jp_1935_;
}
else
{
lean_del_object(v___x_1933_);
lean_dec(v_name_1929_);
v_a_1921_ = v_b_1918_;
goto v___jp_1920_;
}
}
v___jp_1935_:
{
lean_object* v___x_1936_; lean_object* v___x_1938_; 
v___x_1936_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_1936_, 0, v___x_1931_);
if (v_isShared_1934_ == 0)
{
lean_ctor_set(v___x_1933_, 1, v___x_1936_);
v___x_1938_ = v___x_1933_;
goto v_reusejp_1937_;
}
else
{
lean_object* v_reuseFailAlloc_1940_; 
v_reuseFailAlloc_1940_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1940_, 0, v_name_1929_);
lean_ctor_set(v_reuseFailAlloc_1940_, 1, v___x_1936_);
v___x_1938_ = v_reuseFailAlloc_1940_;
goto v_reusejp_1937_;
}
v_reusejp_1937_:
{
lean_object* v___x_1939_; 
v___x_1939_ = lean_array_push(v_b_1918_, v___x_1938_);
v_a_1921_ = v___x_1939_;
goto v___jp_1920_;
}
}
}
}
v___jp_1920_:
{
size_t v___x_1922_; size_t v___x_1923_; 
v___x_1922_ = ((size_t)1ULL);
v___x_1923_ = lean_usize_add(v_i_1917_, v___x_1922_);
v_i_1917_ = v___x_1923_;
v_b_1918_ = v_a_1921_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_saveEqnAffectingOptions_spec__1___redArg___boxed(lean_object* v___x_1945_, lean_object* v_as_1946_, lean_object* v_sz_1947_, lean_object* v_i_1948_, lean_object* v_b_1949_, lean_object* v___y_1950_){
_start:
{
size_t v_sz_boxed_1951_; size_t v_i_boxed_1952_; lean_object* v_res_1953_; 
v_sz_boxed_1951_ = lean_unbox_usize(v_sz_1947_);
lean_dec(v_sz_1947_);
v_i_boxed_1952_ = lean_unbox_usize(v_i_1948_);
lean_dec(v_i_1948_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_saveEqnAffectingOptions_spec__1___redArg(v___x_1945_, v_as_1946_, v_sz_boxed_1951_, v_i_boxed_1952_, v_b_1949_);
v_res_1953_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1953_, 0, _res.v0);
}
lean_dec_ref(v_as_1946_);
lean_dec_ref(v___x_1945_);
return v_res_1953_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_saveEqnAffectingOptions_spec__4_spec__5(lean_object* v_msgData_1954_, lean_object* v___y_1955_, lean_object* v___y_1956_, lean_object* v___y_1957_, lean_object* v___y_1958_){
_start:
{
lean_object* v___x_1960_; lean_object* v_env_1961_; uint8_t v___x_1962_; lean_object* v_env_1963_; lean_object* v___x_1964_; lean_object* v_toCold_1965_; lean_object* v_mctx_1966_; lean_object* v_lctx_1967_; lean_object* v_options_1968_; lean_object* v___x_1969_; lean_object* v___x_1970_; uint8_t v_tag_1971_; 
v___x_1960_ = lean_st_ref_get(v___y_1958_);
v_env_1961_ = lean_ctor_get(v___x_1960_, 0);
lean_inc_ref(v_env_1961_);
lean_dec(v___x_1960_);
v___x_1962_ = 0;
v_env_1963_ = l_Lean_Environment_setRecordingDeps(v_env_1961_, v___x_1962_);
v___x_1964_ = lean_st_ref_get(v___y_1956_);
v_toCold_1965_ = lean_ctor_get(v___y_1957_, 0);
v_mctx_1966_ = lean_ctor_get(v___x_1964_, 0);
lean_inc_ref(v_mctx_1966_);
lean_dec(v___x_1964_);
v_lctx_1967_ = lean_ctor_get(v___y_1955_, 2);
v_options_1968_ = lean_ctor_get(v_toCold_1965_, 2);
lean_inc_ref(v_options_1968_);
lean_inc_ref(v_lctx_1967_);
v___x_1969_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1969_, 0, v_env_1963_);
lean_ctor_set(v___x_1969_, 1, v_mctx_1966_);
lean_ctor_set(v___x_1969_, 2, v_lctx_1967_);
lean_ctor_set(v___x_1969_, 3, v_options_1968_);
v___x_1970_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1970_, 0, v___x_1969_);
lean_ctor_set(v___x_1970_, 1, v_msgData_1954_);
v_tag_1971_ = 0;
struct lean_results_1 _res = {v___x_1970_, v_tag_1971_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_saveEqnAffectingOptions_spec__4_spec__5___boxed(lean_object* v_msgData_1972_, lean_object* v___y_1973_, lean_object* v___y_1974_, lean_object* v___y_1975_, lean_object* v___y_1976_, lean_object* v___y_1977_){
_start:
{
lean_object* v_res_1978_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_saveEqnAffectingOptions_spec__4_spec__5(v_msgData_1972_, v___y_1973_, v___y_1974_, v___y_1975_, v___y_1976_);
v_res_1978_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1978_, 0, _res.v0);
}
lean_dec(v___y_1976_);
lean_dec_ref(v___y_1975_);
lean_dec(v___y_1974_);
lean_dec_ref(v___y_1973_);
return v_res_1978_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_saveEqnAffectingOptions_spec__4(lean_object* v_cls_1982_, lean_object* v_msg_1983_, lean_object* v___y_1984_, lean_object* v___y_1985_, lean_object* v___y_1986_, lean_object* v___y_1987_){
_start:
{
lean_object* v_ref_1989_; lean_object* v___y_1990_; uint8_t v___y_1991_; lean_object* v___x_1992_; lean_object* v_traceState_1993_; lean_object* v_env_1994_; lean_object* v_nextMacroScope_1995_; lean_object* v_ngen_1996_; lean_object* v_auxDeclNGen_1997_; lean_object* v_cache_1998_; lean_object* v_recordedDeps_1999_; lean_object* v_messages_2000_; lean_object* v_infoState_2001_; lean_object* v_snapshotTasks_2002_; lean_object* v___x_2004_; uint8_t v_isShared_2005_; uint8_t v_isSharedCheck_2030_; 
v_ref_1989_ = lean_ctor_get(v___y_1986_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_saveEqnAffectingOptions_spec__4_spec__5(v_msg_1983_, v___y_1984_, v___y_1985_, v___y_1986_, v___y_1987_);
v___y_1990_ = _res.v0;
v___y_1991_ = _res.v1;
}
v___x_1992_ = lean_st_ref_take(v___y_1987_);
v_traceState_1993_ = lean_ctor_get(v___x_1992_, 4);
v_env_1994_ = lean_ctor_get(v___x_1992_, 0);
v_nextMacroScope_1995_ = lean_ctor_get(v___x_1992_, 1);
v_ngen_1996_ = lean_ctor_get(v___x_1992_, 2);
v_auxDeclNGen_1997_ = lean_ctor_get(v___x_1992_, 3);
v_cache_1998_ = lean_ctor_get(v___x_1992_, 5);
v_recordedDeps_1999_ = lean_ctor_get(v___x_1992_, 6);
v_messages_2000_ = lean_ctor_get(v___x_1992_, 7);
v_infoState_2001_ = lean_ctor_get(v___x_1992_, 8);
v_snapshotTasks_2002_ = lean_ctor_get(v___x_1992_, 9);
v_isSharedCheck_2030_ = !lean_is_exclusive(v___x_1992_);
if (v_isSharedCheck_2030_ == 0)
{
v___x_2004_ = v___x_1992_;
v_isShared_2005_ = v_isSharedCheck_2030_;
goto v_resetjp_2003_;
}
else
{
lean_inc(v_snapshotTasks_2002_);
lean_inc(v_infoState_2001_);
lean_inc(v_messages_2000_);
lean_inc(v_recordedDeps_1999_);
lean_inc(v_cache_1998_);
lean_inc(v_traceState_1993_);
lean_inc(v_auxDeclNGen_1997_);
lean_inc(v_ngen_1996_);
lean_inc(v_nextMacroScope_1995_);
lean_inc(v_env_1994_);
lean_dec(v___x_1992_);
v___x_2004_ = lean_box(0);
v_isShared_2005_ = v_isSharedCheck_2030_;
goto v_resetjp_2003_;
}
v_resetjp_2003_:
{
uint64_t v_tid_2006_; lean_object* v_traces_2007_; lean_object* v___x_2009_; uint8_t v_isShared_2010_; uint8_t v_isSharedCheck_2029_; 
v_tid_2006_ = lean_ctor_get_uint64(v_traceState_1993_, sizeof(void*)*1);
v_traces_2007_ = lean_ctor_get(v_traceState_1993_, 0);
v_isSharedCheck_2029_ = !lean_is_exclusive(v_traceState_1993_);
if (v_isSharedCheck_2029_ == 0)
{
v___x_2009_ = v_traceState_1993_;
v_isShared_2010_ = v_isSharedCheck_2029_;
goto v_resetjp_2008_;
}
else
{
lean_inc(v_traces_2007_);
lean_dec(v_traceState_1993_);
v___x_2009_ = lean_box(0);
v_isShared_2010_ = v_isSharedCheck_2029_;
goto v_resetjp_2008_;
}
v_resetjp_2008_:
{
lean_object* v___x_2011_; lean_object* v___x_2012_; double v___x_2013_; uint8_t v___x_2014_; lean_object* v___x_2015_; lean_object* v___x_2016_; lean_object* v___x_2017_; lean_object* v___x_2018_; lean_object* v___x_2019_; lean_object* v___x_2020_; lean_object* v___x_2022_; 
v___x_2011_ = lean_box(0);
v___x_2012_ = lean_box(0);
v___x_2013_ = lean_float_of_bits(0ULL);
v___x_2014_ = 0;
v___x_2015_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_saveEqnAffectingOptions_spec__4___closed__0));
v___x_2016_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_2016_, 0, v_cls_1982_);
lean_ctor_set(v___x_2016_, 1, v___x_2012_);
lean_ctor_set(v___x_2016_, 2, v___x_2015_);
lean_ctor_set_float(v___x_2016_, sizeof(void*)*3, v___x_2013_);
lean_ctor_set_float(v___x_2016_, sizeof(void*)*3 + 8, v___x_2013_);
lean_ctor_set_uint8(v___x_2016_, sizeof(void*)*3 + 16, v___x_2014_);
v___x_2017_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_saveEqnAffectingOptions_spec__4___closed__1));
v___x_2018_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_2018_, 0, v___x_2016_);
lean_ctor_set(v___x_2018_, 1, v___y_1990_);
lean_ctor_set(v___x_2018_, 2, v___x_2017_);
lean_inc(v_ref_1989_);
v___x_2019_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2019_, 0, v_ref_1989_);
lean_ctor_set(v___x_2019_, 1, v___x_2018_);
v___x_2020_ = l_Lean_PersistentArray_push___redArg(v_traces_2007_, v___x_2019_);
if (v_isShared_2010_ == 0)
{
lean_ctor_set(v___x_2009_, 0, v___x_2020_);
v___x_2022_ = v___x_2009_;
goto v_reusejp_2021_;
}
else
{
lean_object* v_reuseFailAlloc_2028_; 
v_reuseFailAlloc_2028_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2028_, 0, v___x_2020_);
lean_ctor_set_uint64(v_reuseFailAlloc_2028_, sizeof(void*)*1, v_tid_2006_);
v___x_2022_ = v_reuseFailAlloc_2028_;
goto v_reusejp_2021_;
}
v_reusejp_2021_:
{
lean_object* v___x_2024_; 
if (v_isShared_2005_ == 0)
{
lean_ctor_set(v___x_2004_, 4, v___x_2022_);
v___x_2024_ = v___x_2004_;
goto v_reusejp_2023_;
}
else
{
lean_object* v_reuseFailAlloc_2027_; 
v_reuseFailAlloc_2027_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2027_, 0, v_env_1994_);
lean_ctor_set(v_reuseFailAlloc_2027_, 1, v_nextMacroScope_1995_);
lean_ctor_set(v_reuseFailAlloc_2027_, 2, v_ngen_1996_);
lean_ctor_set(v_reuseFailAlloc_2027_, 3, v_auxDeclNGen_1997_);
lean_ctor_set(v_reuseFailAlloc_2027_, 4, v___x_2022_);
lean_ctor_set(v_reuseFailAlloc_2027_, 5, v_cache_1998_);
lean_ctor_set(v_reuseFailAlloc_2027_, 6, v_recordedDeps_1999_);
lean_ctor_set(v_reuseFailAlloc_2027_, 7, v_messages_2000_);
lean_ctor_set(v_reuseFailAlloc_2027_, 8, v_infoState_2001_);
lean_ctor_set(v_reuseFailAlloc_2027_, 9, v_snapshotTasks_2002_);
v___x_2024_ = v_reuseFailAlloc_2027_;
goto v_reusejp_2023_;
}
v_reusejp_2023_:
{
lean_object* v___x_2025_; uint8_t v_tag_2026_; 
v___x_2025_ = lean_st_ref_put(v___y_1987_, v___x_2024_);
v_tag_2026_ = 0;
struct lean_results_1 _res = {v___x_2011_, v_tag_2026_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_saveEqnAffectingOptions_spec__4___boxed(lean_object* v_cls_2031_, lean_object* v_msg_2032_, lean_object* v___y_2033_, lean_object* v___y_2034_, lean_object* v___y_2035_, lean_object* v___y_2036_, lean_object* v___y_2037_){
_start:
{
lean_object* v_res_2038_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_saveEqnAffectingOptions_spec__4(v_cls_2031_, v_msg_2032_, v___y_2033_, v___y_2034_, v___y_2035_, v___y_2036_);
v_res_2038_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2038_, 0, _res.v0);
}
lean_dec(v___y_2036_);
lean_dec_ref(v___y_2035_);
lean_dec(v___y_2034_);
lean_dec_ref(v___y_2033_);
return v_res_2038_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_saveEqnAffectingOptions_spec__2_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_2039_; lean_object* v___x_2040_; 
v___x_2039_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__0);
v___x_2040_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2040_, 0, v___x_2039_);
return v___x_2040_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_saveEqnAffectingOptions_spec__2_spec__2___redArg(){
_start:
{
lean_object* v___x_2042_; 
v___x_2042_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_saveEqnAffectingOptions_spec__2_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_saveEqnAffectingOptions_spec__2_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_saveEqnAffectingOptions_spec__2_spec__2___redArg___closed__0);
return v___x_2042_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_saveEqnAffectingOptions_spec__2_spec__2___redArg___boxed(lean_object* v___dummy_2043_){
_start:
{
lean_object* v_res_2044_; 
v_res_2044_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_saveEqnAffectingOptions_spec__2_spec__2___redArg();
return v_res_2044_;
}
}
static size_t _init_l_Lean_Meta_saveEqnAffectingOptions___closed__1(void){
_start:
{
lean_object* v___x_2047_; size_t v_sz_2048_; 
v___x_2047_ = l_Lean_Meta_eqnAffectingOptions;
v_sz_2048_ = lean_array_size(v___x_2047_);
return v_sz_2048_;
}
}
static lean_object* _init_l_Lean_Meta_saveEqnAffectingOptions___closed__2(void){
_start:
{
lean_object* v___x_2049_; 
v___x_2049_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_saveEqnAffectingOptions_spec__2_spec__2___redArg();
return v___x_2049_;
}
}
static lean_object* _init_l_Lean_Meta_saveEqnAffectingOptions___closed__3(void){
_start:
{
lean_object* v___x_2050_; lean_object* v___x_2051_; 
v___x_2050_ = lean_obj_once(&l_Lean_Meta_withEqnOptions___redArg___closed__0, &l_Lean_Meta_withEqnOptions___redArg___closed__0_once, _init_l_Lean_Meta_withEqnOptions___redArg___closed__0);
v___x_2051_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2051_, 0, v___x_2050_);
lean_ctor_set(v___x_2051_, 1, v___x_2050_);
return v___x_2051_;
}
}
static lean_object* _init_l_Lean_Meta_saveEqnAffectingOptions___closed__4(void){
_start:
{
lean_object* v___x_2052_; lean_object* v___x_2053_; lean_object* v___x_2054_; 
v___x_2052_ = lean_unsigned_to_nat(0u);
v___x_2053_ = lean_obj_once(&l_Lean_Meta_withEqnOptions___redArg___closed__0, &l_Lean_Meta_withEqnOptions___redArg___closed__0_once, _init_l_Lean_Meta_withEqnOptions___redArg___closed__0);
v___x_2054_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2054_, 0, v___x_2053_);
lean_ctor_set(v___x_2054_, 1, v___x_2053_);
lean_ctor_set(v___x_2054_, 2, v___x_2052_);
return v___x_2054_;
}
}
static lean_object* _init_l_Lean_Meta_saveEqnAffectingOptions___closed__5(void){
_start:
{
lean_object* v___x_2055_; lean_object* v___x_2056_; 
v___x_2055_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_saveEqnAffectingOptions_spec__3___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_saveEqnAffectingOptions_spec__3___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_saveEqnAffectingOptions_spec__3___closed__0);
v___x_2056_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2056_, 0, v___x_2055_);
lean_ctor_set(v___x_2056_, 1, v___x_2055_);
return v___x_2056_;
}
}
static lean_object* _init_l_Lean_Meta_saveEqnAffectingOptions___closed__6(void){
_start:
{
lean_object* v___x_2057_; lean_object* v___x_2058_; lean_object* v___x_2059_; lean_object* v___x_2060_; lean_object* v___x_2061_; lean_object* v___x_2062_; lean_object* v___x_2063_; 
v___x_2057_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_saveEqnAffectingOptions_spec__3___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_saveEqnAffectingOptions_spec__3___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_saveEqnAffectingOptions_spec__3___closed__0);
v___x_2058_ = lean_obj_once(&l_Lean_Meta_saveEqnAffectingOptions___closed__5, &l_Lean_Meta_saveEqnAffectingOptions___closed__5_once, _init_l_Lean_Meta_saveEqnAffectingOptions___closed__5);
v___x_2059_ = lean_obj_once(&l_Lean_Meta_saveEqnAffectingOptions___closed__4, &l_Lean_Meta_saveEqnAffectingOptions___closed__4_once, _init_l_Lean_Meta_saveEqnAffectingOptions___closed__4);
v___x_2060_ = lean_obj_once(&l_Lean_Meta_saveEqnAffectingOptions___closed__3, &l_Lean_Meta_saveEqnAffectingOptions___closed__3_once, _init_l_Lean_Meta_saveEqnAffectingOptions___closed__3);
v___x_2061_ = lean_obj_once(&l_Lean_Meta_withEqnOptions___redArg___closed__0, &l_Lean_Meta_withEqnOptions___redArg___closed__0_once, _init_l_Lean_Meta_withEqnOptions___redArg___closed__0);
v___x_2062_ = lean_obj_once(&l_Lean_Meta_saveEqnAffectingOptions___closed__2, &l_Lean_Meta_saveEqnAffectingOptions___closed__2_once, _init_l_Lean_Meta_saveEqnAffectingOptions___closed__2);
v___x_2063_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_2063_, 0, v___x_2062_);
lean_ctor_set(v___x_2063_, 1, v___x_2061_);
lean_ctor_set(v___x_2063_, 2, v___x_2060_);
lean_ctor_set(v___x_2063_, 3, v___x_2061_);
lean_ctor_set(v___x_2063_, 4, v___x_2061_);
lean_ctor_set(v___x_2063_, 5, v___x_2061_);
lean_ctor_set(v___x_2063_, 6, v___x_2059_);
lean_ctor_set(v___x_2063_, 7, v___x_2058_);
lean_ctor_set(v___x_2063_, 8, v___x_2057_);
return v___x_2063_;
}
}
static lean_object* _init_l_Lean_Meta_saveEqnAffectingOptions___closed__10(void){
_start:
{
lean_object* v___x_2070_; lean_object* v___x_2071_; lean_object* v___x_2072_; 
v___x_2070_ = ((lean_object*)(l_Lean_Meta_saveEqnAffectingOptions___closed__9));
v___x_2071_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_withEqnOptions_spec__2___closed__1));
v___x_2072_ = l_Lean_Name_append(v___x_2071_, v___x_2070_);
return v___x_2072_;
}
}
static lean_object* _init_l_Lean_Meta_saveEqnAffectingOptions___closed__12(void){
_start:
{
lean_object* v___x_2074_; lean_object* v___x_2075_; 
v___x_2074_ = ((lean_object*)(l_Lean_Meta_saveEqnAffectingOptions___closed__11));
v___x_2075_ = l_Lean_stringToMessageData(v___x_2074_);
return v___x_2075_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_saveEqnAffectingOptions(lean_object* v_declName_2076_, lean_object* v_a_2077_, lean_object* v_a_2078_, lean_object* v_a_2079_, lean_object* v_a_2080_){
_start:
{
lean_object* v___x_2082_; lean_object* v___x_2083_; lean_object* v___x_2084_; lean_object* v___x_2085_; size_t v_sz_2086_; size_t v___x_2087_; lean_object* v___y_2088_; uint8_t v___y_2089_; 
v___x_2082_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_2079_);
v___x_2083_ = lean_unsigned_to_nat(0u);
v___x_2084_ = ((lean_object*)(l_Lean_Meta_saveEqnAffectingOptions___closed__0));
v___x_2085_ = l_Lean_Meta_eqnAffectingOptions;
v_sz_2086_ = lean_usize_once(&l_Lean_Meta_saveEqnAffectingOptions___closed__1, &l_Lean_Meta_saveEqnAffectingOptions___closed__1_once, _init_l_Lean_Meta_saveEqnAffectingOptions___closed__1);
v___x_2087_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_saveEqnAffectingOptions_spec__1___redArg(v___x_2082_, v___x_2085_, v_sz_2086_, v___x_2087_, v___x_2084_);
v___y_2088_ = _res.v0;
v___y_2089_ = _res.v1;
}
lean_dec_ref(v___x_2082_);
if (v___y_2089_ == 0)
{
lean_object* v___x_2090_; uint8_t v___x_2091_; lean_object* v___y_2093_; lean_object* v___y_2094_; 
v___x_2090_ = lean_array_get_size(v___y_2088_);
v___x_2091_ = lean_nat_dec_eq(v___x_2090_, v___x_2083_);
if (v___x_2091_ == 0)
{
lean_object* v_toCold_2134_; lean_object* v_options_2135_; uint8_t v_hasTrace_2136_; 
v_toCold_2134_ = lean_ctor_get(v_a_2079_, 0);
v_options_2135_ = lean_ctor_get(v_toCold_2134_, 2);
v_hasTrace_2136_ = lean_ctor_get_uint8(v_options_2135_, sizeof(void*)*1);
if (v_hasTrace_2136_ == 0)
{
v___y_2093_ = v_a_2078_;
v___y_2094_ = v_a_2080_;
goto v___jp_2092_;
}
else
{
lean_object* v_inheritedTraceOptions_2137_; lean_object* v___x_2138_; lean_object* v___x_2139_; uint8_t v___x_2140_; 
v_inheritedTraceOptions_2137_ = lean_ctor_get(v_toCold_2134_, 11);
v___x_2138_ = ((lean_object*)(l_Lean_Meta_saveEqnAffectingOptions___closed__9));
v___x_2139_ = lean_obj_once(&l_Lean_Meta_saveEqnAffectingOptions___closed__10, &l_Lean_Meta_saveEqnAffectingOptions___closed__10_once, _init_l_Lean_Meta_saveEqnAffectingOptions___closed__10);
v___x_2140_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2137_, v_options_2135_, v___x_2139_);
if (v___x_2140_ == 0)
{
v___y_2093_ = v_a_2078_;
v___y_2094_ = v_a_2080_;
goto v___jp_2092_;
}
else
{
lean_object* v___x_2141_; lean_object* v___x_2142_; lean_object* v___x_2143_; lean_object* v___y_2144_; uint8_t v___y_2145_; 
v___x_2141_ = lean_obj_once(&l_Lean_Meta_saveEqnAffectingOptions___closed__12, &l_Lean_Meta_saveEqnAffectingOptions___closed__12_once, _init_l_Lean_Meta_saveEqnAffectingOptions___closed__12);
lean_inc(v_declName_2076_);
v___x_2142_ = l_Lean_MessageData_ofName(v_declName_2076_);
v___x_2143_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2143_, 0, v___x_2141_);
lean_ctor_set(v___x_2143_, 1, v___x_2142_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_saveEqnAffectingOptions_spec__4(v___x_2138_, v___x_2143_, v_a_2077_, v_a_2078_, v_a_2079_, v_a_2080_);
v___y_2144_ = _res.v0;
v___y_2145_ = _res.v1;
}
if (v___y_2145_ == 0)
{
lean_dec(v___y_2144_);
v___y_2093_ = v_a_2078_;
v___y_2094_ = v_a_2080_;
goto v___jp_2092_;
}
else
{
lean_dec(v___y_2088_);
lean_dec(v_declName_2076_);
struct lean_results_1 _res = {v___y_2144_, v___y_2145_};
return _res;
}
}
}
}
else
{
lean_object* v___x_2146_; uint8_t v_tag_2147_; 
lean_dec(v___y_2088_);
lean_dec(v_declName_2076_);
v___x_2146_ = lean_box(0);
v_tag_2147_ = 0;
struct lean_results_1 _res = {v___x_2146_, v_tag_2147_};
return _res;
}
v___jp_2092_:
{
lean_object* v___x_2095_; lean_object* v_env_2096_; lean_object* v_nextMacroScope_2097_; lean_object* v_ngen_2098_; lean_object* v_auxDeclNGen_2099_; lean_object* v_traceState_2100_; lean_object* v_recordedDeps_2101_; lean_object* v_messages_2102_; lean_object* v_infoState_2103_; lean_object* v_snapshotTasks_2104_; lean_object* v___x_2106_; uint8_t v_isShared_2107_; uint8_t v_isSharedCheck_2132_; 
v___x_2095_ = lean_st_ref_take(v___y_2094_);
v_env_2096_ = lean_ctor_get(v___x_2095_, 0);
v_nextMacroScope_2097_ = lean_ctor_get(v___x_2095_, 1);
v_ngen_2098_ = lean_ctor_get(v___x_2095_, 2);
v_auxDeclNGen_2099_ = lean_ctor_get(v___x_2095_, 3);
v_traceState_2100_ = lean_ctor_get(v___x_2095_, 4);
v_recordedDeps_2101_ = lean_ctor_get(v___x_2095_, 6);
v_messages_2102_ = lean_ctor_get(v___x_2095_, 7);
v_infoState_2103_ = lean_ctor_get(v___x_2095_, 8);
v_snapshotTasks_2104_ = lean_ctor_get(v___x_2095_, 9);
v_isSharedCheck_2132_ = !lean_is_exclusive(v___x_2095_);
if (v_isSharedCheck_2132_ == 0)
{
lean_object* v_unused_2133_; 
v_unused_2133_ = lean_ctor_get(v___x_2095_, 5);
lean_dec(v_unused_2133_);
v___x_2106_ = v___x_2095_;
v_isShared_2107_ = v_isSharedCheck_2132_;
goto v_resetjp_2105_;
}
else
{
lean_inc(v_snapshotTasks_2104_);
lean_inc(v_infoState_2103_);
lean_inc(v_messages_2102_);
lean_inc(v_recordedDeps_2101_);
lean_inc(v_traceState_2100_);
lean_inc(v_auxDeclNGen_2099_);
lean_inc(v_ngen_2098_);
lean_inc(v_nextMacroScope_2097_);
lean_inc(v_env_2096_);
lean_dec(v___x_2095_);
v___x_2106_ = lean_box(0);
v_isShared_2107_ = v_isSharedCheck_2132_;
goto v_resetjp_2105_;
}
v_resetjp_2105_:
{
lean_object* v___x_2108_; lean_object* v___x_2109_; lean_object* v___x_2110_; lean_object* v___x_2112_; 
v___x_2108_ = l_Lean_Meta_eqnOptionsExt;
v___x_2109_ = l_Lean_MapDeclarationExtension_insert___redArg(v___x_2108_, v_env_2096_, v_declName_2076_, v___y_2088_, v___x_2091_);
v___x_2110_ = lean_obj_once(&l_Lean_Meta_withEqnOptions___redArg___closed__1, &l_Lean_Meta_withEqnOptions___redArg___closed__1_once, _init_l_Lean_Meta_withEqnOptions___redArg___closed__1);
if (v_isShared_2107_ == 0)
{
lean_ctor_set(v___x_2106_, 5, v___x_2110_);
lean_ctor_set(v___x_2106_, 0, v___x_2109_);
v___x_2112_ = v___x_2106_;
goto v_reusejp_2111_;
}
else
{
lean_object* v_reuseFailAlloc_2131_; 
v_reuseFailAlloc_2131_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2131_, 0, v___x_2109_);
lean_ctor_set(v_reuseFailAlloc_2131_, 1, v_nextMacroScope_2097_);
lean_ctor_set(v_reuseFailAlloc_2131_, 2, v_ngen_2098_);
lean_ctor_set(v_reuseFailAlloc_2131_, 3, v_auxDeclNGen_2099_);
lean_ctor_set(v_reuseFailAlloc_2131_, 4, v_traceState_2100_);
lean_ctor_set(v_reuseFailAlloc_2131_, 5, v___x_2110_);
lean_ctor_set(v_reuseFailAlloc_2131_, 6, v_recordedDeps_2101_);
lean_ctor_set(v_reuseFailAlloc_2131_, 7, v_messages_2102_);
lean_ctor_set(v_reuseFailAlloc_2131_, 8, v_infoState_2103_);
lean_ctor_set(v_reuseFailAlloc_2131_, 9, v_snapshotTasks_2104_);
v___x_2112_ = v_reuseFailAlloc_2131_;
goto v_reusejp_2111_;
}
v_reusejp_2111_:
{
lean_object* v___x_2113_; lean_object* v___x_2114_; lean_object* v_mctx_2115_; lean_object* v_zetaDeltaFVarIds_2116_; lean_object* v_postponed_2117_; lean_object* v_diag_2118_; lean_object* v___x_2120_; uint8_t v_isShared_2121_; uint8_t v_isSharedCheck_2129_; 
v___x_2113_ = lean_st_ref_put(v___y_2094_, v___x_2112_);
v___x_2114_ = lean_st_ref_take(v___y_2093_);
v_mctx_2115_ = lean_ctor_get(v___x_2114_, 0);
v_zetaDeltaFVarIds_2116_ = lean_ctor_get(v___x_2114_, 2);
v_postponed_2117_ = lean_ctor_get(v___x_2114_, 3);
v_diag_2118_ = lean_ctor_get(v___x_2114_, 4);
v_isSharedCheck_2129_ = !lean_is_exclusive(v___x_2114_);
if (v_isSharedCheck_2129_ == 0)
{
lean_object* v_unused_2130_; 
v_unused_2130_ = lean_ctor_get(v___x_2114_, 1);
lean_dec(v_unused_2130_);
v___x_2120_ = v___x_2114_;
v_isShared_2121_ = v_isSharedCheck_2129_;
goto v_resetjp_2119_;
}
else
{
lean_inc(v_diag_2118_);
lean_inc(v_postponed_2117_);
lean_inc(v_zetaDeltaFVarIds_2116_);
lean_inc(v_mctx_2115_);
lean_dec(v___x_2114_);
v___x_2120_ = lean_box(0);
v_isShared_2121_ = v_isSharedCheck_2129_;
goto v_resetjp_2119_;
}
v_resetjp_2119_:
{
lean_object* v___x_2122_; lean_object* v___x_2123_; lean_object* v___x_2125_; 
v___x_2122_ = lean_box(0);
v___x_2123_ = lean_obj_once(&l_Lean_Meta_saveEqnAffectingOptions___closed__6, &l_Lean_Meta_saveEqnAffectingOptions___closed__6_once, _init_l_Lean_Meta_saveEqnAffectingOptions___closed__6);
if (v_isShared_2121_ == 0)
{
lean_ctor_set(v___x_2120_, 1, v___x_2123_);
v___x_2125_ = v___x_2120_;
goto v_reusejp_2124_;
}
else
{
lean_object* v_reuseFailAlloc_2128_; 
v_reuseFailAlloc_2128_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2128_, 0, v_mctx_2115_);
lean_ctor_set(v_reuseFailAlloc_2128_, 1, v___x_2123_);
lean_ctor_set(v_reuseFailAlloc_2128_, 2, v_zetaDeltaFVarIds_2116_);
lean_ctor_set(v_reuseFailAlloc_2128_, 3, v_postponed_2117_);
lean_ctor_set(v_reuseFailAlloc_2128_, 4, v_diag_2118_);
v___x_2125_ = v_reuseFailAlloc_2128_;
goto v_reusejp_2124_;
}
v_reusejp_2124_:
{
lean_object* v___x_2126_; uint8_t v_tag_2127_; 
v___x_2126_ = lean_st_ref_put(v___y_2093_, v___x_2125_);
v_tag_2127_ = 0;
struct lean_results_1 _res = {v___x_2122_, v_tag_2127_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_2148_; 
lean_dec(v_declName_2076_);
v_tag_2148_ = 1;
struct lean_results_1 _res = {v___y_2088_, v_tag_2148_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_saveEqnAffectingOptions___boxed(lean_object* v_declName_2149_, lean_object* v_a_2150_, lean_object* v_a_2151_, lean_object* v_a_2152_, lean_object* v_a_2153_, lean_object* v_a_2154_){
_start:
{
lean_object* v_res_2155_; 
{
struct lean_results_1 _res = l_Lean_Meta_saveEqnAffectingOptions(v_declName_2149_, v_a_2150_, v_a_2151_, v_a_2152_, v_a_2153_);
v_res_2155_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2155_, 0, _res.v0);
}
lean_dec(v_a_2153_);
lean_dec_ref(v_a_2152_);
lean_dec(v_a_2151_);
lean_dec_ref(v_a_2150_);
return v_res_2155_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_saveEqnAffectingOptions_spec__1(lean_object* v___x_2156_, lean_object* v_as_2157_, size_t v_sz_2158_, size_t v_i_2159_, lean_object* v_b_2160_, lean_object* v___y_2161_, lean_object* v___y_2162_, lean_object* v___y_2163_, lean_object* v___y_2164_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_saveEqnAffectingOptions_spec__1___redArg(v___x_2156_, v_as_2157_, v_sz_2158_, v_i_2159_, v_b_2160_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_saveEqnAffectingOptions_spec__1___boxed(lean_object* v___x_2168_, lean_object* v_as_2169_, lean_object* v_sz_2170_, lean_object* v_i_2171_, lean_object* v_b_2172_, lean_object* v___y_2173_, lean_object* v___y_2174_, lean_object* v___y_2175_, lean_object* v___y_2176_, lean_object* v___y_2177_){
_start:
{
size_t v_sz_boxed_2178_; size_t v_i_boxed_2179_; lean_object* v_res_2180_; 
v_sz_boxed_2178_ = lean_unbox_usize(v_sz_2170_);
lean_dec(v_sz_2170_);
v_i_boxed_2179_ = lean_unbox_usize(v_i_2171_);
lean_dec(v_i_2171_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_saveEqnAffectingOptions_spec__1(v___x_2168_, v_as_2169_, v_sz_boxed_2178_, v_i_boxed_2179_, v_b_2172_, v___y_2173_, v___y_2174_, v___y_2175_, v___y_2176_);
v_res_2180_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2180_, 0, _res.v0);
}
lean_dec(v___y_2176_);
lean_dec_ref(v___y_2175_);
lean_dec(v___y_2174_);
lean_dec_ref(v___y_2173_);
lean_dec_ref(v_as_2169_);
lean_dec_ref(v___x_2168_);
return v_res_2180_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_saveEqnAffectingOptions_spec__2_spec__2(lean_object* v_00_u03b2_2181_){
_start:
{
lean_object* v___x_2182_; 
v___x_2182_ = lean_obj_once(&l_Lean_Meta_saveEqnAffectingOptions___closed__2, &l_Lean_Meta_saveEqnAffectingOptions___closed__2_once, _init_l_Lean_Meta_saveEqnAffectingOptions___closed__2);
return v___x_2182_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_saveEqnAffectingOptions_spec__2___redArg(){
_start:
{
lean_object* v___x_2184_; 
v___x_2184_ = lean_obj_once(&l_Lean_Meta_saveEqnAffectingOptions___closed__2, &l_Lean_Meta_saveEqnAffectingOptions___closed__2_once, _init_l_Lean_Meta_saveEqnAffectingOptions___closed__2);
return v___x_2184_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_saveEqnAffectingOptions_spec__2___redArg___boxed(lean_object* v___dummy_2185_){
_start:
{
lean_object* v_res_2186_; 
v_res_2186_ = l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_saveEqnAffectingOptions_spec__2___redArg();
return v_res_2186_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_saveEqnAffectingOptions_spec__2(lean_object* v_00_u03b2_2187_){
_start:
{
lean_object* v___x_2188_; 
v___x_2188_ = lean_obj_once(&l_Lean_Meta_saveEqnAffectingOptions___closed__2, &l_Lean_Meta_saveEqnAffectingOptions___closed__2_once, _init_l_Lean_Meta_saveEqnAffectingOptions___closed__2);
return v___x_2188_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_408789758____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_2190_; lean_object* v___x_2191_; uint8_t v_tag_2192_; 
v___x_2190_ = lean_box(0);
v___x_2191_ = lean_st_mk_ref(v___x_2190_);
v_tag_2192_ = 0;
struct lean_results_1 _res = {v___x_2191_, v_tag_2192_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_408789758____hygCtx___hyg_2____boxed(lean_object* v_a_2193_){
_start:
{
lean_object* v_res_2194_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_408789758____hygCtx___hyg_2_();
v_res_2194_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2194_, 0, _res.v0);
}
return v_res_2194_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_registerGetUnfoldEqnFn(lean_object* v_f_2195_){
_start:
{
uint8_t v___x_2197_; 
v___x_2197_ = l_Lean_initializing();
if (v___x_2197_ == 0)
{
lean_object* v___x_2198_; uint8_t v_tag_2199_; 
lean_dec_ref(v_f_2195_);
v___x_2198_ = lean_obj_once(&l_Lean_Meta_registerGetEqnsFn___closed__1, &l_Lean_Meta_registerGetEqnsFn___closed__1_once, _init_l_Lean_Meta_registerGetEqnsFn___closed__1);
v_tag_2199_ = 1;
struct lean_results_1 _res = {v___x_2198_, v_tag_2199_};
return _res;
}
else
{
lean_object* v___x_2200_; lean_object* v___x_2201_; lean_object* v___x_2202_; lean_object* v___x_2203_; uint8_t v_tag_2204_; 
v___x_2200_ = l___private_Lean_Meta_Eqns_0__Lean_Meta_getUnfoldEqnFnsRef;
v___x_2201_ = lean_st_ref_take(v___x_2200_);
v___x_2202_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2202_, 0, v_f_2195_);
lean_ctor_set(v___x_2202_, 1, v___x_2201_);
v___x_2203_ = lean_st_ref_put(v___x_2200_, v___x_2202_);
v_tag_2204_ = 0;
struct lean_results_1 _res = {v___x_2203_, v_tag_2204_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_registerGetUnfoldEqnFn___boxed(lean_object* v_f_2205_, lean_object* v_a_2206_){
_start:
{
lean_object* v_res_2207_; 
{
struct lean_results_1 _res = l_Lean_Meta_registerGetUnfoldEqnFn(v_f_2205_);
v_res_2207_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2207_, 0, _res.v0);
}
return v_res_2207_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_getUnfoldEqnFor_x3f_spec__0___redArg(lean_object* v_declName_2211_, lean_object* v_as_x27_2212_, lean_object* v_b_2213_, lean_object* v___y_2214_, lean_object* v___y_2215_, lean_object* v___y_2216_, lean_object* v___y_2217_){
_start:
{
if (!lean_is_scalar(v_as_x27_2212_))
{
lean_object* v_head_2220_; lean_object* v_tail_2221_; lean_object* v___x_2222_; lean_object* v___x_2223_; lean_object* v___x_2224_; 
lean_dec_ref(v_b_2213_);
v_head_2220_ = lean_ctor_get(v_as_x27_2212_, 0);
v_tail_2221_ = lean_ctor_get(v_as_x27_2212_, 1);
v___x_2222_ = lean_box(0);
v___x_2223_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Meta_getUnfoldEqnFor_x3f_spec__0___redArg___closed__0));
lean_inc(v_head_2220_);
lean_inc(v___y_2217_);
lean_inc_ref(v___y_2216_);
lean_inc(v___y_2215_);
lean_inc_ref(v___y_2214_);
lean_inc(v_declName_2211_);
v___x_2224_ = lean_apply_6(v_head_2220_, v_declName_2211_, v___y_2214_, v___y_2215_, v___y_2216_, v___y_2217_, lean_box(0));
if (lean_ptr_tag(v___x_2224_) == 0)
{
lean_object* v_a_2225_; lean_object* v___x_2227_; uint8_t v_isShared_2228_; uint8_t v_isSharedCheck_2236_; 
v_a_2225_ = lean_ctor_get(v___x_2224_, 0);
v_isSharedCheck_2236_ = !lean_is_exclusive(v___x_2224_);
if (v_isSharedCheck_2236_ == 0)
{
v___x_2227_ = v___x_2224_;
v_isShared_2228_ = v_isSharedCheck_2236_;
goto v_resetjp_2226_;
}
else
{
lean_inc(v_a_2225_);
lean_dec(v___x_2224_);
v___x_2227_ = lean_box(0);
v_isShared_2228_ = v_isSharedCheck_2236_;
goto v_resetjp_2226_;
}
v_resetjp_2226_:
{
if (lean_obj_tag(v_a_2225_) == 1)
{
lean_object* v___x_2230_; 
lean_dec(v_declName_2211_);
if (v_isShared_2228_ == 0)
{
lean_ctor_set_tag(v___x_2227_, 1);
v___x_2230_ = v___x_2227_;
goto v_reusejp_2229_;
}
else
{
lean_object* v_reuseFailAlloc_2233_; 
v_reuseFailAlloc_2233_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2233_, 0, v_a_2225_);
v___x_2230_ = v_reuseFailAlloc_2233_;
goto v_reusejp_2229_;
}
v_reusejp_2229_:
{
lean_object* v___x_2231_; uint8_t v_tag_2232_; 
v___x_2231_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2231_, 0, v___x_2230_);
lean_ctor_set(v___x_2231_, 1, v___x_2222_);
v_tag_2232_ = 0;
struct lean_results_1 _res = {v___x_2231_, v_tag_2232_};
return _res;
}
}
else
{
lean_del_object(v___x_2227_);
lean_dec(v_a_2225_);
v_as_x27_2212_ = v_tail_2221_;
v_b_2213_ = v___x_2223_;
goto _start;
}
}
}
else
{
lean_object* v_a_2237_; uint8_t v_tag_2238_; 
lean_dec(v_declName_2211_);
v_a_2237_ = lean_ctor_get(v___x_2224_, 0);
lean_inc(v_a_2237_);
lean_dec_ref_known(v___x_2224_, 1);
v_tag_2238_ = 1;
struct lean_results_1 _res = {v_a_2237_, v_tag_2238_};
return _res;
}
}
else
{
uint8_t v_tag_2219_; 
lean_dec(v_declName_2211_);
v_tag_2219_ = 0;
struct lean_results_1 _res = {v_b_2213_, v_tag_2219_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_getUnfoldEqnFor_x3f_spec__0___redArg___boxed(lean_object* v_declName_2239_, lean_object* v_as_x27_2240_, lean_object* v_b_2241_, lean_object* v___y_2242_, lean_object* v___y_2243_, lean_object* v___y_2244_, lean_object* v___y_2245_, lean_object* v___y_2246_){
_start:
{
lean_object* v_res_2247_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Meta_getUnfoldEqnFor_x3f_spec__0___redArg(v_declName_2239_, v_as_x27_2240_, v_b_2241_, v___y_2242_, v___y_2243_, v___y_2244_, v___y_2245_);
v_res_2247_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2247_, 0, _res.v0);
}
lean_dec(v___y_2245_);
lean_dec_ref(v___y_2244_);
lean_dec(v___y_2243_);
lean_dec_ref(v___y_2242_);
lean_dec(v_as_x27_2240_);
return v_res_2247_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getUnfoldEqnFor_x3f___lam__0(lean_object* v_declName_2248_, uint8_t v_nonRec_2249_, lean_object* v___x_2250_, lean_object* v___y_2251_, lean_object* v___y_2252_, lean_object* v___y_2253_, lean_object* v___y_2254_){
_start:
{
lean_object* v___y_2259_; uint8_t v___y_2260_; 
lean_inc(v_declName_2248_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Eqns_0__Lean_Meta_shouldGenerateEqnThms(v_declName_2248_, v___y_2251_, v___y_2252_, v___y_2253_, v___y_2254_);
v___y_2259_ = _res.v0;
v___y_2260_ = _res.v1;
}
if (v___y_2260_ == 0)
{
uint8_t v___x_2261_; 
v___x_2261_ = lean_unbox(v___y_2259_);
if (v___x_2261_ == 0)
{
lean_dec(v___y_2259_);
lean_dec(v___x_2250_);
lean_dec(v_declName_2248_);
goto v___jp_2256_;
}
else
{
lean_object* v___y_2262_; uint8_t v___y_2263_; 
lean_inc(v_declName_2248_);
{
struct lean_results_1 _res = l_Lean_Meta_isRecursiveDefinition___redArg(v_declName_2248_, v___y_2254_);
v___y_2262_ = _res.v0;
v___y_2263_ = _res.v1;
}
if (v___y_2263_ == 0)
{
uint8_t v___x_2264_; 
v___x_2264_ = lean_unbox(v___y_2262_);
lean_dec(v___y_2262_);
if (v___x_2264_ == 0)
{
if (v_nonRec_2249_ == 0)
{
lean_dec(v___y_2259_);
lean_dec(v___x_2250_);
lean_dec(v_declName_2248_);
goto v___jp_2256_;
}
else
{
lean_object* v___x_2265_; lean_object* v_env_2266_; uint8_t v___x_2267_; uint8_t v___x_2268_; 
v___x_2265_ = lean_st_ref_get(v___y_2254_);
v_env_2266_ = lean_ctor_get(v___x_2265_, 0);
lean_inc_ref(v_env_2266_);
lean_dec(v___x_2265_);
v___x_2267_ = lean_unbox(v___y_2259_);
lean_dec(v___y_2259_);
v___x_2268_ = l_Lean_Environment_contains(v_env_2266_, v___x_2250_, v___x_2267_);
lean_dec_ref(v_env_2266_);
if (v___x_2268_ == 0)
{
return l_Lean_Meta_mkSimpleEqThm(v_declName_2248_, v___x_2250_, v___y_2251_, v___y_2252_, v___y_2253_, v___y_2254_);
}
else
{
lean_object* v___x_2271_; uint8_t v_tag_2272_; 
lean_dec(v_declName_2248_);
v___x_2271_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2271_, 0, v___x_2250_);
v_tag_2272_ = 0;
struct lean_results_1 _res = {v___x_2271_, v_tag_2272_};
return _res;
}
}
}
else
{
lean_object* v___x_2273_; lean_object* v_env_2274_; uint8_t v___x_2275_; uint8_t v___x_2276_; 
v___x_2273_ = lean_st_ref_get(v___y_2254_);
v_env_2274_ = lean_ctor_get(v___x_2273_, 0);
lean_inc_ref(v_env_2274_);
lean_dec(v___x_2273_);
v___x_2275_ = lean_unbox(v___y_2259_);
lean_dec(v___y_2259_);
v___x_2276_ = l_Lean_Environment_contains(v_env_2274_, v___x_2250_, v___x_2275_);
lean_dec_ref(v_env_2274_);
if (v___x_2276_ == 0)
{
lean_object* v___x_2277_; lean_object* v___x_2278_; lean_object* v___x_2279_; lean_object* v___y_2280_; uint8_t v___y_2281_; 
lean_dec(v___x_2250_);
v___x_2277_ = l___private_Lean_Meta_Eqns_0__Lean_Meta_getUnfoldEqnFnsRef;
v___x_2278_ = lean_st_ref_get(v___x_2277_);
v___x_2279_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Meta_getUnfoldEqnFor_x3f_spec__0___redArg___closed__0));
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Meta_getUnfoldEqnFor_x3f_spec__0___redArg(v_declName_2248_, v___x_2278_, v___x_2279_, v___y_2251_, v___y_2252_, v___y_2253_, v___y_2254_);
v___y_2280_ = _res.v0;
v___y_2281_ = _res.v1;
}
lean_dec(v___x_2278_);
if (v___y_2281_ == 0)
{
lean_object* v_fst_2282_; 
v_fst_2282_ = lean_ctor_get(v___y_2280_, 0);
lean_inc(v_fst_2282_);
lean_dec(v___y_2280_);
if (!lean_is_scalar(v_fst_2282_))
{
lean_object* v_val_2283_; uint8_t v_tag_2284_; 
v_val_2283_ = lean_ctor_get(v_fst_2282_, 0);
lean_inc(v_val_2283_);
lean_dec_ref_known(v_fst_2282_, 1);
v_tag_2284_ = 0;
struct lean_results_1 _res = {v_val_2283_, v_tag_2284_};
return _res;
}
else
{
goto v___jp_2256_;
}
}
else
{
uint8_t v_tag_2285_; 
v_tag_2285_ = 1;
struct lean_results_1 _res = {v___y_2280_, v_tag_2285_};
return _res;
}
}
else
{
lean_object* v___x_2286_; uint8_t v_tag_2287_; 
lean_dec(v_declName_2248_);
v___x_2286_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2286_, 0, v___x_2250_);
v_tag_2287_ = 0;
struct lean_results_1 _res = {v___x_2286_, v_tag_2287_};
return _res;
}
}
}
else
{
uint8_t v_tag_2288_; 
lean_dec(v___y_2259_);
lean_dec(v___x_2250_);
lean_dec(v_declName_2248_);
v_tag_2288_ = 1;
struct lean_results_1 _res = {v___y_2262_, v_tag_2288_};
return _res;
}
}
}
else
{
uint8_t v_tag_2289_; 
lean_dec(v___x_2250_);
lean_dec(v_declName_2248_);
v_tag_2289_ = 1;
struct lean_results_1 _res = {v___y_2259_, v_tag_2289_};
return _res;
}
v___jp_2256_:
{
lean_object* v___x_2257_; uint8_t v_tag_2258_; 
v___x_2257_ = lean_box(0);
v_tag_2258_ = 0;
struct lean_results_1 _res = {v___x_2257_, v_tag_2258_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getUnfoldEqnFor_x3f___lam__0___boxed(lean_object* v_declName_2290_, lean_object* v_nonRec_2291_, lean_object* v___x_2292_, lean_object* v___y_2293_, lean_object* v___y_2294_, lean_object* v___y_2295_, lean_object* v___y_2296_, lean_object* v___y_2297_){
_start:
{
uint8_t v_nonRec_boxed_2298_; lean_object* v_res_2299_; 
v_nonRec_boxed_2298_ = lean_unbox(v_nonRec_2291_);
{
struct lean_results_1 _res = l_Lean_Meta_getUnfoldEqnFor_x3f___lam__0(v_declName_2290_, v_nonRec_boxed_2298_, v___x_2292_, v___y_2293_, v___y_2294_, v___y_2295_, v___y_2296_);
v_res_2299_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2299_, 0, _res.v0);
}
lean_dec(v___y_2296_);
lean_dec_ref(v___y_2295_);
lean_dec(v___y_2294_);
lean_dec_ref(v___y_2293_);
return v_res_2299_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_getUnfoldEqnFor_x3f_spec__2___redArg(lean_object* v_msg_2300_, lean_object* v___y_2301_, lean_object* v___y_2302_, lean_object* v___y_2303_, lean_object* v___y_2304_){
_start:
{
lean_object* v_ref_2306_; lean_object* v___y_2307_; uint8_t v___y_2308_; lean_object* v___x_2309_; uint8_t v_tag_2310_; 
v_ref_2306_ = lean_ctor_get(v___y_2303_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_saveEqnAffectingOptions_spec__4_spec__5(v_msg_2300_, v___y_2301_, v___y_2302_, v___y_2303_, v___y_2304_);
v___y_2307_ = _res.v0;
v___y_2308_ = _res.v1;
}
lean_inc(v_ref_2306_);
v___x_2309_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2309_, 0, v_ref_2306_);
lean_ctor_set(v___x_2309_, 1, v___y_2307_);
v_tag_2310_ = 1;
struct lean_results_1 _res = {v___x_2309_, v_tag_2310_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_getUnfoldEqnFor_x3f_spec__2___redArg___boxed(lean_object* v_msg_2311_, lean_object* v___y_2312_, lean_object* v___y_2313_, lean_object* v___y_2314_, lean_object* v___y_2315_, lean_object* v___y_2316_){
_start:
{
lean_object* v_res_2317_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_getUnfoldEqnFor_x3f_spec__2___redArg(v_msg_2311_, v___y_2312_, v___y_2313_, v___y_2314_, v___y_2315_);
v_res_2317_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2317_, 0, _res.v0);
}
lean_dec(v___y_2315_);
lean_dec_ref(v___y_2314_);
lean_dec(v___y_2313_);
lean_dec_ref(v___y_2312_);
return v_res_2317_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_getUnfoldEqnFor_x3f_spec__1_spec__1___redArg___lam__0(lean_object* v___y_2318_, uint8_t v_isExporting_2319_, lean_object* v___x_2320_, lean_object* v___y_2321_, lean_object* v___x_2322_, lean_object* v_a_x3f_2323_){
_start:
{
lean_object* v___x_2325_; lean_object* v_env_2326_; lean_object* v_nextMacroScope_2327_; lean_object* v_ngen_2328_; lean_object* v_auxDeclNGen_2329_; lean_object* v_traceState_2330_; lean_object* v_recordedDeps_2331_; lean_object* v_messages_2332_; lean_object* v_infoState_2333_; lean_object* v_snapshotTasks_2334_; lean_object* v___x_2336_; uint8_t v_isShared_2337_; uint8_t v_isSharedCheck_2359_; 
v___x_2325_ = lean_st_ref_take(v___y_2318_);
v_env_2326_ = lean_ctor_get(v___x_2325_, 0);
v_nextMacroScope_2327_ = lean_ctor_get(v___x_2325_, 1);
v_ngen_2328_ = lean_ctor_get(v___x_2325_, 2);
v_auxDeclNGen_2329_ = lean_ctor_get(v___x_2325_, 3);
v_traceState_2330_ = lean_ctor_get(v___x_2325_, 4);
v_recordedDeps_2331_ = lean_ctor_get(v___x_2325_, 6);
v_messages_2332_ = lean_ctor_get(v___x_2325_, 7);
v_infoState_2333_ = lean_ctor_get(v___x_2325_, 8);
v_snapshotTasks_2334_ = lean_ctor_get(v___x_2325_, 9);
v_isSharedCheck_2359_ = !lean_is_exclusive(v___x_2325_);
if (v_isSharedCheck_2359_ == 0)
{
lean_object* v_unused_2360_; 
v_unused_2360_ = lean_ctor_get(v___x_2325_, 5);
lean_dec(v_unused_2360_);
v___x_2336_ = v___x_2325_;
v_isShared_2337_ = v_isSharedCheck_2359_;
goto v_resetjp_2335_;
}
else
{
lean_inc(v_snapshotTasks_2334_);
lean_inc(v_infoState_2333_);
lean_inc(v_messages_2332_);
lean_inc(v_recordedDeps_2331_);
lean_inc(v_traceState_2330_);
lean_inc(v_auxDeclNGen_2329_);
lean_inc(v_ngen_2328_);
lean_inc(v_nextMacroScope_2327_);
lean_inc(v_env_2326_);
lean_dec(v___x_2325_);
v___x_2336_ = lean_box(0);
v_isShared_2337_ = v_isSharedCheck_2359_;
goto v_resetjp_2335_;
}
v_resetjp_2335_:
{
lean_object* v___x_2338_; lean_object* v___x_2340_; 
v___x_2338_ = l_Lean_Environment_setExporting(v_env_2326_, v_isExporting_2319_);
if (v_isShared_2337_ == 0)
{
lean_ctor_set(v___x_2336_, 5, v___x_2320_);
lean_ctor_set(v___x_2336_, 0, v___x_2338_);
v___x_2340_ = v___x_2336_;
goto v_reusejp_2339_;
}
else
{
lean_object* v_reuseFailAlloc_2358_; 
v_reuseFailAlloc_2358_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2358_, 0, v___x_2338_);
lean_ctor_set(v_reuseFailAlloc_2358_, 1, v_nextMacroScope_2327_);
lean_ctor_set(v_reuseFailAlloc_2358_, 2, v_ngen_2328_);
lean_ctor_set(v_reuseFailAlloc_2358_, 3, v_auxDeclNGen_2329_);
lean_ctor_set(v_reuseFailAlloc_2358_, 4, v_traceState_2330_);
lean_ctor_set(v_reuseFailAlloc_2358_, 5, v___x_2320_);
lean_ctor_set(v_reuseFailAlloc_2358_, 6, v_recordedDeps_2331_);
lean_ctor_set(v_reuseFailAlloc_2358_, 7, v_messages_2332_);
lean_ctor_set(v_reuseFailAlloc_2358_, 8, v_infoState_2333_);
lean_ctor_set(v_reuseFailAlloc_2358_, 9, v_snapshotTasks_2334_);
v___x_2340_ = v_reuseFailAlloc_2358_;
goto v_reusejp_2339_;
}
v_reusejp_2339_:
{
lean_object* v___x_2341_; lean_object* v___x_2342_; lean_object* v_mctx_2343_; lean_object* v_zetaDeltaFVarIds_2344_; lean_object* v_postponed_2345_; lean_object* v_diag_2346_; lean_object* v___x_2348_; uint8_t v_isShared_2349_; uint8_t v_isSharedCheck_2356_; 
v___x_2341_ = lean_st_ref_put(v___y_2318_, v___x_2340_);
v___x_2342_ = lean_st_ref_take(v___y_2321_);
v_mctx_2343_ = lean_ctor_get(v___x_2342_, 0);
v_zetaDeltaFVarIds_2344_ = lean_ctor_get(v___x_2342_, 2);
v_postponed_2345_ = lean_ctor_get(v___x_2342_, 3);
v_diag_2346_ = lean_ctor_get(v___x_2342_, 4);
v_isSharedCheck_2356_ = !lean_is_exclusive(v___x_2342_);
if (v_isSharedCheck_2356_ == 0)
{
lean_object* v_unused_2357_; 
v_unused_2357_ = lean_ctor_get(v___x_2342_, 1);
lean_dec(v_unused_2357_);
v___x_2348_ = v___x_2342_;
v_isShared_2349_ = v_isSharedCheck_2356_;
goto v_resetjp_2347_;
}
else
{
lean_inc(v_diag_2346_);
lean_inc(v_postponed_2345_);
lean_inc(v_zetaDeltaFVarIds_2344_);
lean_inc(v_mctx_2343_);
lean_dec(v___x_2342_);
v___x_2348_ = lean_box(0);
v_isShared_2349_ = v_isSharedCheck_2356_;
goto v_resetjp_2347_;
}
v_resetjp_2347_:
{
lean_object* v___x_2350_; lean_object* v___x_2352_; 
v___x_2350_ = lean_box(0);
if (v_isShared_2349_ == 0)
{
lean_ctor_set(v___x_2348_, 1, v___x_2322_);
v___x_2352_ = v___x_2348_;
goto v_reusejp_2351_;
}
else
{
lean_object* v_reuseFailAlloc_2355_; 
v_reuseFailAlloc_2355_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2355_, 0, v_mctx_2343_);
lean_ctor_set(v_reuseFailAlloc_2355_, 1, v___x_2322_);
lean_ctor_set(v_reuseFailAlloc_2355_, 2, v_zetaDeltaFVarIds_2344_);
lean_ctor_set(v_reuseFailAlloc_2355_, 3, v_postponed_2345_);
lean_ctor_set(v_reuseFailAlloc_2355_, 4, v_diag_2346_);
v___x_2352_ = v_reuseFailAlloc_2355_;
goto v_reusejp_2351_;
}
v_reusejp_2351_:
{
lean_object* v___x_2353_; uint8_t v_tag_2354_; 
v___x_2353_ = lean_st_ref_put(v___y_2321_, v___x_2352_);
v_tag_2354_ = 0;
struct lean_results_1 _res = {v___x_2350_, v_tag_2354_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_getUnfoldEqnFor_x3f_spec__1_spec__1___redArg___lam__0___boxed(lean_object* v___y_2361_, lean_object* v_isExporting_2362_, lean_object* v___x_2363_, lean_object* v___y_2364_, lean_object* v___x_2365_, lean_object* v_a_x3f_2366_, lean_object* v___y_2367_){
_start:
{
uint8_t v_isExporting_boxed_2368_; lean_object* v_res_2369_; 
v_isExporting_boxed_2368_ = lean_unbox(v_isExporting_2362_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_getUnfoldEqnFor_x3f_spec__1_spec__1___redArg___lam__0(v___y_2361_, v_isExporting_boxed_2368_, v___x_2363_, v___y_2364_, v___x_2365_, v_a_x3f_2366_);
v_res_2369_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2369_, 0, _res.v0);
}
lean_dec(v_a_x3f_2366_);
lean_dec(v___y_2364_);
lean_dec(v___y_2361_);
return v_res_2369_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_getUnfoldEqnFor_x3f_spec__1_spec__1___redArg(lean_object* v_x_2370_, uint8_t v_isExporting_2371_, lean_object* v___y_2372_, lean_object* v___y_2373_, lean_object* v___y_2374_, lean_object* v___y_2375_){
_start:
{
lean_object* v___x_2377_; lean_object* v_env_2378_; lean_object* v___x_2379_; uint8_t v_isModule_2380_; 
v___x_2377_ = lean_st_ref_get(v___y_2375_);
v_env_2378_ = lean_ctor_get(v___x_2377_, 0);
lean_inc_ref(v_env_2378_);
lean_dec(v___x_2377_);
v___x_2379_ = l_Lean_Environment_header(v_env_2378_);
v_isModule_2380_ = lean_ctor_get_uint8(v___x_2379_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_2379_);
if (v_isModule_2380_ == 0)
{
lean_object* v___x_2381_; 
lean_dec_ref(v_env_2378_);
lean_inc(v___y_2375_);
lean_inc_ref(v___y_2374_);
lean_inc(v___y_2373_);
lean_inc_ref(v___y_2372_);
v___x_2381_ = lean_apply_5(v_x_2370_, v___y_2372_, v___y_2373_, v___y_2374_, v___y_2375_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2381_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2381_);
lean_dec_ref(v___x_2381_);
return _res;
}
else
{
uint8_t v_isExporting_2382_; 
v_isExporting_2382_ = lean_ctor_get_uint8(v_env_2378_, sizeof(void*)*13);
lean_dec_ref(v_env_2378_);
if (v_isExporting_2371_ == 0)
{
if (v_isExporting_2382_ == 0)
{
lean_object* v___x_2437_; 
lean_inc(v___y_2375_);
lean_inc_ref(v___y_2374_);
lean_inc(v___y_2373_);
lean_inc_ref(v___y_2372_);
v___x_2437_ = lean_apply_5(v_x_2370_, v___y_2372_, v___y_2373_, v___y_2374_, v___y_2375_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2437_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2437_);
lean_dec_ref(v___x_2437_);
return _res;
}
else
{
goto v___jp_2383_;
}
}
else
{
if (v_isExporting_2382_ == 0)
{
goto v___jp_2383_;
}
else
{
lean_object* v___x_2438_; 
lean_inc(v___y_2375_);
lean_inc_ref(v___y_2374_);
lean_inc(v___y_2373_);
lean_inc_ref(v___y_2372_);
v___x_2438_ = lean_apply_5(v_x_2370_, v___y_2372_, v___y_2373_, v___y_2374_, v___y_2375_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2438_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2438_);
lean_dec_ref(v___x_2438_);
return _res;
}
}
v___jp_2383_:
{
lean_object* v___x_2384_; lean_object* v_env_2385_; lean_object* v_nextMacroScope_2386_; lean_object* v_ngen_2387_; lean_object* v_auxDeclNGen_2388_; lean_object* v_traceState_2389_; lean_object* v_recordedDeps_2390_; lean_object* v_messages_2391_; lean_object* v_infoState_2392_; lean_object* v_snapshotTasks_2393_; lean_object* v___x_2395_; uint8_t v_isShared_2396_; uint8_t v_isSharedCheck_2435_; 
v___x_2384_ = lean_st_ref_take(v___y_2375_);
v_env_2385_ = lean_ctor_get(v___x_2384_, 0);
v_nextMacroScope_2386_ = lean_ctor_get(v___x_2384_, 1);
v_ngen_2387_ = lean_ctor_get(v___x_2384_, 2);
v_auxDeclNGen_2388_ = lean_ctor_get(v___x_2384_, 3);
v_traceState_2389_ = lean_ctor_get(v___x_2384_, 4);
v_recordedDeps_2390_ = lean_ctor_get(v___x_2384_, 6);
v_messages_2391_ = lean_ctor_get(v___x_2384_, 7);
v_infoState_2392_ = lean_ctor_get(v___x_2384_, 8);
v_snapshotTasks_2393_ = lean_ctor_get(v___x_2384_, 9);
v_isSharedCheck_2435_ = !lean_is_exclusive(v___x_2384_);
if (v_isSharedCheck_2435_ == 0)
{
lean_object* v_unused_2436_; 
v_unused_2436_ = lean_ctor_get(v___x_2384_, 5);
lean_dec(v_unused_2436_);
v___x_2395_ = v___x_2384_;
v_isShared_2396_ = v_isSharedCheck_2435_;
goto v_resetjp_2394_;
}
else
{
lean_inc(v_snapshotTasks_2393_);
lean_inc(v_infoState_2392_);
lean_inc(v_messages_2391_);
lean_inc(v_recordedDeps_2390_);
lean_inc(v_traceState_2389_);
lean_inc(v_auxDeclNGen_2388_);
lean_inc(v_ngen_2387_);
lean_inc(v_nextMacroScope_2386_);
lean_inc(v_env_2385_);
lean_dec(v___x_2384_);
v___x_2395_ = lean_box(0);
v_isShared_2396_ = v_isSharedCheck_2435_;
goto v_resetjp_2394_;
}
v_resetjp_2394_:
{
lean_object* v___x_2397_; lean_object* v___x_2398_; lean_object* v___x_2400_; 
v___x_2397_ = l_Lean_Environment_setExporting(v_env_2385_, v_isExporting_2371_);
v___x_2398_ = lean_obj_once(&l_Lean_Meta_withEqnOptions___redArg___closed__1, &l_Lean_Meta_withEqnOptions___redArg___closed__1_once, _init_l_Lean_Meta_withEqnOptions___redArg___closed__1);
if (v_isShared_2396_ == 0)
{
lean_ctor_set(v___x_2395_, 5, v___x_2398_);
lean_ctor_set(v___x_2395_, 0, v___x_2397_);
v___x_2400_ = v___x_2395_;
goto v_reusejp_2399_;
}
else
{
lean_object* v_reuseFailAlloc_2434_; 
v_reuseFailAlloc_2434_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2434_, 0, v___x_2397_);
lean_ctor_set(v_reuseFailAlloc_2434_, 1, v_nextMacroScope_2386_);
lean_ctor_set(v_reuseFailAlloc_2434_, 2, v_ngen_2387_);
lean_ctor_set(v_reuseFailAlloc_2434_, 3, v_auxDeclNGen_2388_);
lean_ctor_set(v_reuseFailAlloc_2434_, 4, v_traceState_2389_);
lean_ctor_set(v_reuseFailAlloc_2434_, 5, v___x_2398_);
lean_ctor_set(v_reuseFailAlloc_2434_, 6, v_recordedDeps_2390_);
lean_ctor_set(v_reuseFailAlloc_2434_, 7, v_messages_2391_);
lean_ctor_set(v_reuseFailAlloc_2434_, 8, v_infoState_2392_);
lean_ctor_set(v_reuseFailAlloc_2434_, 9, v_snapshotTasks_2393_);
v___x_2400_ = v_reuseFailAlloc_2434_;
goto v_reusejp_2399_;
}
v_reusejp_2399_:
{
lean_object* v___x_2401_; lean_object* v___x_2402_; lean_object* v_mctx_2403_; lean_object* v_zetaDeltaFVarIds_2404_; lean_object* v_postponed_2405_; lean_object* v_diag_2406_; lean_object* v___x_2408_; uint8_t v_isShared_2409_; uint8_t v_isSharedCheck_2432_; 
v___x_2401_ = lean_st_ref_put(v___y_2375_, v___x_2400_);
v___x_2402_ = lean_st_ref_take(v___y_2373_);
v_mctx_2403_ = lean_ctor_get(v___x_2402_, 0);
v_zetaDeltaFVarIds_2404_ = lean_ctor_get(v___x_2402_, 2);
v_postponed_2405_ = lean_ctor_get(v___x_2402_, 3);
v_diag_2406_ = lean_ctor_get(v___x_2402_, 4);
v_isSharedCheck_2432_ = !lean_is_exclusive(v___x_2402_);
if (v_isSharedCheck_2432_ == 0)
{
lean_object* v_unused_2433_; 
v_unused_2433_ = lean_ctor_get(v___x_2402_, 1);
lean_dec(v_unused_2433_);
v___x_2408_ = v___x_2402_;
v_isShared_2409_ = v_isSharedCheck_2432_;
goto v_resetjp_2407_;
}
else
{
lean_inc(v_diag_2406_);
lean_inc(v_postponed_2405_);
lean_inc(v_zetaDeltaFVarIds_2404_);
lean_inc(v_mctx_2403_);
lean_dec(v___x_2402_);
v___x_2408_ = lean_box(0);
v_isShared_2409_ = v_isSharedCheck_2432_;
goto v_resetjp_2407_;
}
v_resetjp_2407_:
{
lean_object* v___x_2410_; lean_object* v___x_2412_; 
v___x_2410_ = lean_obj_once(&l_Lean_Meta_saveEqnAffectingOptions___closed__6, &l_Lean_Meta_saveEqnAffectingOptions___closed__6_once, _init_l_Lean_Meta_saveEqnAffectingOptions___closed__6);
if (v_isShared_2409_ == 0)
{
lean_ctor_set(v___x_2408_, 1, v___x_2410_);
v___x_2412_ = v___x_2408_;
goto v_reusejp_2411_;
}
else
{
lean_object* v_reuseFailAlloc_2431_; 
v_reuseFailAlloc_2431_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2431_, 0, v_mctx_2403_);
lean_ctor_set(v_reuseFailAlloc_2431_, 1, v___x_2410_);
lean_ctor_set(v_reuseFailAlloc_2431_, 2, v_zetaDeltaFVarIds_2404_);
lean_ctor_set(v_reuseFailAlloc_2431_, 3, v_postponed_2405_);
lean_ctor_set(v_reuseFailAlloc_2431_, 4, v_diag_2406_);
v___x_2412_ = v_reuseFailAlloc_2431_;
goto v_reusejp_2411_;
}
v_reusejp_2411_:
{
lean_object* v___x_2413_; lean_object* v_r_2414_; 
v___x_2413_ = lean_st_ref_put(v___y_2373_, v___x_2412_);
lean_inc(v___y_2375_);
lean_inc_ref(v___y_2374_);
lean_inc(v___y_2373_);
lean_inc_ref(v___y_2372_);
v_r_2414_ = lean_apply_5(v_x_2370_, v___y_2372_, v___y_2373_, v___y_2374_, v___y_2375_, lean_box(0));
if (lean_ptr_tag(v_r_2414_) == 0)
{
lean_object* v_a_2415_; lean_object* v___x_2417_; uint8_t v_isShared_2418_; uint8_t v_isSharedCheck_2425_; 
v_a_2415_ = lean_ctor_get(v_r_2414_, 0);
v_isSharedCheck_2425_ = !lean_is_exclusive(v_r_2414_);
if (v_isSharedCheck_2425_ == 0)
{
v___x_2417_ = v_r_2414_;
v_isShared_2418_ = v_isSharedCheck_2425_;
goto v_resetjp_2416_;
}
else
{
lean_inc(v_a_2415_);
lean_dec(v_r_2414_);
v___x_2417_ = lean_box(0);
v_isShared_2418_ = v_isSharedCheck_2425_;
goto v_resetjp_2416_;
}
v_resetjp_2416_:
{
lean_object* v___x_2420_; 
lean_inc(v_a_2415_);
if (v_isShared_2418_ == 0)
{
lean_ctor_set_tag(v___x_2417_, 1);
v___x_2420_ = v___x_2417_;
goto v_reusejp_2419_;
}
else
{
lean_object* v_reuseFailAlloc_2424_; 
v_reuseFailAlloc_2424_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2424_, 0, v_a_2415_);
v___x_2420_ = v_reuseFailAlloc_2424_;
goto v_reusejp_2419_;
}
v_reusejp_2419_:
{
lean_object* v___y_2421_; uint8_t v___y_2422_; uint8_t v_tag_2423_; 
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_getUnfoldEqnFor_x3f_spec__1_spec__1___redArg___lam__0(v___y_2375_, v_isExporting_2382_, v___x_2398_, v___y_2373_, v___x_2410_, v___x_2420_);
v___y_2421_ = _res.v0;
v___y_2422_ = _res.v1;
}
lean_dec_ref(v___x_2420_);
lean_dec(v___y_2421_);
v_tag_2423_ = 0;
struct lean_results_1 _res = {v_a_2415_, v_tag_2423_};
return _res;
}
}
}
else
{
lean_object* v_a_2426_; lean_object* v___x_2427_; lean_object* v___y_2428_; uint8_t v___y_2429_; uint8_t v_tag_2430_; 
v_a_2426_ = lean_ctor_get(v_r_2414_, 0);
lean_inc(v_a_2426_);
lean_dec_ref_known(v_r_2414_, 1);
v___x_2427_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_getUnfoldEqnFor_x3f_spec__1_spec__1___redArg___lam__0(v___y_2375_, v_isExporting_2382_, v___x_2398_, v___y_2373_, v___x_2410_, v___x_2427_);
v___y_2428_ = _res.v0;
v___y_2429_ = _res.v1;
}
lean_dec(v___y_2428_);
v_tag_2430_ = 1;
struct lean_results_1 _res = {v_a_2426_, v_tag_2430_};
return _res;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_getUnfoldEqnFor_x3f_spec__1_spec__1___redArg___boxed(lean_object* v_x_2439_, lean_object* v_isExporting_2440_, lean_object* v___y_2441_, lean_object* v___y_2442_, lean_object* v___y_2443_, lean_object* v___y_2444_, lean_object* v___y_2445_){
_start:
{
uint8_t v_isExporting_boxed_2446_; lean_object* v_res_2447_; 
v_isExporting_boxed_2446_ = lean_unbox(v_isExporting_2440_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_getUnfoldEqnFor_x3f_spec__1_spec__1___redArg(v_x_2439_, v_isExporting_boxed_2446_, v___y_2441_, v___y_2442_, v___y_2443_, v___y_2444_);
v_res_2447_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2447_, 0, _res.v0);
}
lean_dec(v___y_2444_);
lean_dec_ref(v___y_2443_);
lean_dec(v___y_2442_);
lean_dec_ref(v___y_2441_);
return v_res_2447_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00Lean_Meta_getUnfoldEqnFor_x3f_spec__1___redArg(lean_object* v_x_2448_, uint8_t v_when_2449_, lean_object* v___y_2450_, lean_object* v___y_2451_, lean_object* v___y_2452_, lean_object* v___y_2453_){
_start:
{
if (v_when_2449_ == 0)
{
lean_object* v___x_2455_; 
lean_inc(v___y_2453_);
lean_inc_ref(v___y_2452_);
lean_inc(v___y_2451_);
lean_inc_ref(v___y_2450_);
v___x_2455_ = lean_apply_5(v_x_2448_, v___y_2450_, v___y_2451_, v___y_2452_, v___y_2453_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2455_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2455_);
lean_dec_ref(v___x_2455_);
return _res;
}
else
{
uint8_t v___x_2456_; 
v___x_2456_ = 0;
return l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_getUnfoldEqnFor_x3f_spec__1_spec__1___redArg(v_x_2448_, v___x_2456_, v___y_2450_, v___y_2451_, v___y_2452_, v___y_2453_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Meta_getUnfoldEqnFor_x3f_spec__1___redArg___boxed(lean_object* v_x_2459_, lean_object* v_when_2460_, lean_object* v___y_2461_, lean_object* v___y_2462_, lean_object* v___y_2463_, lean_object* v___y_2464_, lean_object* v___y_2465_){
_start:
{
uint8_t v_when_boxed_2466_; lean_object* v_res_2467_; 
v_when_boxed_2466_ = lean_unbox(v_when_2460_);
{
struct lean_results_1 _res = l_Lean_withoutExporting___at___00Lean_Meta_getUnfoldEqnFor_x3f_spec__1___redArg(v_x_2459_, v_when_boxed_2466_, v___y_2461_, v___y_2462_, v___y_2463_, v___y_2464_);
v_res_2467_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2467_, 0, _res.v0);
}
lean_dec(v___y_2464_);
lean_dec_ref(v___y_2463_);
lean_dec(v___y_2462_);
lean_dec_ref(v___y_2461_);
return v_res_2467_;
}
}
static lean_object* _init_l_Lean_Meta_getUnfoldEqnFor_x3f___lam__1___closed__1(void){
_start:
{
lean_object* v___x_2469_; lean_object* v___x_2470_; 
v___x_2469_ = ((lean_object*)(l_Lean_Meta_getUnfoldEqnFor_x3f___lam__1___closed__0));
v___x_2470_ = l_Lean_stringToMessageData(v___x_2469_);
return v___x_2470_;
}
}
static lean_object* _init_l_Lean_Meta_getUnfoldEqnFor_x3f___lam__1___closed__3(void){
_start:
{
lean_object* v___x_2472_; lean_object* v___x_2473_; 
v___x_2472_ = ((lean_object*)(l_Lean_Meta_getUnfoldEqnFor_x3f___lam__1___closed__2));
v___x_2473_ = l_Lean_stringToMessageData(v___x_2472_);
return v___x_2473_;
}
}
static lean_object* _init_l_Lean_Meta_getUnfoldEqnFor_x3f___lam__1___closed__4(void){
_start:
{
lean_object* v___x_2474_; lean_object* v___x_2475_; 
v___x_2474_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_registerEqnThms_spec__2___closed__4));
v___x_2475_ = l_Lean_stringToMessageData(v___x_2474_);
return v___x_2475_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getUnfoldEqnFor_x3f___lam__1(lean_object* v_declName_2476_, uint8_t v_nonRec_2477_, lean_object* v___y_2478_, lean_object* v___y_2479_, lean_object* v___y_2480_, lean_object* v___y_2481_){
_start:
{
lean_object* v___x_2483_; lean_object* v_env_2484_; lean_object* v___x_2485_; lean_object* v___x_2486_; lean_object* v___x_2487_; lean_object* v___f_2488_; uint8_t v___x_2489_; lean_object* v___y_2490_; uint8_t v___y_2491_; 
v___x_2483_ = lean_st_ref_get(v___y_2481_);
v_env_2484_ = lean_ctor_get(v___x_2483_, 0);
lean_inc_ref(v_env_2484_);
lean_dec(v___x_2483_);
v___x_2485_ = ((lean_object*)(l_Lean_Meta_unfoldThmSuffix___closed__0));
lean_inc(v_declName_2476_);
v___x_2486_ = l_Lean_Meta_mkEqLikeNameFor(v_env_2484_, v_declName_2476_, v___x_2485_);
v___x_2487_ = lean_box(v_nonRec_2477_);
lean_inc(v___x_2486_);
v___f_2488_ = lean_alloc_closure((void*)(l_Lean_Meta_getUnfoldEqnFor_x3f___lam__0___boxed), 8, 3);
lean_closure_set(v___f_2488_, 0, v_declName_2476_);
lean_closure_set(v___f_2488_, 1, v___x_2487_);
lean_closure_set(v___f_2488_, 2, v___x_2486_);
v___x_2489_ = 1;
{
struct lean_results_1 _res = l_Lean_withoutExporting___at___00Lean_Meta_getUnfoldEqnFor_x3f_spec__1___redArg(v___f_2488_, v___x_2489_, v___y_2478_, v___y_2479_, v___y_2480_, v___y_2481_);
v___y_2490_ = _res.v0;
v___y_2491_ = _res.v1;
}
if (v___y_2491_ == 0)
{
if (lean_obj_tag(v___y_2490_) == 1)
{
lean_object* v_val_2492_; uint8_t v___x_2493_; 
v_val_2492_ = lean_ctor_get(v___y_2490_, 0);
v___x_2493_ = lean_name_eq(v_val_2492_, v___x_2486_);
if (v___x_2493_ == 0)
{
lean_object* v___x_2494_; lean_object* v___x_2495_; lean_object* v___x_2496_; lean_object* v___x_2497_; lean_object* v___x_2498_; lean_object* v___x_2499_; lean_object* v___x_2500_; lean_object* v___x_2501_; lean_object* v___x_2502_; lean_object* v___y_2503_; uint8_t v___y_2504_; uint8_t v_tag_2505_; 
lean_inc(v_val_2492_);
lean_dec_ref_known(v___y_2490_, 1);
v___x_2494_ = lean_obj_once(&l_Lean_Meta_getUnfoldEqnFor_x3f___lam__1___closed__1, &l_Lean_Meta_getUnfoldEqnFor_x3f___lam__1___closed__1_once, _init_l_Lean_Meta_getUnfoldEqnFor_x3f___lam__1___closed__1);
v___x_2495_ = l_Lean_MessageData_ofName(v_val_2492_);
v___x_2496_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2496_, 0, v___x_2494_);
lean_ctor_set(v___x_2496_, 1, v___x_2495_);
v___x_2497_ = lean_obj_once(&l_Lean_Meta_getUnfoldEqnFor_x3f___lam__1___closed__3, &l_Lean_Meta_getUnfoldEqnFor_x3f___lam__1___closed__3_once, _init_l_Lean_Meta_getUnfoldEqnFor_x3f___lam__1___closed__3);
v___x_2498_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2498_, 0, v___x_2496_);
lean_ctor_set(v___x_2498_, 1, v___x_2497_);
v___x_2499_ = l_Lean_MessageData_ofName(v___x_2486_);
v___x_2500_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2500_, 0, v___x_2498_);
lean_ctor_set(v___x_2500_, 1, v___x_2499_);
v___x_2501_ = lean_obj_once(&l_Lean_Meta_getUnfoldEqnFor_x3f___lam__1___closed__4, &l_Lean_Meta_getUnfoldEqnFor_x3f___lam__1___closed__4_once, _init_l_Lean_Meta_getUnfoldEqnFor_x3f___lam__1___closed__4);
v___x_2502_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2502_, 0, v___x_2500_);
lean_ctor_set(v___x_2502_, 1, v___x_2501_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_getUnfoldEqnFor_x3f_spec__2___redArg(v___x_2502_, v___y_2478_, v___y_2479_, v___y_2480_, v___y_2481_);
v___y_2503_ = _res.v0;
v___y_2504_ = _res.v1;
}
v_tag_2505_ = 1;
struct lean_results_1 _res = {v___y_2503_, v_tag_2505_};
return _res;
}
else
{
lean_dec(v___x_2486_);
struct lean_results_1 _res = {v___y_2490_, v___y_2491_};
return _res;
}
}
else
{
lean_dec(v___x_2486_);
struct lean_results_1 _res = {v___y_2490_, v___y_2491_};
return _res;
}
}
else
{
lean_dec(v___x_2486_);
struct lean_results_1 _res = {v___y_2490_, v___y_2491_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getUnfoldEqnFor_x3f___lam__1___boxed(lean_object* v_declName_2506_, lean_object* v_nonRec_2507_, lean_object* v___y_2508_, lean_object* v___y_2509_, lean_object* v___y_2510_, lean_object* v___y_2511_, lean_object* v___y_2512_){
_start:
{
uint8_t v_nonRec_boxed_2513_; lean_object* v_res_2514_; 
v_nonRec_boxed_2513_ = lean_unbox(v_nonRec_2507_);
{
struct lean_results_1 _res = l_Lean_Meta_getUnfoldEqnFor_x3f___lam__1(v_declName_2506_, v_nonRec_boxed_2513_, v___y_2508_, v___y_2509_, v___y_2510_, v___y_2511_);
v_res_2514_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2514_, 0, _res.v0);
}
lean_dec(v___y_2511_);
lean_dec_ref(v___y_2510_);
lean_dec(v___y_2509_);
lean_dec_ref(v___y_2508_);
return v_res_2514_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getUnfoldEqnFor_x3f(lean_object* v_declName_2515_, uint8_t v_nonRec_2516_, lean_object* v_a_2517_, lean_object* v_a_2518_, lean_object* v_a_2519_, lean_object* v_a_2520_){
_start:
{
lean_object* v___x_2522_; lean_object* v___f_2523_; lean_object* v___x_2524_; lean_object* v___x_2525_; lean_object* v___x_2526_; lean_object* v___x_2527_; 
v___x_2522_ = lean_box(v_nonRec_2516_);
v___f_2523_ = lean_alloc_closure((void*)(l_Lean_Meta_getUnfoldEqnFor_x3f___lam__1___boxed), 7, 2);
lean_closure_set(v___f_2523_, 0, v_declName_2515_);
lean_closure_set(v___f_2523_, 1, v___x_2522_);
v___x_2524_ = lean_unsigned_to_nat(32u);
v___x_2525_ = lean_mk_empty_array_with_capacity(v___x_2524_);
lean_dec_ref(v___x_2525_);
v___x_2526_ = lean_obj_once(&l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__1, &l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__1_once, _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__1);
v___x_2527_ = ((lean_object*)(l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__2));
return l_Lean_Meta_withLCtx___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore_spec__1___redArg(v___x_2526_, v___x_2527_, v___f_2523_, v_a_2517_, v_a_2518_, v_a_2519_, v_a_2520_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getUnfoldEqnFor_x3f___boxed(lean_object* v_declName_2530_, lean_object* v_nonRec_2531_, lean_object* v_a_2532_, lean_object* v_a_2533_, lean_object* v_a_2534_, lean_object* v_a_2535_, lean_object* v_a_2536_){
_start:
{
uint8_t v_nonRec_boxed_2537_; lean_object* v_res_2538_; 
v_nonRec_boxed_2537_ = lean_unbox(v_nonRec_2531_);
{
struct lean_results_1 _res = l_Lean_Meta_getUnfoldEqnFor_x3f(v_declName_2530_, v_nonRec_boxed_2537_, v_a_2532_, v_a_2533_, v_a_2534_, v_a_2535_);
v_res_2538_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2538_, 0, _res.v0);
}
lean_dec(v_a_2535_);
lean_dec_ref(v_a_2534_);
lean_dec(v_a_2533_);
lean_dec_ref(v_a_2532_);
return v_res_2538_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_getUnfoldEqnFor_x3f_spec__0(lean_object* v_declName_2539_, lean_object* v_as_2540_, lean_object* v_as_x27_2541_, lean_object* v_b_2542_, lean_object* v_a_2543_, lean_object* v___y_2544_, lean_object* v___y_2545_, lean_object* v___y_2546_, lean_object* v___y_2547_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_Meta_getUnfoldEqnFor_x3f_spec__0___redArg(v_declName_2539_, v_as_x27_2541_, v_b_2542_, v___y_2544_, v___y_2545_, v___y_2546_, v___y_2547_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_getUnfoldEqnFor_x3f_spec__0___boxed(lean_object* v_declName_2551_, lean_object* v_as_2552_, lean_object* v_as_x27_2553_, lean_object* v_b_2554_, lean_object* v_a_2555_, lean_object* v___y_2556_, lean_object* v___y_2557_, lean_object* v___y_2558_, lean_object* v___y_2559_, lean_object* v___y_2560_){
_start:
{
lean_object* v_res_2561_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Meta_getUnfoldEqnFor_x3f_spec__0(v_declName_2551_, v_as_2552_, v_as_x27_2553_, v_b_2554_, v_a_2555_, v___y_2556_, v___y_2557_, v___y_2558_, v___y_2559_);
v_res_2561_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2561_, 0, _res.v0);
}
lean_dec(v___y_2559_);
lean_dec_ref(v___y_2558_);
lean_dec(v___y_2557_);
lean_dec_ref(v___y_2556_);
lean_dec(v_as_x27_2553_);
lean_dec(v_as_2552_);
return v_res_2561_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00Lean_Meta_getUnfoldEqnFor_x3f_spec__1(lean_object* v_00_u03b1_2562_, lean_object* v_x_2563_, uint8_t v_when_2564_, lean_object* v___y_2565_, lean_object* v___y_2566_, lean_object* v___y_2567_, lean_object* v___y_2568_){
_start:
{
return l_Lean_withoutExporting___at___00Lean_Meta_getUnfoldEqnFor_x3f_spec__1___redArg(v_x_2563_, v_when_2564_, v___y_2565_, v___y_2566_, v___y_2567_, v___y_2568_);
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Meta_getUnfoldEqnFor_x3f_spec__1___boxed(lean_object* v_00_u03b1_2572_, lean_object* v_x_2573_, lean_object* v_when_2574_, lean_object* v___y_2575_, lean_object* v___y_2576_, lean_object* v___y_2577_, lean_object* v___y_2578_, lean_object* v___y_2579_){
_start:
{
uint8_t v_when_boxed_2580_; lean_object* v_res_2581_; 
v_when_boxed_2580_ = lean_unbox(v_when_2574_);
{
struct lean_results_1 _res = l_Lean_withoutExporting___at___00Lean_Meta_getUnfoldEqnFor_x3f_spec__1(v_00_u03b1_2572_, v_x_2573_, v_when_boxed_2580_, v___y_2575_, v___y_2576_, v___y_2577_, v___y_2578_);
v_res_2581_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2581_, 0, _res.v0);
}
lean_dec(v___y_2578_);
lean_dec_ref(v___y_2577_);
lean_dec(v___y_2576_);
lean_dec_ref(v___y_2575_);
return v_res_2581_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_getUnfoldEqnFor_x3f_spec__2(lean_object* v_00_u03b1_2582_, lean_object* v_msg_2583_, lean_object* v___y_2584_, lean_object* v___y_2585_, lean_object* v___y_2586_, lean_object* v___y_2587_){
_start:
{
return l_Lean_throwError___at___00Lean_Meta_getUnfoldEqnFor_x3f_spec__2___redArg(v_msg_2583_, v___y_2584_, v___y_2585_, v___y_2586_, v___y_2587_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_getUnfoldEqnFor_x3f_spec__2___boxed(lean_object* v_00_u03b1_2591_, lean_object* v_msg_2592_, lean_object* v___y_2593_, lean_object* v___y_2594_, lean_object* v___y_2595_, lean_object* v___y_2596_, lean_object* v___y_2597_){
_start:
{
lean_object* v_res_2598_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_getUnfoldEqnFor_x3f_spec__2(v_00_u03b1_2591_, v_msg_2592_, v___y_2593_, v___y_2594_, v___y_2595_, v___y_2596_);
v_res_2598_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2598_, 0, _res.v0);
}
lean_dec(v___y_2596_);
lean_dec_ref(v___y_2595_);
lean_dec(v___y_2594_);
lean_dec_ref(v___y_2593_);
return v_res_2598_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_getUnfoldEqnFor_x3f_spec__1_spec__1(lean_object* v_00_u03b1_2599_, lean_object* v_x_2600_, uint8_t v_isExporting_2601_, lean_object* v___y_2602_, lean_object* v___y_2603_, lean_object* v___y_2604_, lean_object* v___y_2605_){
_start:
{
return l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_getUnfoldEqnFor_x3f_spec__1_spec__1___redArg(v_x_2600_, v_isExporting_2601_, v___y_2602_, v___y_2603_, v___y_2604_, v___y_2605_);
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_getUnfoldEqnFor_x3f_spec__1_spec__1___boxed(lean_object* v_00_u03b1_2609_, lean_object* v_x_2610_, lean_object* v_isExporting_2611_, lean_object* v___y_2612_, lean_object* v___y_2613_, lean_object* v___y_2614_, lean_object* v___y_2615_, lean_object* v___y_2616_){
_start:
{
uint8_t v_isExporting_boxed_2617_; lean_object* v_res_2618_; 
v_isExporting_boxed_2617_ = lean_unbox(v_isExporting_2611_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_getUnfoldEqnFor_x3f_spec__1_spec__1(v_00_u03b1_2609_, v_x_2610_, v_isExporting_boxed_2617_, v___y_2612_, v___y_2613_, v___y_2614_, v___y_2615_);
v_res_2618_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2618_, 0, _res.v0);
}
lean_dec(v___y_2615_);
lean_dec_ref(v___y_2614_);
lean_dec(v___y_2613_);
lean_dec_ref(v___y_2612_);
return v_res_2618_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_2619_; lean_object* v___x_2620_; lean_object* v___x_2621_; 
v___x_2619_ = lean_unsigned_to_nat(32u);
v___x_2620_ = lean_mk_empty_array_with_capacity(v___x_2619_);
v___x_2621_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2621_, 0, v___x_2620_);
return v___x_2621_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__0___redArg___closed__1(void){
_start:
{
size_t v___x_2622_; lean_object* v___x_2623_; lean_object* v___x_2624_; lean_object* v___x_2625_; lean_object* v___x_2626_; lean_object* v___x_2627_; 
v___x_2622_ = ((size_t)5ULL);
v___x_2623_ = lean_unsigned_to_nat(0u);
v___x_2624_ = lean_unsigned_to_nat(32u);
v___x_2625_ = lean_mk_empty_array_with_capacity(v___x_2624_);
v___x_2626_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__0___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__0___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__0___redArg___closed__0);
v___x_2627_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2627_, 0, v___x_2626_);
lean_ctor_set(v___x_2627_, 1, v___x_2625_);
lean_ctor_set(v___x_2627_, 2, v___x_2623_);
lean_ctor_set(v___x_2627_, 3, v___x_2623_);
lean_ctor_set_usize(v___x_2627_, 4, v___x_2622_);
return v___x_2627_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__0___redArg(lean_object* v___y_2628_){
_start:
{
lean_object* v___x_2630_; lean_object* v_traceState_2631_; lean_object* v_traces_2632_; lean_object* v___x_2633_; lean_object* v_traceState_2634_; lean_object* v_env_2635_; lean_object* v_nextMacroScope_2636_; lean_object* v_ngen_2637_; lean_object* v_auxDeclNGen_2638_; lean_object* v_cache_2639_; lean_object* v_recordedDeps_2640_; lean_object* v_messages_2641_; lean_object* v_infoState_2642_; lean_object* v_snapshotTasks_2643_; lean_object* v___x_2645_; uint8_t v_isShared_2646_; uint8_t v_isSharedCheck_2662_; 
v___x_2630_ = lean_st_ref_get(v___y_2628_);
v_traceState_2631_ = lean_ctor_get(v___x_2630_, 4);
lean_inc_ref(v_traceState_2631_);
lean_dec(v___x_2630_);
v_traces_2632_ = lean_ctor_get(v_traceState_2631_, 0);
lean_inc_ref(v_traces_2632_);
lean_dec_ref(v_traceState_2631_);
v___x_2633_ = lean_st_ref_take(v___y_2628_);
v_traceState_2634_ = lean_ctor_get(v___x_2633_, 4);
v_env_2635_ = lean_ctor_get(v___x_2633_, 0);
v_nextMacroScope_2636_ = lean_ctor_get(v___x_2633_, 1);
v_ngen_2637_ = lean_ctor_get(v___x_2633_, 2);
v_auxDeclNGen_2638_ = lean_ctor_get(v___x_2633_, 3);
v_cache_2639_ = lean_ctor_get(v___x_2633_, 5);
v_recordedDeps_2640_ = lean_ctor_get(v___x_2633_, 6);
v_messages_2641_ = lean_ctor_get(v___x_2633_, 7);
v_infoState_2642_ = lean_ctor_get(v___x_2633_, 8);
v_snapshotTasks_2643_ = lean_ctor_get(v___x_2633_, 9);
v_isSharedCheck_2662_ = !lean_is_exclusive(v___x_2633_);
if (v_isSharedCheck_2662_ == 0)
{
v___x_2645_ = v___x_2633_;
v_isShared_2646_ = v_isSharedCheck_2662_;
goto v_resetjp_2644_;
}
else
{
lean_inc(v_snapshotTasks_2643_);
lean_inc(v_infoState_2642_);
lean_inc(v_messages_2641_);
lean_inc(v_recordedDeps_2640_);
lean_inc(v_cache_2639_);
lean_inc(v_traceState_2634_);
lean_inc(v_auxDeclNGen_2638_);
lean_inc(v_ngen_2637_);
lean_inc(v_nextMacroScope_2636_);
lean_inc(v_env_2635_);
lean_dec(v___x_2633_);
v___x_2645_ = lean_box(0);
v_isShared_2646_ = v_isSharedCheck_2662_;
goto v_resetjp_2644_;
}
v_resetjp_2644_:
{
uint64_t v_tid_2647_; lean_object* v___x_2649_; uint8_t v_isShared_2650_; uint8_t v_isSharedCheck_2660_; 
v_tid_2647_ = lean_ctor_get_uint64(v_traceState_2634_, sizeof(void*)*1);
v_isSharedCheck_2660_ = !lean_is_exclusive(v_traceState_2634_);
if (v_isSharedCheck_2660_ == 0)
{
lean_object* v_unused_2661_; 
v_unused_2661_ = lean_ctor_get(v_traceState_2634_, 0);
lean_dec(v_unused_2661_);
v___x_2649_ = v_traceState_2634_;
v_isShared_2650_ = v_isSharedCheck_2660_;
goto v_resetjp_2648_;
}
else
{
lean_dec(v_traceState_2634_);
v___x_2649_ = lean_box(0);
v_isShared_2650_ = v_isSharedCheck_2660_;
goto v_resetjp_2648_;
}
v_resetjp_2648_:
{
lean_object* v___x_2651_; lean_object* v___x_2653_; 
v___x_2651_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__0___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__0___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__0___redArg___closed__1);
if (v_isShared_2650_ == 0)
{
lean_ctor_set(v___x_2649_, 0, v___x_2651_);
v___x_2653_ = v___x_2649_;
goto v_reusejp_2652_;
}
else
{
lean_object* v_reuseFailAlloc_2659_; 
v_reuseFailAlloc_2659_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2659_, 0, v___x_2651_);
lean_ctor_set_uint64(v_reuseFailAlloc_2659_, sizeof(void*)*1, v_tid_2647_);
v___x_2653_ = v_reuseFailAlloc_2659_;
goto v_reusejp_2652_;
}
v_reusejp_2652_:
{
lean_object* v___x_2655_; 
if (v_isShared_2646_ == 0)
{
lean_ctor_set(v___x_2645_, 4, v___x_2653_);
v___x_2655_ = v___x_2645_;
goto v_reusejp_2654_;
}
else
{
lean_object* v_reuseFailAlloc_2658_; 
v_reuseFailAlloc_2658_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2658_, 0, v_env_2635_);
lean_ctor_set(v_reuseFailAlloc_2658_, 1, v_nextMacroScope_2636_);
lean_ctor_set(v_reuseFailAlloc_2658_, 2, v_ngen_2637_);
lean_ctor_set(v_reuseFailAlloc_2658_, 3, v_auxDeclNGen_2638_);
lean_ctor_set(v_reuseFailAlloc_2658_, 4, v___x_2653_);
lean_ctor_set(v_reuseFailAlloc_2658_, 5, v_cache_2639_);
lean_ctor_set(v_reuseFailAlloc_2658_, 6, v_recordedDeps_2640_);
lean_ctor_set(v_reuseFailAlloc_2658_, 7, v_messages_2641_);
lean_ctor_set(v_reuseFailAlloc_2658_, 8, v_infoState_2642_);
lean_ctor_set(v_reuseFailAlloc_2658_, 9, v_snapshotTasks_2643_);
v___x_2655_ = v_reuseFailAlloc_2658_;
goto v_reusejp_2654_;
}
v_reusejp_2654_:
{
lean_object* v___x_2656_; uint8_t v_tag_2657_; 
v___x_2656_ = lean_st_ref_put(v___y_2628_, v___x_2655_);
v_tag_2657_ = 0;
struct lean_results_1 _res = {v_traces_2632_, v_tag_2657_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__0___redArg___boxed(lean_object* v___y_2663_, lean_object* v___y_2664_){
_start:
{
lean_object* v_res_2665_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__0___redArg(v___y_2663_);
v_res_2665_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2665_, 0, _res.v0);
}
lean_dec(v___y_2663_);
return v_res_2665_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__0(lean_object* v___y_2666_, lean_object* v___y_2667_){
_start:
{
return l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__0___redArg(v___y_2667_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__0___boxed(lean_object* v___y_2671_, lean_object* v___y_2672_, lean_object* v___y_2673_){
_start:
{
lean_object* v_res_2674_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__0(v___y_2671_, v___y_2672_);
v_res_2674_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2674_, 0, _res.v0);
}
lean_dec(v___y_2672_);
lean_dec_ref(v___y_2671_);
return v_res_2674_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_(lean_object* v_____r_2675_, lean_object* v___y_2676_, lean_object* v___y_2677_){
_start:
{
uint8_t v___x_2679_; uint8_t v_tag_2680_; lean_object* v___x_2681_; 
v___x_2679_ = 0;
v_tag_2680_ = 0;
v___x_2681_ = lean_box(v___x_2679_);
struct lean_results_1 _res = {v___x_2681_, v_tag_2680_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2____boxed(lean_object* v_____r_2682_, lean_object* v___y_2683_, lean_object* v___y_2684_, lean_object* v___y_2685_){
_start:
{
lean_object* v_res_2686_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_(v_____r_2682_, v___y_2683_, v___y_2684_);
v_res_2686_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2686_, 0, _res.v0);
}
lean_dec(v___y_2684_);
lean_dec_ref(v___y_2683_);
return v_res_2686_;
}
}
static lean_object* _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__1___closed__1_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2688_; lean_object* v___x_2689_; 
v___x_2688_ = ((lean_object*)(l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__1___closed__0_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_));
v___x_2689_ = l_Lean_stringToMessageData(v___x_2688_);
return v___x_2689_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__1_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_(lean_object* v_name_2690_, lean_object* v_x_2691_, lean_object* v___y_2692_, lean_object* v___y_2693_){
_start:
{
lean_object* v___x_2695_; lean_object* v___x_2696_; lean_object* v___x_2697_; uint8_t v_tag_2698_; 
v___x_2695_ = lean_obj_once(&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__1___closed__1_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_, &l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__1___closed__1_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__1___closed__1_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_);
v___x_2696_ = l_Lean_MessageData_ofName(v_name_2690_);
v___x_2697_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2697_, 0, v___x_2695_);
lean_ctor_set(v___x_2697_, 1, v___x_2696_);
v_tag_2698_ = 0;
struct lean_results_1 _res = {v___x_2697_, v_tag_2698_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__1_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2____boxed(lean_object* v_name_2699_, lean_object* v_x_2700_, lean_object* v___y_2701_, lean_object* v___y_2702_, lean_object* v___y_2703_){
_start:
{
lean_object* v_res_2704_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__1_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_(v_name_2699_, v_x_2700_, v___y_2701_, v___y_2702_);
v_res_2704_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2704_, 0, _res.v0);
}
lean_dec(v___y_2702_);
lean_dec_ref(v___y_2701_);
lean_dec_ref(v_x_2700_);
return v_res_2704_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__1_spec__2___redArg(lean_object* v_x_2705_){
_start:
{
if (lean_ptr_tag(v_x_2705_) == 0)
{
lean_object* v_a_2707_; uint8_t v_tag_2708_; 
v_a_2707_ = lean_ctor_get(v_x_2705_, 0);
v_tag_2708_ = 1;
lean_inc(v_a_2707_);
struct lean_results_1 _res = {v_a_2707_, v_tag_2708_};
return _res;
}
else
{
lean_object* v_a_2709_; uint8_t v_tag_2710_; 
v_a_2709_ = lean_ctor_get(v_x_2705_, 0);
v_tag_2710_ = 0;
lean_inc(v_a_2709_);
struct lean_results_1 _res = {v_a_2709_, v_tag_2710_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__1_spec__2___redArg___boxed(lean_object* v_x_2711_, lean_object* v___y_2712_){
_start:
{
lean_object* v_res_2713_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__1_spec__2___redArg(v_x_2711_);
v_res_2713_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2713_, 0, _res.v0);
}
lean_dec_ref(v_x_2711_);
return v_res_2713_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__1_spec__3(lean_object* v_e_2714_){
_start:
{
if (lean_ptr_tag(v_e_2714_) == 0)
{
uint8_t v___x_2715_; 
v___x_2715_ = 2;
return v___x_2715_;
}
else
{
lean_object* v_a_2716_; uint8_t v___x_2717_; 
v_a_2716_ = lean_ctor_get(v_e_2714_, 0);
v___x_2717_ = lean_unbox(v_a_2716_);
if (v___x_2717_ == 0)
{
uint8_t v___x_2718_; 
v___x_2718_ = 1;
return v___x_2718_;
}
else
{
uint8_t v___x_2719_; 
v___x_2719_ = 0;
return v___x_2719_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__1_spec__3___boxed(lean_object* v_e_2720_){
_start:
{
uint8_t v_res_2721_; lean_object* v_r_2722_; 
v_res_2721_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__1_spec__3(v_e_2720_);
lean_dec_ref(v_e_2720_);
v_r_2722_ = lean_box(v_res_2721_);
return v_r_2722_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__1_spec__1_spec__2(size_t v_sz_2723_, size_t v_i_2724_, lean_object* v_bs_2725_){
_start:
{
uint8_t v___x_2726_; 
v___x_2726_ = lean_usize_dec_lt(v_i_2724_, v_sz_2723_);
if (v___x_2726_ == 0)
{
return v_bs_2725_;
}
else
{
lean_object* v_v_2727_; lean_object* v_msg_2728_; lean_object* v___x_2729_; lean_object* v_bs_x27_2730_; size_t v___x_2731_; size_t v___x_2732_; lean_object* v___x_2733_; 
v_v_2727_ = lean_array_uget_borrowed(v_bs_2725_, v_i_2724_);
v_msg_2728_ = lean_ctor_get(v_v_2727_, 1);
lean_inc_ref(v_msg_2728_);
v___x_2729_ = lean_unsigned_to_nat(0u);
v_bs_x27_2730_ = lean_array_uset(v_bs_2725_, v_i_2724_, v___x_2729_);
v___x_2731_ = ((size_t)1ULL);
v___x_2732_ = lean_usize_add(v_i_2724_, v___x_2731_);
v___x_2733_ = lean_array_uset(v_bs_x27_2730_, v_i_2724_, v_msg_2728_);
v_i_2724_ = v___x_2732_;
v_bs_2725_ = v___x_2733_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__1_spec__1_spec__2___boxed(lean_object* v_sz_2735_, lean_object* v_i_2736_, lean_object* v_bs_2737_){
_start:
{
size_t v_sz_boxed_2738_; size_t v_i_boxed_2739_; lean_object* v_res_2740_; 
v_sz_boxed_2738_ = lean_unbox_usize(v_sz_2735_);
lean_dec(v_sz_2735_);
v_i_boxed_2739_ = lean_unbox_usize(v_i_2736_);
lean_dec(v_i_2736_);
v_res_2740_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__1_spec__1_spec__2(v_sz_boxed_2738_, v_i_boxed_2739_, v_bs_2737_);
return v_res_2740_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__1_spec__1(lean_object* v_oldTraces_2741_, lean_object* v_data_2742_, lean_object* v_ref_2743_, lean_object* v_msg_2744_, lean_object* v___y_2745_, lean_object* v___y_2746_){
_start:
{
lean_object* v_toCold_2748_; lean_object* v_currRecDepth_2749_; lean_object* v_ref_2750_; uint16_t v_optionFlags_2751_; uint8_t v_suppressElabErrors_2752_; uint8_t v_checkDeprecated_2753_; uint8_t v_isRecordingDeps_2754_; lean_object* v_ref_2755_; lean_object* v___x_2756_; lean_object* v___x_2757_; lean_object* v_traceState_2758_; lean_object* v_traces_2759_; lean_object* v___x_2760_; size_t v_sz_2761_; size_t v___x_2762_; lean_object* v___x_2763_; lean_object* v_msg_2764_; lean_object* v___y_2765_; uint8_t v___y_2766_; lean_object* v___x_2767_; lean_object* v_traceState_2768_; lean_object* v_env_2769_; lean_object* v_nextMacroScope_2770_; lean_object* v_ngen_2771_; lean_object* v_auxDeclNGen_2772_; lean_object* v_cache_2773_; lean_object* v_recordedDeps_2774_; lean_object* v_messages_2775_; lean_object* v_infoState_2776_; lean_object* v_snapshotTasks_2777_; lean_object* v___x_2779_; uint8_t v_isShared_2780_; uint8_t v_isSharedCheck_2798_; 
v_toCold_2748_ = lean_ctor_get(v___y_2745_, 0);
v_currRecDepth_2749_ = lean_ctor_get(v___y_2745_, 1);
v_ref_2750_ = lean_ctor_get(v___y_2745_, 2);
v_optionFlags_2751_ = lean_ctor_get_uint16(v___y_2745_, sizeof(void*)*3);
v_suppressElabErrors_2752_ = lean_ctor_get_uint8(v___y_2745_, sizeof(void*)*3 + 2);
v_checkDeprecated_2753_ = lean_ctor_get_uint8(v___y_2745_, sizeof(void*)*3 + 3);
v_isRecordingDeps_2754_ = lean_ctor_get_uint8(v___y_2745_, sizeof(void*)*3 + 4);
v_ref_2755_ = l_Lean_replaceRef(v_ref_2743_, v_ref_2750_);
lean_inc(v_currRecDepth_2749_);
lean_inc_ref(v_toCold_2748_);
v___x_2756_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_2756_, 0, v_toCold_2748_);
lean_ctor_set(v___x_2756_, 1, v_currRecDepth_2749_);
lean_ctor_set(v___x_2756_, 2, v_ref_2755_);
lean_ctor_set_uint16(v___x_2756_, sizeof(void*)*3, v_optionFlags_2751_);
lean_ctor_set_uint8(v___x_2756_, sizeof(void*)*3 + 2, v_suppressElabErrors_2752_);
lean_ctor_set_uint8(v___x_2756_, sizeof(void*)*3 + 3, v_checkDeprecated_2753_);
lean_ctor_set_uint8(v___x_2756_, sizeof(void*)*3 + 4, v_isRecordingDeps_2754_);
v___x_2757_ = lean_st_ref_get(v___y_2746_);
v_traceState_2758_ = lean_ctor_get(v___x_2757_, 4);
lean_inc_ref(v_traceState_2758_);
lean_dec(v___x_2757_);
v_traces_2759_ = lean_ctor_get(v_traceState_2758_, 0);
lean_inc_ref(v_traces_2759_);
lean_dec_ref(v_traceState_2758_);
v___x_2760_ = l_Lean_PersistentArray_toArray___redArg(v_traces_2759_);
lean_dec_ref(v_traces_2759_);
v_sz_2761_ = lean_array_size(v___x_2760_);
v___x_2762_ = ((size_t)0ULL);
v___x_2763_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__1_spec__1_spec__2(v_sz_2761_, v___x_2762_, v___x_2760_);
v_msg_2764_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_msg_2764_, 0, v_data_2742_);
lean_ctor_set(v_msg_2764_, 1, v_msg_2744_);
lean_ctor_set(v_msg_2764_, 2, v___x_2763_);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2(v_msg_2764_, v___x_2756_, v___y_2746_);
v___y_2765_ = _res.v0;
v___y_2766_ = _res.v1;
}
lean_dec_ref_known(v___x_2756_, 3);
v___x_2767_ = lean_st_ref_take(v___y_2746_);
v_traceState_2768_ = lean_ctor_get(v___x_2767_, 4);
v_env_2769_ = lean_ctor_get(v___x_2767_, 0);
v_nextMacroScope_2770_ = lean_ctor_get(v___x_2767_, 1);
v_ngen_2771_ = lean_ctor_get(v___x_2767_, 2);
v_auxDeclNGen_2772_ = lean_ctor_get(v___x_2767_, 3);
v_cache_2773_ = lean_ctor_get(v___x_2767_, 5);
v_recordedDeps_2774_ = lean_ctor_get(v___x_2767_, 6);
v_messages_2775_ = lean_ctor_get(v___x_2767_, 7);
v_infoState_2776_ = lean_ctor_get(v___x_2767_, 8);
v_snapshotTasks_2777_ = lean_ctor_get(v___x_2767_, 9);
v_isSharedCheck_2798_ = !lean_is_exclusive(v___x_2767_);
if (v_isSharedCheck_2798_ == 0)
{
v___x_2779_ = v___x_2767_;
v_isShared_2780_ = v_isSharedCheck_2798_;
goto v_resetjp_2778_;
}
else
{
lean_inc(v_snapshotTasks_2777_);
lean_inc(v_infoState_2776_);
lean_inc(v_messages_2775_);
lean_inc(v_recordedDeps_2774_);
lean_inc(v_cache_2773_);
lean_inc(v_traceState_2768_);
lean_inc(v_auxDeclNGen_2772_);
lean_inc(v_ngen_2771_);
lean_inc(v_nextMacroScope_2770_);
lean_inc(v_env_2769_);
lean_dec(v___x_2767_);
v___x_2779_ = lean_box(0);
v_isShared_2780_ = v_isSharedCheck_2798_;
goto v_resetjp_2778_;
}
v_resetjp_2778_:
{
uint64_t v_tid_2781_; lean_object* v___x_2783_; uint8_t v_isShared_2784_; uint8_t v_isSharedCheck_2796_; 
v_tid_2781_ = lean_ctor_get_uint64(v_traceState_2768_, sizeof(void*)*1);
v_isSharedCheck_2796_ = !lean_is_exclusive(v_traceState_2768_);
if (v_isSharedCheck_2796_ == 0)
{
lean_object* v_unused_2797_; 
v_unused_2797_ = lean_ctor_get(v_traceState_2768_, 0);
lean_dec(v_unused_2797_);
v___x_2783_ = v_traceState_2768_;
v_isShared_2784_ = v_isSharedCheck_2796_;
goto v_resetjp_2782_;
}
else
{
lean_dec(v_traceState_2768_);
v___x_2783_ = lean_box(0);
v_isShared_2784_ = v_isSharedCheck_2796_;
goto v_resetjp_2782_;
}
v_resetjp_2782_:
{
lean_object* v___x_2785_; lean_object* v___x_2786_; lean_object* v___x_2787_; lean_object* v___x_2789_; 
v___x_2785_ = lean_box(0);
v___x_2786_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2786_, 0, v_ref_2743_);
lean_ctor_set(v___x_2786_, 1, v___y_2765_);
v___x_2787_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_2741_, v___x_2786_);
if (v_isShared_2784_ == 0)
{
lean_ctor_set(v___x_2783_, 0, v___x_2787_);
v___x_2789_ = v___x_2783_;
goto v_reusejp_2788_;
}
else
{
lean_object* v_reuseFailAlloc_2795_; 
v_reuseFailAlloc_2795_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2795_, 0, v___x_2787_);
lean_ctor_set_uint64(v_reuseFailAlloc_2795_, sizeof(void*)*1, v_tid_2781_);
v___x_2789_ = v_reuseFailAlloc_2795_;
goto v_reusejp_2788_;
}
v_reusejp_2788_:
{
lean_object* v___x_2791_; 
if (v_isShared_2780_ == 0)
{
lean_ctor_set(v___x_2779_, 4, v___x_2789_);
v___x_2791_ = v___x_2779_;
goto v_reusejp_2790_;
}
else
{
lean_object* v_reuseFailAlloc_2794_; 
v_reuseFailAlloc_2794_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2794_, 0, v_env_2769_);
lean_ctor_set(v_reuseFailAlloc_2794_, 1, v_nextMacroScope_2770_);
lean_ctor_set(v_reuseFailAlloc_2794_, 2, v_ngen_2771_);
lean_ctor_set(v_reuseFailAlloc_2794_, 3, v_auxDeclNGen_2772_);
lean_ctor_set(v_reuseFailAlloc_2794_, 4, v___x_2789_);
lean_ctor_set(v_reuseFailAlloc_2794_, 5, v_cache_2773_);
lean_ctor_set(v_reuseFailAlloc_2794_, 6, v_recordedDeps_2774_);
lean_ctor_set(v_reuseFailAlloc_2794_, 7, v_messages_2775_);
lean_ctor_set(v_reuseFailAlloc_2794_, 8, v_infoState_2776_);
lean_ctor_set(v_reuseFailAlloc_2794_, 9, v_snapshotTasks_2777_);
v___x_2791_ = v_reuseFailAlloc_2794_;
goto v_reusejp_2790_;
}
v_reusejp_2790_:
{
lean_object* v___x_2792_; uint8_t v_tag_2793_; 
v___x_2792_ = lean_st_ref_put(v___y_2746_, v___x_2791_);
v_tag_2793_ = 0;
struct lean_results_1 _res = {v___x_2785_, v_tag_2793_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__1_spec__1___boxed(lean_object* v_oldTraces_2799_, lean_object* v_data_2800_, lean_object* v_ref_2801_, lean_object* v_msg_2802_, lean_object* v___y_2803_, lean_object* v___y_2804_, lean_object* v___y_2805_){
_start:
{
lean_object* v_res_2806_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__1_spec__1(v_oldTraces_2799_, v_data_2800_, v_ref_2801_, v_msg_2802_, v___y_2803_, v___y_2804_);
v_res_2806_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2806_, 0, _res.v0);
}
lean_dec(v___y_2804_);
lean_dec_ref(v___y_2803_);
return v_res_2806_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__1___closed__1(void){
_start:
{
lean_object* v___x_2808_; lean_object* v___x_2809_; 
v___x_2808_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__1___closed__0));
v___x_2809_ = l_Lean_stringToMessageData(v___x_2808_);
return v___x_2809_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__1(lean_object* v_cls_2810_, uint8_t v_collapsed_2811_, lean_object* v_tag_2812_, lean_object* v_opts_2813_, uint8_t v_clsEnabled_2814_, lean_object* v_oldTraces_2815_, lean_object* v_msg_2816_, lean_object* v_resStartStop_2817_, lean_object* v___y_2818_, lean_object* v___y_2819_){
_start:
{
lean_object* v_fst_2821_; lean_object* v_snd_2822_; lean_object* v___y_2824_; lean_object* v___y_2825_; lean_object* v_data_2826_; lean_object* v_fst_2832_; lean_object* v_snd_2833_; lean_object* v___x_2834_; uint8_t v___x_2835_; lean_object* v___y_2837_; lean_object* v_a_2838_; uint8_t v___y_2853_; double v___y_2886_; 
v_fst_2821_ = lean_ctor_get(v_resStartStop_2817_, 0);
lean_inc(v_fst_2821_);
v_snd_2822_ = lean_ctor_get(v_resStartStop_2817_, 1);
lean_inc(v_snd_2822_);
lean_dec_ref(v_resStartStop_2817_);
v_fst_2832_ = lean_ctor_get(v_snd_2822_, 0);
lean_inc(v_fst_2832_);
v_snd_2833_ = lean_ctor_get(v_snd_2822_, 1);
lean_inc(v_snd_2833_);
lean_dec(v_snd_2822_);
v___x_2834_ = l_Lean_trace_profiler;
v___x_2835_ = l_Lean_Option_get___at___00Lean_Meta_saveEqnAffectingOptions_spec__0(v_opts_2813_, v___x_2834_);
if (v___x_2835_ == 0)
{
v___y_2853_ = v___x_2835_;
goto v___jp_2852_;
}
else
{
lean_object* v___x_2891_; uint8_t v___x_2892_; 
v___x_2891_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2892_ = l_Lean_Option_get___at___00Lean_Meta_saveEqnAffectingOptions_spec__0(v_opts_2813_, v___x_2891_);
if (v___x_2892_ == 0)
{
lean_object* v___x_2893_; lean_object* v___x_2894_; double v___x_2895_; double v___x_2896_; double v___x_2897_; 
v___x_2893_ = l_Lean_trace_profiler_threshold;
v___x_2894_ = l_Lean_Option_get___at___00Lean_Meta_withEqnOptions_spec__1(v_opts_2813_, v___x_2893_);
v___x_2895_ = lean_float_of_nat(v___x_2894_);
lean_dec(v___x_2894_);
v___x_2896_ = lean_float_of_bits(4652007308841189376ULL);
v___x_2897_ = lean_float_div(v___x_2895_, v___x_2896_);
v___y_2886_ = v___x_2897_;
goto v___jp_2885_;
}
else
{
lean_object* v___x_2898_; lean_object* v___x_2899_; double v___x_2900_; 
v___x_2898_ = l_Lean_trace_profiler_threshold;
v___x_2899_ = l_Lean_Option_get___at___00Lean_Meta_withEqnOptions_spec__1(v_opts_2813_, v___x_2898_);
v___x_2900_ = lean_float_of_nat(v___x_2899_);
lean_dec(v___x_2899_);
v___y_2886_ = v___x_2900_;
goto v___jp_2885_;
}
}
v___jp_2823_:
{
lean_object* v___y_2827_; uint8_t v___y_2828_; 
lean_inc(v___y_2825_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__1_spec__1(v_oldTraces_2815_, v_data_2826_, v___y_2825_, v___y_2824_, v___y_2818_, v___y_2819_);
v___y_2827_ = _res.v0;
v___y_2828_ = _res.v1;
}
if (v___y_2828_ == 0)
{
lean_object* v___y_2829_; uint8_t v___y_2830_; 
lean_dec(v___y_2827_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__1_spec__2___redArg(v_fst_2821_);
v___y_2829_ = _res.v0;
v___y_2830_ = _res.v1;
}
lean_dec(v_fst_2821_);
struct lean_results_1 _res = {v___y_2829_, v___y_2830_};
return _res;
}
else
{
uint8_t v_tag_2831_; 
lean_dec(v_fst_2821_);
v_tag_2831_ = 1;
struct lean_results_1 _res = {v___y_2827_, v_tag_2831_};
return _res;
}
}
v___jp_2836_:
{
uint8_t v_result_2839_; lean_object* v___x_2840_; lean_object* v___x_2841_; double v___x_2842_; lean_object* v_data_2843_; 
v_result_2839_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__1_spec__3(v_fst_2821_);
v___x_2840_ = lean_box(v_result_2839_);
v___x_2841_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2841_, 0, v___x_2840_);
v___x_2842_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_2812_);
lean_inc_ref(v___x_2841_);
lean_inc(v_cls_2810_);
v_data_2843_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_2843_, 0, v_cls_2810_);
lean_ctor_set(v_data_2843_, 1, v___x_2841_);
lean_ctor_set(v_data_2843_, 2, v_tag_2812_);
lean_ctor_set_float(v_data_2843_, sizeof(void*)*3, v___x_2842_);
lean_ctor_set_float(v_data_2843_, sizeof(void*)*3 + 8, v___x_2842_);
lean_ctor_set_uint8(v_data_2843_, sizeof(void*)*3 + 16, v_collapsed_2811_);
if (v___x_2835_ == 0)
{
lean_dec_ref_known(v___x_2841_, 1);
lean_dec(v_snd_2833_);
lean_dec(v_fst_2832_);
lean_dec_ref(v_tag_2812_);
lean_dec(v_cls_2810_);
v___y_2824_ = v_a_2838_;
v___y_2825_ = v___y_2837_;
v_data_2826_ = v_data_2843_;
goto v___jp_2823_;
}
else
{
lean_object* v_data_2844_; double v___x_2845_; double v___x_2846_; 
lean_dec_ref_known(v_data_2843_, 3);
v_data_2844_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_2844_, 0, v_cls_2810_);
lean_ctor_set(v_data_2844_, 1, v___x_2841_);
lean_ctor_set(v_data_2844_, 2, v_tag_2812_);
v___x_2845_ = lean_unbox_float(v_fst_2832_);
lean_dec(v_fst_2832_);
lean_ctor_set_float(v_data_2844_, sizeof(void*)*3, v___x_2845_);
v___x_2846_ = lean_unbox_float(v_snd_2833_);
lean_dec(v_snd_2833_);
lean_ctor_set_float(v_data_2844_, sizeof(void*)*3 + 8, v___x_2846_);
lean_ctor_set_uint8(v_data_2844_, sizeof(void*)*3 + 16, v_collapsed_2811_);
v___y_2824_ = v_a_2838_;
v___y_2825_ = v___y_2837_;
v_data_2826_ = v_data_2844_;
goto v___jp_2823_;
}
}
v___jp_2847_:
{
lean_object* v_ref_2848_; lean_object* v___x_2849_; 
v_ref_2848_ = lean_ctor_get(v___y_2818_, 2);
lean_inc(v___y_2819_);
lean_inc_ref(v___y_2818_);
lean_inc(v_fst_2821_);
v___x_2849_ = lean_apply_4(v_msg_2816_, v_fst_2821_, v___y_2818_, v___y_2819_, lean_box(0));
if (lean_ptr_tag(v___x_2849_) == 0)
{
lean_object* v_a_2850_; 
v_a_2850_ = lean_ctor_get(v___x_2849_, 0);
lean_inc(v_a_2850_);
lean_dec_ref_known(v___x_2849_, 1);
v___y_2837_ = v_ref_2848_;
v_a_2838_ = v_a_2850_;
goto v___jp_2836_;
}
else
{
lean_object* v___x_2851_; 
lean_dec_ref_known(v___x_2849_, 1);
v___x_2851_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__1___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__1___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__1___closed__1);
v___y_2837_ = v_ref_2848_;
v_a_2838_ = v___x_2851_;
goto v___jp_2836_;
}
}
v___jp_2852_:
{
if (v_clsEnabled_2814_ == 0)
{
if (v___y_2853_ == 0)
{
lean_object* v___x_2854_; lean_object* v_traceState_2855_; lean_object* v_env_2856_; lean_object* v_nextMacroScope_2857_; lean_object* v_ngen_2858_; lean_object* v_auxDeclNGen_2859_; lean_object* v_cache_2860_; lean_object* v_recordedDeps_2861_; lean_object* v_messages_2862_; lean_object* v_infoState_2863_; lean_object* v_snapshotTasks_2864_; lean_object* v___x_2866_; uint8_t v_isShared_2867_; uint8_t v_isSharedCheck_2884_; 
lean_dec(v_snd_2833_);
lean_dec(v_fst_2832_);
lean_dec_ref(v_msg_2816_);
lean_dec_ref(v_tag_2812_);
lean_dec(v_cls_2810_);
v___x_2854_ = lean_st_ref_take(v___y_2819_);
v_traceState_2855_ = lean_ctor_get(v___x_2854_, 4);
v_env_2856_ = lean_ctor_get(v___x_2854_, 0);
v_nextMacroScope_2857_ = lean_ctor_get(v___x_2854_, 1);
v_ngen_2858_ = lean_ctor_get(v___x_2854_, 2);
v_auxDeclNGen_2859_ = lean_ctor_get(v___x_2854_, 3);
v_cache_2860_ = lean_ctor_get(v___x_2854_, 5);
v_recordedDeps_2861_ = lean_ctor_get(v___x_2854_, 6);
v_messages_2862_ = lean_ctor_get(v___x_2854_, 7);
v_infoState_2863_ = lean_ctor_get(v___x_2854_, 8);
v_snapshotTasks_2864_ = lean_ctor_get(v___x_2854_, 9);
v_isSharedCheck_2884_ = !lean_is_exclusive(v___x_2854_);
if (v_isSharedCheck_2884_ == 0)
{
v___x_2866_ = v___x_2854_;
v_isShared_2867_ = v_isSharedCheck_2884_;
goto v_resetjp_2865_;
}
else
{
lean_inc(v_snapshotTasks_2864_);
lean_inc(v_infoState_2863_);
lean_inc(v_messages_2862_);
lean_inc(v_recordedDeps_2861_);
lean_inc(v_cache_2860_);
lean_inc(v_traceState_2855_);
lean_inc(v_auxDeclNGen_2859_);
lean_inc(v_ngen_2858_);
lean_inc(v_nextMacroScope_2857_);
lean_inc(v_env_2856_);
lean_dec(v___x_2854_);
v___x_2866_ = lean_box(0);
v_isShared_2867_ = v_isSharedCheck_2884_;
goto v_resetjp_2865_;
}
v_resetjp_2865_:
{
uint64_t v_tid_2868_; lean_object* v_traces_2869_; lean_object* v___x_2871_; uint8_t v_isShared_2872_; uint8_t v_isSharedCheck_2883_; 
v_tid_2868_ = lean_ctor_get_uint64(v_traceState_2855_, sizeof(void*)*1);
v_traces_2869_ = lean_ctor_get(v_traceState_2855_, 0);
v_isSharedCheck_2883_ = !lean_is_exclusive(v_traceState_2855_);
if (v_isSharedCheck_2883_ == 0)
{
v___x_2871_ = v_traceState_2855_;
v_isShared_2872_ = v_isSharedCheck_2883_;
goto v_resetjp_2870_;
}
else
{
lean_inc(v_traces_2869_);
lean_dec(v_traceState_2855_);
v___x_2871_ = lean_box(0);
v_isShared_2872_ = v_isSharedCheck_2883_;
goto v_resetjp_2870_;
}
v_resetjp_2870_:
{
lean_object* v___x_2873_; lean_object* v___x_2875_; 
v___x_2873_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_2815_, v_traces_2869_);
lean_dec_ref(v_traces_2869_);
if (v_isShared_2872_ == 0)
{
lean_ctor_set(v___x_2871_, 0, v___x_2873_);
v___x_2875_ = v___x_2871_;
goto v_reusejp_2874_;
}
else
{
lean_object* v_reuseFailAlloc_2882_; 
v_reuseFailAlloc_2882_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2882_, 0, v___x_2873_);
lean_ctor_set_uint64(v_reuseFailAlloc_2882_, sizeof(void*)*1, v_tid_2868_);
v___x_2875_ = v_reuseFailAlloc_2882_;
goto v_reusejp_2874_;
}
v_reusejp_2874_:
{
lean_object* v___x_2877_; 
if (v_isShared_2867_ == 0)
{
lean_ctor_set(v___x_2866_, 4, v___x_2875_);
v___x_2877_ = v___x_2866_;
goto v_reusejp_2876_;
}
else
{
lean_object* v_reuseFailAlloc_2881_; 
v_reuseFailAlloc_2881_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2881_, 0, v_env_2856_);
lean_ctor_set(v_reuseFailAlloc_2881_, 1, v_nextMacroScope_2857_);
lean_ctor_set(v_reuseFailAlloc_2881_, 2, v_ngen_2858_);
lean_ctor_set(v_reuseFailAlloc_2881_, 3, v_auxDeclNGen_2859_);
lean_ctor_set(v_reuseFailAlloc_2881_, 4, v___x_2875_);
lean_ctor_set(v_reuseFailAlloc_2881_, 5, v_cache_2860_);
lean_ctor_set(v_reuseFailAlloc_2881_, 6, v_recordedDeps_2861_);
lean_ctor_set(v_reuseFailAlloc_2881_, 7, v_messages_2862_);
lean_ctor_set(v_reuseFailAlloc_2881_, 8, v_infoState_2863_);
lean_ctor_set(v_reuseFailAlloc_2881_, 9, v_snapshotTasks_2864_);
v___x_2877_ = v_reuseFailAlloc_2881_;
goto v_reusejp_2876_;
}
v_reusejp_2876_:
{
lean_object* v___x_2878_; lean_object* v___y_2879_; uint8_t v___y_2880_; 
v___x_2878_ = lean_st_ref_put(v___y_2819_, v___x_2877_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__1_spec__2___redArg(v_fst_2821_);
v___y_2879_ = _res.v0;
v___y_2880_ = _res.v1;
}
lean_dec(v_fst_2821_);
struct lean_results_1 _res = {v___y_2879_, v___y_2880_};
return _res;
}
}
}
}
}
else
{
goto v___jp_2847_;
}
}
else
{
goto v___jp_2847_;
}
}
v___jp_2885_:
{
double v___x_2887_; double v___x_2888_; double v___x_2889_; uint8_t v___x_2890_; 
v___x_2887_ = lean_unbox_float(v_snd_2833_);
v___x_2888_ = lean_unbox_float(v_fst_2832_);
v___x_2889_ = lean_float_sub(v___x_2887_, v___x_2888_);
v___x_2890_ = lean_float_decLt(v___y_2886_, v___x_2889_);
v___y_2853_ = v___x_2890_;
goto v___jp_2852_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__1___boxed(lean_object* v_cls_2901_, lean_object* v_collapsed_2902_, lean_object* v_tag_2903_, lean_object* v_opts_2904_, lean_object* v_clsEnabled_2905_, lean_object* v_oldTraces_2906_, lean_object* v_msg_2907_, lean_object* v_resStartStop_2908_, lean_object* v___y_2909_, lean_object* v___y_2910_, lean_object* v___y_2911_){
_start:
{
uint8_t v_collapsed_boxed_2912_; uint8_t v_clsEnabled_boxed_2913_; lean_object* v_res_2914_; 
v_collapsed_boxed_2912_ = lean_unbox(v_collapsed_2902_);
v_clsEnabled_boxed_2913_ = lean_unbox(v_clsEnabled_2905_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__1(v_cls_2901_, v_collapsed_boxed_2912_, v_tag_2903_, v_opts_2904_, v_clsEnabled_boxed_2913_, v_oldTraces_2906_, v_msg_2907_, v_resStartStop_2908_, v___y_2909_, v___y_2910_);
v_res_2914_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2914_, 0, _res.v0);
}
lean_dec(v___y_2910_);
lean_dec_ref(v___y_2909_);
lean_dec_ref(v_opts_2904_);
return v_res_2914_;
}
}
static lean_object* _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__1_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2917_; lean_object* v___x_2918_; lean_object* v___x_2919_; 
v___x_2917_ = lean_obj_once(&l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__0, &l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__0_once, _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__0);
v___x_2918_ = lean_unsigned_to_nat(0u);
v___x_2919_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_2919_, 0, v___x_2918_);
lean_ctor_set(v___x_2919_, 1, v___x_2918_);
lean_ctor_set(v___x_2919_, 2, v___x_2918_);
lean_ctor_set(v___x_2919_, 3, v___x_2918_);
lean_ctor_set(v___x_2919_, 4, v___x_2917_);
lean_ctor_set(v___x_2919_, 5, v___x_2917_);
lean_ctor_set(v___x_2919_, 6, v___x_2917_);
lean_ctor_set(v___x_2919_, 7, v___x_2917_);
lean_ctor_set(v___x_2919_, 8, v___x_2917_);
lean_ctor_set(v___x_2919_, 9, v___x_2917_);
lean_ctor_set(v___x_2919_, 10, v___x_2917_);
return v___x_2919_;
}
}
static lean_object* _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__2_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2920_; lean_object* v___x_2921_; 
v___x_2920_ = lean_obj_once(&l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__0, &l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__0_once, _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__0);
v___x_2921_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2921_, 0, v___x_2920_);
lean_ctor_set(v___x_2921_, 1, v___x_2920_);
return v___x_2921_;
}
}
static lean_object* _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__3_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2922_; lean_object* v___x_2923_; lean_object* v___x_2924_; 
v___x_2922_ = lean_unsigned_to_nat(0u);
v___x_2923_ = lean_obj_once(&l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__0, &l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__0_once, _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__0);
v___x_2924_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2924_, 0, v___x_2923_);
lean_ctor_set(v___x_2924_, 1, v___x_2923_);
lean_ctor_set(v___x_2924_, 2, v___x_2922_);
return v___x_2924_;
}
}
static lean_object* _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__4_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2925_; lean_object* v___x_2926_; lean_object* v___x_2927_; lean_object* v___x_2928_; lean_object* v___x_2929_; lean_object* v___x_2930_; lean_object* v___x_2931_; 
v___x_2925_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_saveEqnAffectingOptions_spec__3___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_saveEqnAffectingOptions_spec__3___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_saveEqnAffectingOptions_spec__3___closed__0);
v___x_2926_ = lean_obj_once(&l_Lean_Meta_saveEqnAffectingOptions___closed__5, &l_Lean_Meta_saveEqnAffectingOptions___closed__5_once, _init_l_Lean_Meta_saveEqnAffectingOptions___closed__5);
v___x_2927_ = lean_obj_once(&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__3_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_, &l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__3_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__3_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_);
v___x_2928_ = lean_obj_once(&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__2_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_, &l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__2_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__2_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_);
v___x_2929_ = lean_obj_once(&l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__0, &l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__0_once, _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__0);
v___x_2930_ = lean_obj_once(&l_Lean_Meta_saveEqnAffectingOptions___closed__2, &l_Lean_Meta_saveEqnAffectingOptions___closed__2_once, _init_l_Lean_Meta_saveEqnAffectingOptions___closed__2);
v___x_2931_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_2931_, 0, v___x_2930_);
lean_ctor_set(v___x_2931_, 1, v___x_2929_);
lean_ctor_set(v___x_2931_, 2, v___x_2928_);
lean_ctor_set(v___x_2931_, 3, v___x_2929_);
lean_ctor_set(v___x_2931_, 4, v___x_2929_);
lean_ctor_set(v___x_2931_, 5, v___x_2929_);
lean_ctor_set(v___x_2931_, 6, v___x_2927_);
lean_ctor_set(v___x_2931_, 7, v___x_2926_);
lean_ctor_set(v___x_2931_, 8, v___x_2925_);
return v___x_2931_;
}
}
static lean_object* _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__5_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2932_; lean_object* v___x_2933_; 
v___x_2932_ = lean_obj_once(&l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__0, &l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__0_once, _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__0);
v___x_2933_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2933_, 0, v___x_2932_);
lean_ctor_set(v___x_2933_, 1, v___x_2932_);
lean_ctor_set(v___x_2933_, 2, v___x_2932_);
lean_ctor_set(v___x_2933_, 3, v___x_2932_);
lean_ctor_set(v___x_2933_, 4, v___x_2932_);
return v___x_2933_;
}
}
static lean_object* _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__8_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2937_; lean_object* v___x_2938_; lean_object* v___x_2939_; 
v___x_2937_ = ((lean_object*)(l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__7_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_));
v___x_2938_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_withEqnOptions_spec__2___closed__1));
v___x_2939_ = l_Lean_Name_append(v___x_2938_, v___x_2937_);
return v___x_2939_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_(lean_object* v___x_2940_, lean_object* v___f_2941_, lean_object* v_name_2942_, lean_object* v___y_2943_, lean_object* v___y_2944_){
_start:
{
lean_object* v_toCold_2946_; lean_object* v_options_2947_; uint8_t v_hasTrace_2948_; 
v_toCold_2946_ = lean_ctor_get(v___y_2943_, 0);
v_options_2947_ = lean_ctor_get(v_toCold_2946_, 2);
v_hasTrace_2948_ = lean_ctor_get_uint8(v_options_2947_, sizeof(void*)*1);
if (v_hasTrace_2948_ == 0)
{
lean_object* v___x_2949_; lean_object* v_env_2950_; lean_object* v___x_2951_; 
lean_dec_ref(v___f_2941_);
v___x_2949_ = lean_st_ref_get(v___y_2944_);
v_env_2950_ = lean_ctor_get(v___x_2949_, 0);
lean_inc_ref(v_env_2950_);
lean_dec(v___x_2949_);
lean_inc(v_name_2942_);
v___x_2951_ = l_Lean_Meta_declFromEqLikeName(v_env_2950_, v_name_2942_);
if (lean_obj_tag(v___x_2951_) == 1)
{
lean_object* v_val_2952_; lean_object* v_fst_2953_; lean_object* v_snd_2954_; lean_object* v___x_2955_; lean_object* v_env_2956_; lean_object* v___x_2957_; uint8_t v___x_2958_; 
v_val_2952_ = lean_ctor_get(v___x_2951_, 0);
lean_inc(v_val_2952_);
lean_dec_ref_known(v___x_2951_, 1);
v_fst_2953_ = lean_ctor_get(v_val_2952_, 0);
lean_inc_n(v_fst_2953_, 2);
v_snd_2954_ = lean_ctor_get(v_val_2952_, 1);
lean_inc_n(v_snd_2954_, 2);
lean_dec(v_val_2952_);
v___x_2955_ = lean_st_ref_get(v___y_2944_);
v_env_2956_ = lean_ctor_get(v___x_2955_, 0);
lean_inc_ref(v_env_2956_);
lean_dec(v___x_2955_);
v___x_2957_ = l_Lean_Meta_mkEqLikeNameFor(v_env_2956_, v_fst_2953_, v_snd_2954_);
v___x_2958_ = lean_name_eq(v_name_2942_, v___x_2957_);
lean_dec(v___x_2957_);
lean_dec(v_name_2942_);
if (v___x_2958_ == 0)
{
uint8_t v_tag_2959_; lean_object* v___x_2960_; 
lean_dec(v_snd_2954_);
lean_dec(v_fst_2953_);
lean_dec(v___x_2940_);
v_tag_2959_ = 0;
v___x_2960_ = lean_box(v_hasTrace_2948_);
struct lean_results_1 _res = {v___x_2960_, v_tag_2959_};
return _res;
}
else
{
uint8_t v___x_2961_; 
lean_inc(v_snd_2954_);
v___x_2961_ = l_Lean_Meta_isEqnReservedNameSuffix(v_snd_2954_);
if (v___x_2961_ == 0)
{
lean_object* v___x_2962_; uint8_t v___x_2963_; 
v___x_2962_ = ((lean_object*)(l_Lean_Meta_unfoldThmSuffix___closed__0));
v___x_2963_ = lean_string_dec_eq(v_snd_2954_, v___x_2962_);
lean_dec(v_snd_2954_);
if (v___x_2963_ == 0)
{
uint8_t v_tag_2964_; lean_object* v___x_2965_; 
lean_dec(v_fst_2953_);
lean_dec(v___x_2940_);
v_tag_2964_ = 0;
v___x_2965_ = lean_box(v_hasTrace_2948_);
struct lean_results_1 _res = {v___x_2965_, v_tag_2964_};
return _res;
}
else
{
uint8_t v___x_2966_; uint8_t v___x_2967_; uint8_t v___x_2968_; lean_object* v___x_2969_; uint64_t v___x_2970_; lean_object* v___x_2971_; lean_object* v___x_2972_; lean_object* v___x_2973_; lean_object* v___x_2974_; lean_object* v___x_2975_; lean_object* v___x_2976_; lean_object* v___x_2977_; lean_object* v___x_2978_; lean_object* v___x_2979_; lean_object* v___x_2980_; lean_object* v___x_2981_; lean_object* v___x_2982_; lean_object* v___y_2983_; uint8_t v___y_2984_; 
v___x_2966_ = 1;
v___x_2967_ = 0;
v___x_2968_ = 2;
v___x_2969_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v___x_2969_, 0, v___x_2961_);
lean_ctor_set_uint8(v___x_2969_, 1, v___x_2961_);
lean_ctor_set_uint8(v___x_2969_, 2, v___x_2961_);
lean_ctor_set_uint8(v___x_2969_, 3, v___x_2961_);
lean_ctor_set_uint8(v___x_2969_, 4, v___x_2961_);
lean_ctor_set_uint8(v___x_2969_, 5, v___x_2963_);
lean_ctor_set_uint8(v___x_2969_, 6, v___x_2963_);
lean_ctor_set_uint8(v___x_2969_, 7, v___x_2961_);
lean_ctor_set_uint8(v___x_2969_, 8, v___x_2963_);
lean_ctor_set_uint8(v___x_2969_, 9, v___x_2966_);
lean_ctor_set_uint8(v___x_2969_, 10, v___x_2967_);
lean_ctor_set_uint8(v___x_2969_, 11, v___x_2963_);
lean_ctor_set_uint8(v___x_2969_, 12, v___x_2963_);
lean_ctor_set_uint8(v___x_2969_, 13, v___x_2963_);
lean_ctor_set_uint8(v___x_2969_, 14, v___x_2968_);
lean_ctor_set_uint8(v___x_2969_, 15, v___x_2963_);
lean_ctor_set_uint8(v___x_2969_, 16, v___x_2963_);
lean_ctor_set_uint8(v___x_2969_, 17, v___x_2963_);
lean_ctor_set_uint8(v___x_2969_, 18, v___x_2963_);
lean_ctor_set_uint8(v___x_2969_, 19, v___x_2961_);
lean_ctor_set_uint8(v___x_2969_, 20, v___x_2963_);
v___x_2970_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_2969_);
v___x_2971_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_2971_, 0, v___x_2969_);
lean_ctor_set_uint64(v___x_2971_, sizeof(void*)*1, v___x_2970_);
v___x_2972_ = lean_unsigned_to_nat(0u);
v___x_2973_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__4);
v___x_2974_ = lean_obj_once(&l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__1, &l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__1_once, _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__1);
v___x_2975_ = ((lean_object*)(l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__0_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_));
v___x_2976_ = lean_box(0);
lean_inc(v___x_2940_);
v___x_2977_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_2977_, 0, v___x_2971_);
lean_ctor_set(v___x_2977_, 1, v___x_2940_);
lean_ctor_set(v___x_2977_, 2, v___x_2974_);
lean_ctor_set(v___x_2977_, 3, v___x_2975_);
lean_ctor_set(v___x_2977_, 4, v___x_2976_);
lean_ctor_set(v___x_2977_, 5, v___x_2972_);
lean_ctor_set(v___x_2977_, 6, v___x_2976_);
lean_ctor_set_uint8(v___x_2977_, sizeof(void*)*7, v___x_2961_);
lean_ctor_set_uint8(v___x_2977_, sizeof(void*)*7 + 1, v___x_2961_);
lean_ctor_set_uint8(v___x_2977_, sizeof(void*)*7 + 2, v___x_2961_);
lean_ctor_set_uint8(v___x_2977_, sizeof(void*)*7 + 3, v___x_2958_);
v___x_2978_ = lean_obj_once(&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__1_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_, &l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__1_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__1_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_);
v___x_2979_ = lean_obj_once(&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__4_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_, &l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__4_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__4_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_);
v___x_2980_ = lean_obj_once(&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__5_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_, &l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__5_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__5_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_);
v___x_2981_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2981_, 0, v___x_2978_);
lean_ctor_set(v___x_2981_, 1, v___x_2979_);
lean_ctor_set(v___x_2981_, 2, v___x_2940_);
lean_ctor_set(v___x_2981_, 3, v___x_2973_);
lean_ctor_set(v___x_2981_, 4, v___x_2980_);
v___x_2982_ = lean_st_mk_ref(v___x_2981_);
{
struct lean_results_1 _res = l_Lean_Meta_getUnfoldEqnFor_x3f(v_fst_2953_, v___x_2958_, v___x_2977_, v___x_2982_, v___y_2943_, v___y_2944_);
v___y_2983_ = _res.v0;
v___y_2984_ = _res.v1;
}
lean_dec_ref_known(v___x_2977_, 7);
if (v___y_2984_ == 0)
{
lean_object* v___x_2985_; 
v___x_2985_ = lean_st_ref_get(v___x_2982_);
lean_dec(v___x_2982_);
lean_dec(v___x_2985_);
if (!lean_is_scalar(v___y_2983_))
{
uint8_t v_tag_2988_; lean_object* v___x_2989_; 
lean_dec_ref_known(v___y_2983_, 1);
v_tag_2988_ = 0;
v___x_2989_ = lean_box(v___x_2963_);
struct lean_results_1 _res = {v___x_2989_, v_tag_2988_};
return _res;
}
else
{
uint8_t v_tag_2986_; lean_object* v___x_2987_; 
v_tag_2986_ = 0;
v___x_2987_ = lean_box(v___x_2961_);
struct lean_results_1 _res = {v___x_2987_, v_tag_2986_};
return _res;
}
}
else
{
uint8_t v_tag_2990_; 
lean_dec(v___x_2982_);
v_tag_2990_ = 1;
struct lean_results_1 _res = {v___y_2983_, v_tag_2990_};
return _res;
}
}
}
else
{
uint8_t v___x_2991_; uint8_t v___x_2992_; uint8_t v___x_2993_; lean_object* v___x_2994_; uint64_t v___x_2995_; lean_object* v___x_2996_; lean_object* v___x_2997_; lean_object* v___x_2998_; lean_object* v___x_2999_; lean_object* v___x_3000_; lean_object* v___x_3001_; lean_object* v___x_3002_; lean_object* v___x_3003_; lean_object* v___x_3004_; lean_object* v___x_3005_; lean_object* v___x_3006_; lean_object* v___x_3007_; lean_object* v___y_3008_; uint8_t v___y_3009_; 
lean_dec(v_snd_2954_);
v___x_2991_ = 1;
v___x_2992_ = 0;
v___x_2993_ = 2;
v___x_2994_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v___x_2994_, 0, v_hasTrace_2948_);
lean_ctor_set_uint8(v___x_2994_, 1, v_hasTrace_2948_);
lean_ctor_set_uint8(v___x_2994_, 2, v_hasTrace_2948_);
lean_ctor_set_uint8(v___x_2994_, 3, v_hasTrace_2948_);
lean_ctor_set_uint8(v___x_2994_, 4, v_hasTrace_2948_);
lean_ctor_set_uint8(v___x_2994_, 5, v___x_2961_);
lean_ctor_set_uint8(v___x_2994_, 6, v___x_2961_);
lean_ctor_set_uint8(v___x_2994_, 7, v_hasTrace_2948_);
lean_ctor_set_uint8(v___x_2994_, 8, v___x_2961_);
lean_ctor_set_uint8(v___x_2994_, 9, v___x_2991_);
lean_ctor_set_uint8(v___x_2994_, 10, v___x_2992_);
lean_ctor_set_uint8(v___x_2994_, 11, v___x_2961_);
lean_ctor_set_uint8(v___x_2994_, 12, v___x_2961_);
lean_ctor_set_uint8(v___x_2994_, 13, v___x_2961_);
lean_ctor_set_uint8(v___x_2994_, 14, v___x_2993_);
lean_ctor_set_uint8(v___x_2994_, 15, v___x_2961_);
lean_ctor_set_uint8(v___x_2994_, 16, v___x_2961_);
lean_ctor_set_uint8(v___x_2994_, 17, v___x_2961_);
lean_ctor_set_uint8(v___x_2994_, 18, v___x_2961_);
lean_ctor_set_uint8(v___x_2994_, 19, v_hasTrace_2948_);
lean_ctor_set_uint8(v___x_2994_, 20, v___x_2961_);
v___x_2995_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_2994_);
v___x_2996_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_2996_, 0, v___x_2994_);
lean_ctor_set_uint64(v___x_2996_, sizeof(void*)*1, v___x_2995_);
v___x_2997_ = lean_unsigned_to_nat(0u);
v___x_2998_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__4);
v___x_2999_ = lean_obj_once(&l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__1, &l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__1_once, _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__1);
v___x_3000_ = ((lean_object*)(l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__0_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_));
v___x_3001_ = lean_box(0);
lean_inc(v___x_2940_);
v___x_3002_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_3002_, 0, v___x_2996_);
lean_ctor_set(v___x_3002_, 1, v___x_2940_);
lean_ctor_set(v___x_3002_, 2, v___x_2999_);
lean_ctor_set(v___x_3002_, 3, v___x_3000_);
lean_ctor_set(v___x_3002_, 4, v___x_3001_);
lean_ctor_set(v___x_3002_, 5, v___x_2997_);
lean_ctor_set(v___x_3002_, 6, v___x_3001_);
lean_ctor_set_uint8(v___x_3002_, sizeof(void*)*7, v_hasTrace_2948_);
lean_ctor_set_uint8(v___x_3002_, sizeof(void*)*7 + 1, v_hasTrace_2948_);
lean_ctor_set_uint8(v___x_3002_, sizeof(void*)*7 + 2, v_hasTrace_2948_);
lean_ctor_set_uint8(v___x_3002_, sizeof(void*)*7 + 3, v___x_2958_);
v___x_3003_ = lean_obj_once(&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__1_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_, &l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__1_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__1_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_);
v___x_3004_ = lean_obj_once(&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__4_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_, &l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__4_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__4_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_);
v___x_3005_ = lean_obj_once(&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__5_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_, &l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__5_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__5_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_);
v___x_3006_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3006_, 0, v___x_3003_);
lean_ctor_set(v___x_3006_, 1, v___x_3004_);
lean_ctor_set(v___x_3006_, 2, v___x_2940_);
lean_ctor_set(v___x_3006_, 3, v___x_2998_);
lean_ctor_set(v___x_3006_, 4, v___x_3005_);
v___x_3007_ = lean_st_mk_ref(v___x_3006_);
{
struct lean_results_1 _res = l_Lean_Meta_getEqnsFor_x3f(v_fst_2953_, v___x_3002_, v___x_3007_, v___y_2943_, v___y_2944_);
v___y_3008_ = _res.v0;
v___y_3009_ = _res.v1;
}
lean_dec_ref_known(v___x_3002_, 7);
if (v___y_3009_ == 0)
{
lean_object* v___x_3010_; 
v___x_3010_ = lean_st_ref_get(v___x_3007_);
lean_dec(v___x_3007_);
lean_dec(v___x_3010_);
if (!lean_is_scalar(v___y_3008_))
{
uint8_t v_tag_3013_; lean_object* v___x_3014_; 
lean_dec_ref_known(v___y_3008_, 1);
v_tag_3013_ = 0;
v___x_3014_ = lean_box(v___x_2961_);
struct lean_results_1 _res = {v___x_3014_, v_tag_3013_};
return _res;
}
else
{
uint8_t v_tag_3011_; lean_object* v___x_3012_; 
v_tag_3011_ = 0;
v___x_3012_ = lean_box(v_hasTrace_2948_);
struct lean_results_1 _res = {v___x_3012_, v_tag_3011_};
return _res;
}
}
else
{
uint8_t v_tag_3015_; 
lean_dec(v___x_3007_);
v_tag_3015_ = 1;
struct lean_results_1 _res = {v___y_3008_, v_tag_3015_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3016_; lean_object* v___x_3017_; 
lean_dec(v___x_2951_);
lean_dec(v_name_2942_);
lean_dec(v___x_2940_);
v_tag_3016_ = 0;
v___x_3017_ = lean_box(v_hasTrace_2948_);
struct lean_results_1 _res = {v___x_3017_, v_tag_3016_};
return _res;
}
}
else
{
lean_object* v_inheritedTraceOptions_3018_; lean_object* v___f_3019_; lean_object* v___x_3020_; lean_object* v___x_3021_; lean_object* v___x_3022_; uint8_t v___x_3023_; lean_object* v___y_3025_; lean_object* v___y_3026_; lean_object* v_a_3027_; lean_object* v___y_3041_; lean_object* v___y_3042_; lean_object* v_a_3043_; lean_object* v___y_3046_; lean_object* v___y_3047_; uint8_t v_a_3048_; lean_object* v___y_3052_; lean_object* v___y_3053_; lean_object* v_a_3054_; lean_object* v___y_3065_; lean_object* v___y_3066_; lean_object* v_a_3067_; lean_object* v___y_3070_; lean_object* v___y_3071_; uint8_t v_a_3072_; lean_object* v___y_3076_; lean_object* v___y_3077_; lean_object* v___y_3078_; 
v_inheritedTraceOptions_3018_ = lean_ctor_get(v_toCold_2946_, 11);
lean_inc(v_name_2942_);
v___f_3019_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__1_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2____boxed), 5, 1);
lean_closure_set(v___f_3019_, 0, v_name_2942_);
v___x_3020_ = ((lean_object*)(l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__7_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_));
v___x_3021_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_saveEqnAffectingOptions_spec__4___closed__0));
v___x_3022_ = lean_obj_once(&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__8_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_, &l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__8_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__8_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_);
v___x_3023_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3018_, v_options_2947_, v___x_3022_);
if (v___x_3023_ == 0)
{
lean_object* v___x_3202_; uint8_t v___x_3203_; 
v___x_3202_ = l_Lean_trace_profiler;
v___x_3203_ = l_Lean_Option_get___at___00Lean_Meta_saveEqnAffectingOptions_spec__0(v_options_2947_, v___x_3202_);
if (v___x_3203_ == 0)
{
lean_object* v___x_3204_; lean_object* v_env_3205_; lean_object* v___x_3206_; 
lean_dec_ref(v___f_3019_);
lean_dec_ref(v___f_2941_);
v___x_3204_ = lean_st_ref_get(v___y_2944_);
v_env_3205_ = lean_ctor_get(v___x_3204_, 0);
lean_inc_ref(v_env_3205_);
lean_dec(v___x_3204_);
lean_inc(v_name_2942_);
v___x_3206_ = l_Lean_Meta_declFromEqLikeName(v_env_3205_, v_name_2942_);
if (lean_obj_tag(v___x_3206_) == 1)
{
lean_object* v_val_3207_; lean_object* v_fst_3208_; lean_object* v_snd_3209_; lean_object* v___x_3210_; lean_object* v_env_3211_; lean_object* v___x_3212_; uint8_t v___x_3213_; 
v_val_3207_ = lean_ctor_get(v___x_3206_, 0);
lean_inc(v_val_3207_);
lean_dec_ref_known(v___x_3206_, 1);
v_fst_3208_ = lean_ctor_get(v_val_3207_, 0);
lean_inc_n(v_fst_3208_, 2);
v_snd_3209_ = lean_ctor_get(v_val_3207_, 1);
lean_inc_n(v_snd_3209_, 2);
lean_dec(v_val_3207_);
v___x_3210_ = lean_st_ref_get(v___y_2944_);
v_env_3211_ = lean_ctor_get(v___x_3210_, 0);
lean_inc_ref(v_env_3211_);
lean_dec(v___x_3210_);
v___x_3212_ = l_Lean_Meta_mkEqLikeNameFor(v_env_3211_, v_fst_3208_, v_snd_3209_);
v___x_3213_ = lean_name_eq(v_name_2942_, v___x_3212_);
lean_dec(v___x_3212_);
lean_dec(v_name_2942_);
if (v___x_3213_ == 0)
{
uint8_t v_tag_3214_; lean_object* v___x_3215_; 
lean_dec(v_snd_3209_);
lean_dec(v_fst_3208_);
lean_dec(v___x_2940_);
v_tag_3214_ = 0;
v___x_3215_ = lean_box(v___x_3203_);
struct lean_results_1 _res = {v___x_3215_, v_tag_3214_};
return _res;
}
else
{
uint8_t v___x_3216_; 
lean_inc(v_snd_3209_);
v___x_3216_ = l_Lean_Meta_isEqnReservedNameSuffix(v_snd_3209_);
if (v___x_3216_ == 0)
{
lean_object* v___x_3217_; uint8_t v___x_3218_; 
v___x_3217_ = ((lean_object*)(l_Lean_Meta_unfoldThmSuffix___closed__0));
v___x_3218_ = lean_string_dec_eq(v_snd_3209_, v___x_3217_);
lean_dec(v_snd_3209_);
if (v___x_3218_ == 0)
{
uint8_t v_tag_3219_; lean_object* v___x_3220_; 
lean_dec(v_fst_3208_);
lean_dec(v___x_2940_);
v_tag_3219_ = 0;
v___x_3220_ = lean_box(v___x_3203_);
struct lean_results_1 _res = {v___x_3220_, v_tag_3219_};
return _res;
}
else
{
uint8_t v___x_3221_; uint8_t v___x_3222_; uint8_t v___x_3223_; lean_object* v___x_3224_; uint64_t v___x_3225_; lean_object* v___x_3226_; lean_object* v___x_3227_; lean_object* v___x_3228_; lean_object* v___x_3229_; lean_object* v___x_3230_; lean_object* v___x_3231_; lean_object* v___x_3232_; lean_object* v___x_3233_; lean_object* v___x_3234_; lean_object* v___x_3235_; lean_object* v___x_3236_; lean_object* v___x_3237_; lean_object* v___y_3238_; uint8_t v___y_3239_; 
v___x_3221_ = 1;
v___x_3222_ = 0;
v___x_3223_ = 2;
v___x_3224_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v___x_3224_, 0, v___x_3216_);
lean_ctor_set_uint8(v___x_3224_, 1, v___x_3216_);
lean_ctor_set_uint8(v___x_3224_, 2, v___x_3216_);
lean_ctor_set_uint8(v___x_3224_, 3, v___x_3216_);
lean_ctor_set_uint8(v___x_3224_, 4, v___x_3216_);
lean_ctor_set_uint8(v___x_3224_, 5, v___x_3218_);
lean_ctor_set_uint8(v___x_3224_, 6, v___x_3218_);
lean_ctor_set_uint8(v___x_3224_, 7, v___x_3216_);
lean_ctor_set_uint8(v___x_3224_, 8, v___x_3218_);
lean_ctor_set_uint8(v___x_3224_, 9, v___x_3221_);
lean_ctor_set_uint8(v___x_3224_, 10, v___x_3222_);
lean_ctor_set_uint8(v___x_3224_, 11, v___x_3218_);
lean_ctor_set_uint8(v___x_3224_, 12, v___x_3218_);
lean_ctor_set_uint8(v___x_3224_, 13, v___x_3218_);
lean_ctor_set_uint8(v___x_3224_, 14, v___x_3223_);
lean_ctor_set_uint8(v___x_3224_, 15, v___x_3218_);
lean_ctor_set_uint8(v___x_3224_, 16, v___x_3218_);
lean_ctor_set_uint8(v___x_3224_, 17, v___x_3218_);
lean_ctor_set_uint8(v___x_3224_, 18, v___x_3218_);
lean_ctor_set_uint8(v___x_3224_, 19, v___x_3216_);
lean_ctor_set_uint8(v___x_3224_, 20, v___x_3218_);
v___x_3225_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_3224_);
v___x_3226_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_3226_, 0, v___x_3224_);
lean_ctor_set_uint64(v___x_3226_, sizeof(void*)*1, v___x_3225_);
v___x_3227_ = lean_unsigned_to_nat(0u);
v___x_3228_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__4);
v___x_3229_ = lean_obj_once(&l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__1, &l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__1_once, _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__1);
v___x_3230_ = ((lean_object*)(l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__0_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_));
v___x_3231_ = lean_box(0);
lean_inc(v___x_2940_);
v___x_3232_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_3232_, 0, v___x_3226_);
lean_ctor_set(v___x_3232_, 1, v___x_2940_);
lean_ctor_set(v___x_3232_, 2, v___x_3229_);
lean_ctor_set(v___x_3232_, 3, v___x_3230_);
lean_ctor_set(v___x_3232_, 4, v___x_3231_);
lean_ctor_set(v___x_3232_, 5, v___x_3227_);
lean_ctor_set(v___x_3232_, 6, v___x_3231_);
lean_ctor_set_uint8(v___x_3232_, sizeof(void*)*7, v___x_3216_);
lean_ctor_set_uint8(v___x_3232_, sizeof(void*)*7 + 1, v___x_3216_);
lean_ctor_set_uint8(v___x_3232_, sizeof(void*)*7 + 2, v___x_3216_);
lean_ctor_set_uint8(v___x_3232_, sizeof(void*)*7 + 3, v_hasTrace_2948_);
v___x_3233_ = lean_obj_once(&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__1_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_, &l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__1_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__1_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_);
v___x_3234_ = lean_obj_once(&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__4_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_, &l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__4_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__4_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_);
v___x_3235_ = lean_obj_once(&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__5_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_, &l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__5_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__5_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_);
v___x_3236_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3236_, 0, v___x_3233_);
lean_ctor_set(v___x_3236_, 1, v___x_3234_);
lean_ctor_set(v___x_3236_, 2, v___x_2940_);
lean_ctor_set(v___x_3236_, 3, v___x_3228_);
lean_ctor_set(v___x_3236_, 4, v___x_3235_);
v___x_3237_ = lean_st_mk_ref(v___x_3236_);
{
struct lean_results_1 _res = l_Lean_Meta_getUnfoldEqnFor_x3f(v_fst_3208_, v_hasTrace_2948_, v___x_3232_, v___x_3237_, v___y_2943_, v___y_2944_);
v___y_3238_ = _res.v0;
v___y_3239_ = _res.v1;
}
lean_dec_ref_known(v___x_3232_, 7);
if (v___y_3239_ == 0)
{
lean_object* v___x_3240_; 
v___x_3240_ = lean_st_ref_get(v___x_3237_);
lean_dec(v___x_3237_);
lean_dec(v___x_3240_);
if (!lean_is_scalar(v___y_3238_))
{
uint8_t v_tag_3243_; lean_object* v___x_3244_; 
lean_dec_ref_known(v___y_3238_, 1);
v_tag_3243_ = 0;
v___x_3244_ = lean_box(v___x_3218_);
struct lean_results_1 _res = {v___x_3244_, v_tag_3243_};
return _res;
}
else
{
uint8_t v_tag_3241_; lean_object* v___x_3242_; 
v_tag_3241_ = 0;
v___x_3242_ = lean_box(v___x_3216_);
struct lean_results_1 _res = {v___x_3242_, v_tag_3241_};
return _res;
}
}
else
{
uint8_t v_tag_3245_; 
lean_dec(v___x_3237_);
v_tag_3245_ = 1;
struct lean_results_1 _res = {v___y_3238_, v_tag_3245_};
return _res;
}
}
}
else
{
uint8_t v___x_3246_; uint8_t v___x_3247_; uint8_t v___x_3248_; lean_object* v___x_3249_; uint64_t v___x_3250_; lean_object* v___x_3251_; lean_object* v___x_3252_; lean_object* v___x_3253_; lean_object* v___x_3254_; lean_object* v___x_3255_; lean_object* v___x_3256_; lean_object* v___x_3257_; lean_object* v___x_3258_; lean_object* v___x_3259_; lean_object* v___x_3260_; lean_object* v___x_3261_; lean_object* v___x_3262_; lean_object* v___y_3263_; uint8_t v___y_3264_; 
lean_dec(v_snd_3209_);
v___x_3246_ = 1;
v___x_3247_ = 0;
v___x_3248_ = 2;
v___x_3249_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v___x_3249_, 0, v___x_3203_);
lean_ctor_set_uint8(v___x_3249_, 1, v___x_3203_);
lean_ctor_set_uint8(v___x_3249_, 2, v___x_3203_);
lean_ctor_set_uint8(v___x_3249_, 3, v___x_3203_);
lean_ctor_set_uint8(v___x_3249_, 4, v___x_3203_);
lean_ctor_set_uint8(v___x_3249_, 5, v___x_3216_);
lean_ctor_set_uint8(v___x_3249_, 6, v___x_3216_);
lean_ctor_set_uint8(v___x_3249_, 7, v___x_3203_);
lean_ctor_set_uint8(v___x_3249_, 8, v___x_3216_);
lean_ctor_set_uint8(v___x_3249_, 9, v___x_3246_);
lean_ctor_set_uint8(v___x_3249_, 10, v___x_3247_);
lean_ctor_set_uint8(v___x_3249_, 11, v___x_3216_);
lean_ctor_set_uint8(v___x_3249_, 12, v___x_3216_);
lean_ctor_set_uint8(v___x_3249_, 13, v___x_3216_);
lean_ctor_set_uint8(v___x_3249_, 14, v___x_3248_);
lean_ctor_set_uint8(v___x_3249_, 15, v___x_3216_);
lean_ctor_set_uint8(v___x_3249_, 16, v___x_3216_);
lean_ctor_set_uint8(v___x_3249_, 17, v___x_3216_);
lean_ctor_set_uint8(v___x_3249_, 18, v___x_3216_);
lean_ctor_set_uint8(v___x_3249_, 19, v___x_3203_);
lean_ctor_set_uint8(v___x_3249_, 20, v___x_3216_);
v___x_3250_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_3249_);
v___x_3251_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_3251_, 0, v___x_3249_);
lean_ctor_set_uint64(v___x_3251_, sizeof(void*)*1, v___x_3250_);
v___x_3252_ = lean_unsigned_to_nat(0u);
v___x_3253_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__4);
v___x_3254_ = lean_obj_once(&l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__1, &l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__1_once, _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__1);
v___x_3255_ = ((lean_object*)(l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__0_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_));
v___x_3256_ = lean_box(0);
lean_inc(v___x_2940_);
v___x_3257_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_3257_, 0, v___x_3251_);
lean_ctor_set(v___x_3257_, 1, v___x_2940_);
lean_ctor_set(v___x_3257_, 2, v___x_3254_);
lean_ctor_set(v___x_3257_, 3, v___x_3255_);
lean_ctor_set(v___x_3257_, 4, v___x_3256_);
lean_ctor_set(v___x_3257_, 5, v___x_3252_);
lean_ctor_set(v___x_3257_, 6, v___x_3256_);
lean_ctor_set_uint8(v___x_3257_, sizeof(void*)*7, v___x_3203_);
lean_ctor_set_uint8(v___x_3257_, sizeof(void*)*7 + 1, v___x_3203_);
lean_ctor_set_uint8(v___x_3257_, sizeof(void*)*7 + 2, v___x_3203_);
lean_ctor_set_uint8(v___x_3257_, sizeof(void*)*7 + 3, v_hasTrace_2948_);
v___x_3258_ = lean_obj_once(&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__1_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_, &l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__1_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__1_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_);
v___x_3259_ = lean_obj_once(&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__4_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_, &l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__4_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__4_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_);
v___x_3260_ = lean_obj_once(&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__5_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_, &l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__5_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__5_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_);
v___x_3261_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3261_, 0, v___x_3258_);
lean_ctor_set(v___x_3261_, 1, v___x_3259_);
lean_ctor_set(v___x_3261_, 2, v___x_2940_);
lean_ctor_set(v___x_3261_, 3, v___x_3253_);
lean_ctor_set(v___x_3261_, 4, v___x_3260_);
v___x_3262_ = lean_st_mk_ref(v___x_3261_);
{
struct lean_results_1 _res = l_Lean_Meta_getEqnsFor_x3f(v_fst_3208_, v___x_3257_, v___x_3262_, v___y_2943_, v___y_2944_);
v___y_3263_ = _res.v0;
v___y_3264_ = _res.v1;
}
lean_dec_ref_known(v___x_3257_, 7);
if (v___y_3264_ == 0)
{
lean_object* v___x_3265_; 
v___x_3265_ = lean_st_ref_get(v___x_3262_);
lean_dec(v___x_3262_);
lean_dec(v___x_3265_);
if (!lean_is_scalar(v___y_3263_))
{
uint8_t v_tag_3268_; lean_object* v___x_3269_; 
lean_dec_ref_known(v___y_3263_, 1);
v_tag_3268_ = 0;
v___x_3269_ = lean_box(v___x_3216_);
struct lean_results_1 _res = {v___x_3269_, v_tag_3268_};
return _res;
}
else
{
uint8_t v_tag_3266_; lean_object* v___x_3267_; 
v_tag_3266_ = 0;
v___x_3267_ = lean_box(v___x_3203_);
struct lean_results_1 _res = {v___x_3267_, v_tag_3266_};
return _res;
}
}
else
{
uint8_t v_tag_3270_; 
lean_dec(v___x_3262_);
v_tag_3270_ = 1;
struct lean_results_1 _res = {v___y_3263_, v_tag_3270_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3271_; lean_object* v___x_3272_; 
lean_dec(v___x_3206_);
lean_dec(v_name_2942_);
lean_dec(v___x_2940_);
v_tag_3271_ = 0;
v___x_3272_ = lean_box(v___x_3203_);
struct lean_results_1 _res = {v___x_3272_, v_tag_3271_};
return _res;
}
}
else
{
goto v___jp_3082_;
}
}
else
{
goto v___jp_3082_;
}
v___jp_3024_:
{
lean_object* v___x_3028_; double v___x_3029_; double v___x_3030_; double v___x_3031_; double v___x_3032_; double v___x_3033_; lean_object* v___x_3034_; lean_object* v___x_3035_; lean_object* v___x_3036_; lean_object* v___x_3037_; 
v___x_3028_ = lean_io_mono_nanos_now();
v___x_3029_ = lean_float_of_nat(v___y_3026_);
lean_dec(v___y_3026_);
v___x_3030_ = lean_float_of_bits(4741671816366391296ULL);
v___x_3031_ = lean_float_div(v___x_3029_, v___x_3030_);
v___x_3032_ = lean_float_of_nat(v___x_3028_);
lean_dec(v___x_3028_);
v___x_3033_ = lean_float_div(v___x_3032_, v___x_3030_);
v___x_3034_ = lean_box_float(v___x_3031_);
v___x_3035_ = lean_box_float(v___x_3033_);
v___x_3036_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3036_, 0, v___x_3034_);
lean_ctor_set(v___x_3036_, 1, v___x_3035_);
v___x_3037_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3037_, 0, v_a_3027_);
lean_ctor_set(v___x_3037_, 1, v___x_3036_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__1(v___x_3020_, v_hasTrace_2948_, v___x_3021_, v_options_2947_, v___x_3023_, v___y_3025_, v___f_3019_, v___x_3037_, v___y_2943_, v___y_2944_);
}
v___jp_3040_:
{
lean_object* v___x_3044_; 
v___x_3044_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3044_, 0, v_a_3043_);
v___y_3025_ = v___y_3041_;
v___y_3026_ = v___y_3042_;
v_a_3027_ = v___x_3044_;
goto v___jp_3024_;
}
v___jp_3045_:
{
lean_object* v___x_3049_; lean_object* v___x_3050_; 
v___x_3049_ = lean_box(v_a_3048_);
v___x_3050_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3050_, 0, v___x_3049_);
v___y_3025_ = v___y_3046_;
v___y_3026_ = v___y_3047_;
v_a_3027_ = v___x_3050_;
goto v___jp_3024_;
}
v___jp_3051_:
{
lean_object* v___x_3055_; double v___x_3056_; double v___x_3057_; lean_object* v___x_3058_; lean_object* v___x_3059_; lean_object* v___x_3060_; lean_object* v___x_3061_; 
v___x_3055_ = lean_io_get_num_heartbeats();
v___x_3056_ = lean_float_of_nat(v___y_3053_);
lean_dec(v___y_3053_);
v___x_3057_ = lean_float_of_nat(v___x_3055_);
lean_dec(v___x_3055_);
v___x_3058_ = lean_box_float(v___x_3056_);
v___x_3059_ = lean_box_float(v___x_3057_);
v___x_3060_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3060_, 0, v___x_3058_);
lean_ctor_set(v___x_3060_, 1, v___x_3059_);
v___x_3061_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3061_, 0, v_a_3054_);
lean_ctor_set(v___x_3061_, 1, v___x_3060_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__1(v___x_3020_, v_hasTrace_2948_, v___x_3021_, v_options_2947_, v___x_3023_, v___y_3052_, v___f_3019_, v___x_3061_, v___y_2943_, v___y_2944_);
}
v___jp_3064_:
{
lean_object* v___x_3068_; 
v___x_3068_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3068_, 0, v_a_3067_);
v___y_3052_ = v___y_3065_;
v___y_3053_ = v___y_3066_;
v_a_3054_ = v___x_3068_;
goto v___jp_3051_;
}
v___jp_3069_:
{
lean_object* v___x_3073_; lean_object* v___x_3074_; 
v___x_3073_ = lean_box(v_a_3072_);
v___x_3074_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3074_, 0, v___x_3073_);
v___y_3052_ = v___y_3070_;
v___y_3053_ = v___y_3071_;
v_a_3054_ = v___x_3074_;
goto v___jp_3051_;
}
v___jp_3075_:
{
if (lean_ptr_tag(v___y_3078_) == 0)
{
lean_object* v_a_3079_; uint8_t v___x_3080_; 
v_a_3079_ = lean_ctor_get(v___y_3078_, 0);
lean_inc(v_a_3079_);
lean_dec_ref_known(v___y_3078_, 1);
v___x_3080_ = lean_unbox(v_a_3079_);
lean_dec(v_a_3079_);
v___y_3070_ = v___y_3076_;
v___y_3071_ = v___y_3077_;
v_a_3072_ = v___x_3080_;
goto v___jp_3069_;
}
else
{
lean_object* v_a_3081_; 
v_a_3081_ = lean_ctor_get(v___y_3078_, 0);
lean_inc(v_a_3081_);
lean_dec_ref_known(v___y_3078_, 1);
v___y_3065_ = v___y_3076_;
v___y_3066_ = v___y_3077_;
v_a_3067_ = v_a_3081_;
goto v___jp_3064_;
}
}
v___jp_3082_:
{
lean_object* v___y_3083_; uint8_t v___y_3084_; lean_object* v___x_3085_; uint8_t v___x_3086_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__0___redArg(v___y_2944_);
v___y_3083_ = _res.v0;
v___y_3084_ = _res.v1;
}
v___x_3085_ = l_Lean_trace_profiler_useHeartbeats;
v___x_3086_ = l_Lean_Option_get___at___00Lean_Meta_saveEqnAffectingOptions_spec__0(v_options_2947_, v___x_3085_);
if (v___x_3086_ == 0)
{
lean_object* v___x_3087_; lean_object* v___x_3088_; lean_object* v_env_3089_; lean_object* v___x_3090_; 
lean_dec_ref(v___f_2941_);
v___x_3087_ = lean_io_mono_nanos_now();
v___x_3088_ = lean_st_ref_get(v___y_2944_);
v_env_3089_ = lean_ctor_get(v___x_3088_, 0);
lean_inc_ref(v_env_3089_);
lean_dec(v___x_3088_);
lean_inc(v_name_2942_);
v___x_3090_ = l_Lean_Meta_declFromEqLikeName(v_env_3089_, v_name_2942_);
if (lean_obj_tag(v___x_3090_) == 1)
{
lean_object* v_val_3091_; lean_object* v_fst_3092_; lean_object* v_snd_3093_; lean_object* v___x_3094_; lean_object* v_env_3095_; lean_object* v___x_3096_; uint8_t v___x_3097_; 
v_val_3091_ = lean_ctor_get(v___x_3090_, 0);
lean_inc(v_val_3091_);
lean_dec_ref_known(v___x_3090_, 1);
v_fst_3092_ = lean_ctor_get(v_val_3091_, 0);
lean_inc_n(v_fst_3092_, 2);
v_snd_3093_ = lean_ctor_get(v_val_3091_, 1);
lean_inc_n(v_snd_3093_, 2);
lean_dec(v_val_3091_);
v___x_3094_ = lean_st_ref_get(v___y_2944_);
v_env_3095_ = lean_ctor_get(v___x_3094_, 0);
lean_inc_ref(v_env_3095_);
lean_dec(v___x_3094_);
v___x_3096_ = l_Lean_Meta_mkEqLikeNameFor(v_env_3095_, v_fst_3092_, v_snd_3093_);
v___x_3097_ = lean_name_eq(v_name_2942_, v___x_3096_);
lean_dec(v___x_3096_);
lean_dec(v_name_2942_);
if (v___x_3097_ == 0)
{
lean_dec(v_snd_3093_);
lean_dec(v_fst_3092_);
lean_dec(v___x_2940_);
v___y_3046_ = v___y_3083_;
v___y_3047_ = v___x_3087_;
v_a_3048_ = v___x_3086_;
goto v___jp_3045_;
}
else
{
uint8_t v___x_3098_; 
lean_inc(v_snd_3093_);
v___x_3098_ = l_Lean_Meta_isEqnReservedNameSuffix(v_snd_3093_);
if (v___x_3098_ == 0)
{
lean_object* v___x_3099_; uint8_t v___x_3100_; 
v___x_3099_ = ((lean_object*)(l_Lean_Meta_unfoldThmSuffix___closed__0));
v___x_3100_ = lean_string_dec_eq(v_snd_3093_, v___x_3099_);
lean_dec(v_snd_3093_);
if (v___x_3100_ == 0)
{
lean_dec(v_fst_3092_);
lean_dec(v___x_2940_);
v___y_3046_ = v___y_3083_;
v___y_3047_ = v___x_3087_;
v_a_3048_ = v___x_3086_;
goto v___jp_3045_;
}
else
{
uint8_t v___x_3101_; uint8_t v___x_3102_; uint8_t v___x_3103_; lean_object* v___x_3104_; uint64_t v___x_3105_; lean_object* v___x_3106_; lean_object* v___x_3107_; lean_object* v___x_3108_; lean_object* v___x_3109_; lean_object* v___x_3110_; lean_object* v___x_3111_; lean_object* v___x_3112_; lean_object* v___x_3113_; lean_object* v___x_3114_; lean_object* v___x_3115_; lean_object* v___x_3116_; lean_object* v___x_3117_; lean_object* v___y_3118_; uint8_t v___y_3119_; 
v___x_3101_ = 1;
v___x_3102_ = 0;
v___x_3103_ = 2;
v___x_3104_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v___x_3104_, 0, v___x_3098_);
lean_ctor_set_uint8(v___x_3104_, 1, v___x_3098_);
lean_ctor_set_uint8(v___x_3104_, 2, v___x_3098_);
lean_ctor_set_uint8(v___x_3104_, 3, v___x_3098_);
lean_ctor_set_uint8(v___x_3104_, 4, v___x_3098_);
lean_ctor_set_uint8(v___x_3104_, 5, v___x_3100_);
lean_ctor_set_uint8(v___x_3104_, 6, v___x_3100_);
lean_ctor_set_uint8(v___x_3104_, 7, v___x_3098_);
lean_ctor_set_uint8(v___x_3104_, 8, v___x_3100_);
lean_ctor_set_uint8(v___x_3104_, 9, v___x_3101_);
lean_ctor_set_uint8(v___x_3104_, 10, v___x_3102_);
lean_ctor_set_uint8(v___x_3104_, 11, v___x_3100_);
lean_ctor_set_uint8(v___x_3104_, 12, v___x_3100_);
lean_ctor_set_uint8(v___x_3104_, 13, v___x_3100_);
lean_ctor_set_uint8(v___x_3104_, 14, v___x_3103_);
lean_ctor_set_uint8(v___x_3104_, 15, v___x_3100_);
lean_ctor_set_uint8(v___x_3104_, 16, v___x_3100_);
lean_ctor_set_uint8(v___x_3104_, 17, v___x_3100_);
lean_ctor_set_uint8(v___x_3104_, 18, v___x_3100_);
lean_ctor_set_uint8(v___x_3104_, 19, v___x_3098_);
lean_ctor_set_uint8(v___x_3104_, 20, v___x_3100_);
v___x_3105_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_3104_);
v___x_3106_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_3106_, 0, v___x_3104_);
lean_ctor_set_uint64(v___x_3106_, sizeof(void*)*1, v___x_3105_);
v___x_3107_ = lean_unsigned_to_nat(0u);
v___x_3108_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__4);
v___x_3109_ = lean_obj_once(&l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__1, &l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__1_once, _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__1);
v___x_3110_ = ((lean_object*)(l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__0_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_));
v___x_3111_ = lean_box(0);
lean_inc(v___x_2940_);
v___x_3112_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_3112_, 0, v___x_3106_);
lean_ctor_set(v___x_3112_, 1, v___x_2940_);
lean_ctor_set(v___x_3112_, 2, v___x_3109_);
lean_ctor_set(v___x_3112_, 3, v___x_3110_);
lean_ctor_set(v___x_3112_, 4, v___x_3111_);
lean_ctor_set(v___x_3112_, 5, v___x_3107_);
lean_ctor_set(v___x_3112_, 6, v___x_3111_);
lean_ctor_set_uint8(v___x_3112_, sizeof(void*)*7, v___x_3098_);
lean_ctor_set_uint8(v___x_3112_, sizeof(void*)*7 + 1, v___x_3098_);
lean_ctor_set_uint8(v___x_3112_, sizeof(void*)*7 + 2, v___x_3098_);
lean_ctor_set_uint8(v___x_3112_, sizeof(void*)*7 + 3, v_hasTrace_2948_);
v___x_3113_ = lean_obj_once(&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__1_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_, &l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__1_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__1_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_);
v___x_3114_ = lean_obj_once(&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__4_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_, &l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__4_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__4_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_);
v___x_3115_ = lean_obj_once(&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__5_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_, &l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__5_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__5_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_);
v___x_3116_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3116_, 0, v___x_3113_);
lean_ctor_set(v___x_3116_, 1, v___x_3114_);
lean_ctor_set(v___x_3116_, 2, v___x_2940_);
lean_ctor_set(v___x_3116_, 3, v___x_3108_);
lean_ctor_set(v___x_3116_, 4, v___x_3115_);
v___x_3117_ = lean_st_mk_ref(v___x_3116_);
{
struct lean_results_1 _res = l_Lean_Meta_getUnfoldEqnFor_x3f(v_fst_3092_, v_hasTrace_2948_, v___x_3112_, v___x_3117_, v___y_2943_, v___y_2944_);
v___y_3118_ = _res.v0;
v___y_3119_ = _res.v1;
}
lean_dec_ref_known(v___x_3112_, 7);
if (v___y_3119_ == 0)
{
lean_object* v___x_3120_; 
v___x_3120_ = lean_st_ref_get(v___x_3117_);
lean_dec(v___x_3117_);
lean_dec(v___x_3120_);
if (!lean_is_scalar(v___y_3118_))
{
lean_dec_ref_known(v___y_3118_, 1);
v___y_3046_ = v___y_3083_;
v___y_3047_ = v___x_3087_;
v_a_3048_ = v___x_3100_;
goto v___jp_3045_;
}
else
{
v___y_3046_ = v___y_3083_;
v___y_3047_ = v___x_3087_;
v_a_3048_ = v___x_3098_;
goto v___jp_3045_;
}
}
else
{
lean_dec(v___x_3117_);
v___y_3041_ = v___y_3083_;
v___y_3042_ = v___x_3087_;
v_a_3043_ = v___y_3118_;
goto v___jp_3040_;
}
}
}
else
{
uint8_t v___x_3121_; uint8_t v___x_3122_; uint8_t v___x_3123_; lean_object* v___x_3124_; uint64_t v___x_3125_; lean_object* v___x_3126_; lean_object* v___x_3127_; lean_object* v___x_3128_; lean_object* v___x_3129_; lean_object* v___x_3130_; lean_object* v___x_3131_; lean_object* v___x_3132_; lean_object* v___x_3133_; lean_object* v___x_3134_; lean_object* v___x_3135_; lean_object* v___x_3136_; lean_object* v___x_3137_; lean_object* v___y_3138_; uint8_t v___y_3139_; 
lean_dec(v_snd_3093_);
v___x_3121_ = 1;
v___x_3122_ = 0;
v___x_3123_ = 2;
v___x_3124_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v___x_3124_, 0, v___x_3086_);
lean_ctor_set_uint8(v___x_3124_, 1, v___x_3086_);
lean_ctor_set_uint8(v___x_3124_, 2, v___x_3086_);
lean_ctor_set_uint8(v___x_3124_, 3, v___x_3086_);
lean_ctor_set_uint8(v___x_3124_, 4, v___x_3086_);
lean_ctor_set_uint8(v___x_3124_, 5, v___x_3098_);
lean_ctor_set_uint8(v___x_3124_, 6, v___x_3098_);
lean_ctor_set_uint8(v___x_3124_, 7, v___x_3086_);
lean_ctor_set_uint8(v___x_3124_, 8, v___x_3098_);
lean_ctor_set_uint8(v___x_3124_, 9, v___x_3121_);
lean_ctor_set_uint8(v___x_3124_, 10, v___x_3122_);
lean_ctor_set_uint8(v___x_3124_, 11, v___x_3098_);
lean_ctor_set_uint8(v___x_3124_, 12, v___x_3098_);
lean_ctor_set_uint8(v___x_3124_, 13, v___x_3098_);
lean_ctor_set_uint8(v___x_3124_, 14, v___x_3123_);
lean_ctor_set_uint8(v___x_3124_, 15, v___x_3098_);
lean_ctor_set_uint8(v___x_3124_, 16, v___x_3098_);
lean_ctor_set_uint8(v___x_3124_, 17, v___x_3098_);
lean_ctor_set_uint8(v___x_3124_, 18, v___x_3098_);
lean_ctor_set_uint8(v___x_3124_, 19, v___x_3086_);
lean_ctor_set_uint8(v___x_3124_, 20, v___x_3098_);
v___x_3125_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_3124_);
v___x_3126_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_3126_, 0, v___x_3124_);
lean_ctor_set_uint64(v___x_3126_, sizeof(void*)*1, v___x_3125_);
v___x_3127_ = lean_unsigned_to_nat(0u);
v___x_3128_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__4);
v___x_3129_ = lean_obj_once(&l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__1, &l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__1_once, _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__1);
v___x_3130_ = ((lean_object*)(l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__0_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_));
v___x_3131_ = lean_box(0);
lean_inc(v___x_2940_);
v___x_3132_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_3132_, 0, v___x_3126_);
lean_ctor_set(v___x_3132_, 1, v___x_2940_);
lean_ctor_set(v___x_3132_, 2, v___x_3129_);
lean_ctor_set(v___x_3132_, 3, v___x_3130_);
lean_ctor_set(v___x_3132_, 4, v___x_3131_);
lean_ctor_set(v___x_3132_, 5, v___x_3127_);
lean_ctor_set(v___x_3132_, 6, v___x_3131_);
lean_ctor_set_uint8(v___x_3132_, sizeof(void*)*7, v___x_3086_);
lean_ctor_set_uint8(v___x_3132_, sizeof(void*)*7 + 1, v___x_3086_);
lean_ctor_set_uint8(v___x_3132_, sizeof(void*)*7 + 2, v___x_3086_);
lean_ctor_set_uint8(v___x_3132_, sizeof(void*)*7 + 3, v_hasTrace_2948_);
v___x_3133_ = lean_obj_once(&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__1_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_, &l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__1_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__1_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_);
v___x_3134_ = lean_obj_once(&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__4_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_, &l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__4_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__4_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_);
v___x_3135_ = lean_obj_once(&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__5_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_, &l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__5_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__5_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_);
v___x_3136_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3136_, 0, v___x_3133_);
lean_ctor_set(v___x_3136_, 1, v___x_3134_);
lean_ctor_set(v___x_3136_, 2, v___x_2940_);
lean_ctor_set(v___x_3136_, 3, v___x_3128_);
lean_ctor_set(v___x_3136_, 4, v___x_3135_);
v___x_3137_ = lean_st_mk_ref(v___x_3136_);
{
struct lean_results_1 _res = l_Lean_Meta_getEqnsFor_x3f(v_fst_3092_, v___x_3132_, v___x_3137_, v___y_2943_, v___y_2944_);
v___y_3138_ = _res.v0;
v___y_3139_ = _res.v1;
}
lean_dec_ref_known(v___x_3132_, 7);
if (v___y_3139_ == 0)
{
lean_object* v___x_3140_; 
v___x_3140_ = lean_st_ref_get(v___x_3137_);
lean_dec(v___x_3137_);
lean_dec(v___x_3140_);
if (!lean_is_scalar(v___y_3138_))
{
lean_dec_ref_known(v___y_3138_, 1);
v___y_3046_ = v___y_3083_;
v___y_3047_ = v___x_3087_;
v_a_3048_ = v___x_3098_;
goto v___jp_3045_;
}
else
{
v___y_3046_ = v___y_3083_;
v___y_3047_ = v___x_3087_;
v_a_3048_ = v___x_3086_;
goto v___jp_3045_;
}
}
else
{
lean_dec(v___x_3137_);
v___y_3041_ = v___y_3083_;
v___y_3042_ = v___x_3087_;
v_a_3043_ = v___y_3138_;
goto v___jp_3040_;
}
}
}
}
else
{
lean_dec(v___x_3090_);
lean_dec(v_name_2942_);
lean_dec(v___x_2940_);
v___y_3046_ = v___y_3083_;
v___y_3047_ = v___x_3087_;
v_a_3048_ = v___x_3086_;
goto v___jp_3045_;
}
}
else
{
lean_object* v___x_3141_; lean_object* v___x_3142_; lean_object* v_env_3143_; lean_object* v___x_3144_; 
v___x_3141_ = lean_io_get_num_heartbeats();
v___x_3142_ = lean_st_ref_get(v___y_2944_);
v_env_3143_ = lean_ctor_get(v___x_3142_, 0);
lean_inc_ref(v_env_3143_);
lean_dec(v___x_3142_);
lean_inc(v_name_2942_);
v___x_3144_ = l_Lean_Meta_declFromEqLikeName(v_env_3143_, v_name_2942_);
if (lean_obj_tag(v___x_3144_) == 1)
{
lean_object* v_val_3145_; lean_object* v_fst_3146_; lean_object* v_snd_3147_; lean_object* v___x_3148_; lean_object* v_env_3149_; lean_object* v___x_3150_; uint8_t v___x_3151_; 
v_val_3145_ = lean_ctor_get(v___x_3144_, 0);
lean_inc(v_val_3145_);
lean_dec_ref_known(v___x_3144_, 1);
v_fst_3146_ = lean_ctor_get(v_val_3145_, 0);
lean_inc_n(v_fst_3146_, 2);
v_snd_3147_ = lean_ctor_get(v_val_3145_, 1);
lean_inc_n(v_snd_3147_, 2);
lean_dec(v_val_3145_);
v___x_3148_ = lean_st_ref_get(v___y_2944_);
v_env_3149_ = lean_ctor_get(v___x_3148_, 0);
lean_inc_ref(v_env_3149_);
lean_dec(v___x_3148_);
v___x_3150_ = l_Lean_Meta_mkEqLikeNameFor(v_env_3149_, v_fst_3146_, v_snd_3147_);
v___x_3151_ = lean_name_eq(v_name_2942_, v___x_3150_);
lean_dec(v___x_3150_);
lean_dec(v_name_2942_);
if (v___x_3151_ == 0)
{
lean_object* v___x_3152_; lean_object* v___x_3153_; 
lean_dec(v_snd_3147_);
lean_dec(v_fst_3146_);
lean_dec(v___x_2940_);
v___x_3152_ = lean_box(0);
lean_inc(v___y_2944_);
lean_inc_ref(v___y_2943_);
v___x_3153_ = lean_apply_4(v___f_2941_, v___x_3152_, v___y_2943_, v___y_2944_, lean_box(0));
v___y_3076_ = v___y_3083_;
v___y_3077_ = v___x_3141_;
v___y_3078_ = v___x_3153_;
goto v___jp_3075_;
}
else
{
uint8_t v___x_3154_; 
lean_inc(v_snd_3147_);
v___x_3154_ = l_Lean_Meta_isEqnReservedNameSuffix(v_snd_3147_);
if (v___x_3154_ == 0)
{
lean_object* v___x_3155_; uint8_t v___x_3156_; 
v___x_3155_ = ((lean_object*)(l_Lean_Meta_unfoldThmSuffix___closed__0));
v___x_3156_ = lean_string_dec_eq(v_snd_3147_, v___x_3155_);
lean_dec(v_snd_3147_);
if (v___x_3156_ == 0)
{
lean_object* v___x_3157_; lean_object* v___x_3158_; 
lean_dec(v_fst_3146_);
lean_dec(v___x_2940_);
v___x_3157_ = lean_box(0);
lean_inc(v___y_2944_);
lean_inc_ref(v___y_2943_);
v___x_3158_ = lean_apply_4(v___f_2941_, v___x_3157_, v___y_2943_, v___y_2944_, lean_box(0));
v___y_3076_ = v___y_3083_;
v___y_3077_ = v___x_3141_;
v___y_3078_ = v___x_3158_;
goto v___jp_3075_;
}
else
{
uint8_t v___x_3159_; uint8_t v___x_3160_; uint8_t v___x_3161_; lean_object* v___x_3162_; uint64_t v___x_3163_; lean_object* v___x_3164_; lean_object* v___x_3165_; lean_object* v___x_3166_; lean_object* v___x_3167_; lean_object* v___x_3168_; lean_object* v___x_3169_; lean_object* v___x_3170_; lean_object* v___x_3171_; lean_object* v___x_3172_; lean_object* v___x_3173_; lean_object* v___x_3174_; lean_object* v___x_3175_; lean_object* v___y_3176_; uint8_t v___y_3177_; 
lean_dec_ref(v___f_2941_);
v___x_3159_ = 1;
v___x_3160_ = 0;
v___x_3161_ = 2;
v___x_3162_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v___x_3162_, 0, v___x_3154_);
lean_ctor_set_uint8(v___x_3162_, 1, v___x_3154_);
lean_ctor_set_uint8(v___x_3162_, 2, v___x_3154_);
lean_ctor_set_uint8(v___x_3162_, 3, v___x_3154_);
lean_ctor_set_uint8(v___x_3162_, 4, v___x_3154_);
lean_ctor_set_uint8(v___x_3162_, 5, v___x_3156_);
lean_ctor_set_uint8(v___x_3162_, 6, v___x_3156_);
lean_ctor_set_uint8(v___x_3162_, 7, v___x_3154_);
lean_ctor_set_uint8(v___x_3162_, 8, v___x_3156_);
lean_ctor_set_uint8(v___x_3162_, 9, v___x_3159_);
lean_ctor_set_uint8(v___x_3162_, 10, v___x_3160_);
lean_ctor_set_uint8(v___x_3162_, 11, v___x_3156_);
lean_ctor_set_uint8(v___x_3162_, 12, v___x_3156_);
lean_ctor_set_uint8(v___x_3162_, 13, v___x_3156_);
lean_ctor_set_uint8(v___x_3162_, 14, v___x_3161_);
lean_ctor_set_uint8(v___x_3162_, 15, v___x_3156_);
lean_ctor_set_uint8(v___x_3162_, 16, v___x_3156_);
lean_ctor_set_uint8(v___x_3162_, 17, v___x_3156_);
lean_ctor_set_uint8(v___x_3162_, 18, v___x_3156_);
lean_ctor_set_uint8(v___x_3162_, 19, v___x_3154_);
lean_ctor_set_uint8(v___x_3162_, 20, v___x_3156_);
v___x_3163_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_3162_);
v___x_3164_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_3164_, 0, v___x_3162_);
lean_ctor_set_uint64(v___x_3164_, sizeof(void*)*1, v___x_3163_);
v___x_3165_ = lean_unsigned_to_nat(0u);
v___x_3166_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__4);
v___x_3167_ = lean_obj_once(&l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__1, &l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__1_once, _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__1);
v___x_3168_ = ((lean_object*)(l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__0_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_));
v___x_3169_ = lean_box(0);
lean_inc(v___x_2940_);
v___x_3170_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_3170_, 0, v___x_3164_);
lean_ctor_set(v___x_3170_, 1, v___x_2940_);
lean_ctor_set(v___x_3170_, 2, v___x_3167_);
lean_ctor_set(v___x_3170_, 3, v___x_3168_);
lean_ctor_set(v___x_3170_, 4, v___x_3169_);
lean_ctor_set(v___x_3170_, 5, v___x_3165_);
lean_ctor_set(v___x_3170_, 6, v___x_3169_);
lean_ctor_set_uint8(v___x_3170_, sizeof(void*)*7, v___x_3154_);
lean_ctor_set_uint8(v___x_3170_, sizeof(void*)*7 + 1, v___x_3154_);
lean_ctor_set_uint8(v___x_3170_, sizeof(void*)*7 + 2, v___x_3154_);
lean_ctor_set_uint8(v___x_3170_, sizeof(void*)*7 + 3, v___x_3086_);
v___x_3171_ = lean_obj_once(&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__1_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_, &l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__1_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__1_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_);
v___x_3172_ = lean_obj_once(&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__4_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_, &l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__4_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__4_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_);
v___x_3173_ = lean_obj_once(&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__5_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_, &l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__5_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__5_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_);
v___x_3174_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3174_, 0, v___x_3171_);
lean_ctor_set(v___x_3174_, 1, v___x_3172_);
lean_ctor_set(v___x_3174_, 2, v___x_2940_);
lean_ctor_set(v___x_3174_, 3, v___x_3166_);
lean_ctor_set(v___x_3174_, 4, v___x_3173_);
v___x_3175_ = lean_st_mk_ref(v___x_3174_);
{
struct lean_results_1 _res = l_Lean_Meta_getUnfoldEqnFor_x3f(v_fst_3146_, v___x_3086_, v___x_3170_, v___x_3175_, v___y_2943_, v___y_2944_);
v___y_3176_ = _res.v0;
v___y_3177_ = _res.v1;
}
lean_dec_ref_known(v___x_3170_, 7);
if (v___y_3177_ == 0)
{
lean_object* v___x_3178_; 
v___x_3178_ = lean_st_ref_get(v___x_3175_);
lean_dec(v___x_3175_);
lean_dec(v___x_3178_);
if (!lean_is_scalar(v___y_3176_))
{
lean_dec_ref_known(v___y_3176_, 1);
v___y_3070_ = v___y_3083_;
v___y_3071_ = v___x_3141_;
v_a_3072_ = v___x_3156_;
goto v___jp_3069_;
}
else
{
v___y_3070_ = v___y_3083_;
v___y_3071_ = v___x_3141_;
v_a_3072_ = v___x_3154_;
goto v___jp_3069_;
}
}
else
{
lean_dec(v___x_3175_);
v___y_3065_ = v___y_3083_;
v___y_3066_ = v___x_3141_;
v_a_3067_ = v___y_3176_;
goto v___jp_3064_;
}
}
}
else
{
uint8_t v___x_3179_; uint8_t v___x_3180_; uint8_t v___x_3181_; uint8_t v___x_3182_; lean_object* v___x_3183_; uint64_t v___x_3184_; lean_object* v___x_3185_; lean_object* v___x_3186_; lean_object* v___x_3187_; lean_object* v___x_3188_; lean_object* v___x_3189_; lean_object* v___x_3190_; lean_object* v___x_3191_; lean_object* v___x_3192_; lean_object* v___x_3193_; lean_object* v___x_3194_; lean_object* v___x_3195_; lean_object* v___x_3196_; lean_object* v___y_3197_; uint8_t v___y_3198_; 
lean_dec(v_snd_3147_);
lean_dec_ref(v___f_2941_);
v___x_3179_ = 0;
v___x_3180_ = 1;
v___x_3181_ = 0;
v___x_3182_ = 2;
v___x_3183_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v___x_3183_, 0, v___x_3179_);
lean_ctor_set_uint8(v___x_3183_, 1, v___x_3179_);
lean_ctor_set_uint8(v___x_3183_, 2, v___x_3179_);
lean_ctor_set_uint8(v___x_3183_, 3, v___x_3179_);
lean_ctor_set_uint8(v___x_3183_, 4, v___x_3179_);
lean_ctor_set_uint8(v___x_3183_, 5, v___x_3154_);
lean_ctor_set_uint8(v___x_3183_, 6, v___x_3154_);
lean_ctor_set_uint8(v___x_3183_, 7, v___x_3179_);
lean_ctor_set_uint8(v___x_3183_, 8, v___x_3154_);
lean_ctor_set_uint8(v___x_3183_, 9, v___x_3180_);
lean_ctor_set_uint8(v___x_3183_, 10, v___x_3181_);
lean_ctor_set_uint8(v___x_3183_, 11, v___x_3154_);
lean_ctor_set_uint8(v___x_3183_, 12, v___x_3154_);
lean_ctor_set_uint8(v___x_3183_, 13, v___x_3154_);
lean_ctor_set_uint8(v___x_3183_, 14, v___x_3182_);
lean_ctor_set_uint8(v___x_3183_, 15, v___x_3154_);
lean_ctor_set_uint8(v___x_3183_, 16, v___x_3154_);
lean_ctor_set_uint8(v___x_3183_, 17, v___x_3154_);
lean_ctor_set_uint8(v___x_3183_, 18, v___x_3154_);
lean_ctor_set_uint8(v___x_3183_, 19, v___x_3179_);
lean_ctor_set_uint8(v___x_3183_, 20, v___x_3154_);
v___x_3184_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_3183_);
v___x_3185_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_3185_, 0, v___x_3183_);
lean_ctor_set_uint64(v___x_3185_, sizeof(void*)*1, v___x_3184_);
v___x_3186_ = lean_unsigned_to_nat(0u);
v___x_3187_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwReservedNameNotAvailable___at___00Lean_ensureReservedNameAvailable___at___00Lean_Meta_ensureEqnReservedNamesAvailable_spec__0_spec__0_spec__1_spec__2___closed__4);
v___x_3188_ = lean_obj_once(&l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__1, &l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__1_once, _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFor_x3fCore___closed__1);
v___x_3189_ = ((lean_object*)(l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__0_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_));
v___x_3190_ = lean_box(0);
lean_inc(v___x_2940_);
v___x_3191_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_3191_, 0, v___x_3185_);
lean_ctor_set(v___x_3191_, 1, v___x_2940_);
lean_ctor_set(v___x_3191_, 2, v___x_3188_);
lean_ctor_set(v___x_3191_, 3, v___x_3189_);
lean_ctor_set(v___x_3191_, 4, v___x_3190_);
lean_ctor_set(v___x_3191_, 5, v___x_3186_);
lean_ctor_set(v___x_3191_, 6, v___x_3190_);
lean_ctor_set_uint8(v___x_3191_, sizeof(void*)*7, v___x_3179_);
lean_ctor_set_uint8(v___x_3191_, sizeof(void*)*7 + 1, v___x_3179_);
lean_ctor_set_uint8(v___x_3191_, sizeof(void*)*7 + 2, v___x_3179_);
lean_ctor_set_uint8(v___x_3191_, sizeof(void*)*7 + 3, v___x_3086_);
v___x_3192_ = lean_obj_once(&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__1_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_, &l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__1_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__1_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_);
v___x_3193_ = lean_obj_once(&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__4_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_, &l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__4_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__4_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_);
v___x_3194_ = lean_obj_once(&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__5_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_, &l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__5_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2___closed__5_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_);
v___x_3195_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3195_, 0, v___x_3192_);
lean_ctor_set(v___x_3195_, 1, v___x_3193_);
lean_ctor_set(v___x_3195_, 2, v___x_2940_);
lean_ctor_set(v___x_3195_, 3, v___x_3187_);
lean_ctor_set(v___x_3195_, 4, v___x_3194_);
v___x_3196_ = lean_st_mk_ref(v___x_3195_);
{
struct lean_results_1 _res = l_Lean_Meta_getEqnsFor_x3f(v_fst_3146_, v___x_3191_, v___x_3196_, v___y_2943_, v___y_2944_);
v___y_3197_ = _res.v0;
v___y_3198_ = _res.v1;
}
lean_dec_ref_known(v___x_3191_, 7);
if (v___y_3198_ == 0)
{
lean_object* v___x_3199_; 
v___x_3199_ = lean_st_ref_get(v___x_3196_);
lean_dec(v___x_3196_);
lean_dec(v___x_3199_);
if (!lean_is_scalar(v___y_3197_))
{
lean_dec_ref_known(v___y_3197_, 1);
v___y_3070_ = v___y_3083_;
v___y_3071_ = v___x_3141_;
v_a_3072_ = v___x_3154_;
goto v___jp_3069_;
}
else
{
v___y_3070_ = v___y_3083_;
v___y_3071_ = v___x_3141_;
v_a_3072_ = v___x_3179_;
goto v___jp_3069_;
}
}
else
{
lean_dec(v___x_3196_);
v___y_3065_ = v___y_3083_;
v___y_3066_ = v___x_3141_;
v_a_3067_ = v___y_3197_;
goto v___jp_3064_;
}
}
}
}
else
{
lean_object* v___x_3200_; lean_object* v___x_3201_; 
lean_dec(v___x_3144_);
lean_dec(v_name_2942_);
lean_dec(v___x_2940_);
v___x_3200_ = lean_box(0);
lean_inc(v___y_2944_);
lean_inc_ref(v___y_2943_);
v___x_3201_ = lean_apply_4(v___f_2941_, v___x_3200_, v___y_2943_, v___y_2944_, lean_box(0));
v___y_3076_ = v___y_3083_;
v___y_3077_ = v___x_3141_;
v___y_3078_ = v___x_3201_;
goto v___jp_3075_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2____boxed(lean_object* v___x_3273_, lean_object* v___f_3274_, lean_object* v_name_3275_, lean_object* v___y_3276_, lean_object* v___y_3277_, lean_object* v___y_3278_){
_start:
{
lean_object* v_res_3279_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__2_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_(v___x_3273_, v___f_3274_, v_name_3275_, v___y_3276_, v___y_3277_);
v_res_3279_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3279_, 0, _res.v0);
}
lean_dec(v___y_3277_);
lean_dec_ref(v___y_3276_);
return v_res_3279_;
}
}
static lean_object* _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3324_; lean_object* v___x_3325_; lean_object* v___x_3326_; 
v___x_3324_ = lean_unsigned_to_nat(3137104340u);
v___x_3325_ = ((lean_object*)(l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__17_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_));
v___x_3326_ = l_Lean_Name_num___override(v___x_3325_, v___x_3324_);
return v___x_3326_;
}
}
static lean_object* _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3328_; lean_object* v___x_3329_; lean_object* v___x_3330_; 
v___x_3328_ = ((lean_object*)(l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_));
v___x_3329_ = lean_obj_once(&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_, &l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_);
v___x_3330_ = l_Lean_Name_str___override(v___x_3329_, v___x_3328_);
return v___x_3330_;
}
}
static lean_object* _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__22_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3332_; lean_object* v___x_3333_; lean_object* v___x_3334_; 
v___x_3332_ = ((lean_object*)(l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_));
v___x_3333_ = lean_obj_once(&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_, &l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_);
v___x_3334_ = l_Lean_Name_str___override(v___x_3333_, v___x_3332_);
return v___x_3334_;
}
}
static lean_object* _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__23_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3335_; lean_object* v___x_3336_; lean_object* v___x_3337_; 
v___x_3335_ = lean_unsigned_to_nat(2u);
v___x_3336_ = lean_obj_once(&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__22_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_, &l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__22_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__22_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_);
v___x_3337_ = l_Lean_Name_num___override(v___x_3336_, v___x_3335_);
return v___x_3337_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_3339_; lean_object* v___y_3340_; uint8_t v___y_3341_; 
v___f_3339_ = ((lean_object*)(l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_));
{
struct lean_results_1 _res = l_Lean_registerReservedNameAction(v___f_3339_);
v___y_3340_ = _res.v0;
v___y_3341_ = _res.v1;
}
if (v___y_3341_ == 0)
{
lean_object* v___x_3342_; uint8_t v___x_3343_; lean_object* v___x_3344_; 
lean_dec(v___y_3340_);
v___x_3342_ = ((lean_object*)(l_Lean_Meta_saveEqnAffectingOptions___closed__9));
v___x_3343_ = 0;
v___x_3344_ = lean_obj_once(&l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__23_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_, &l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__23_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___closed__23_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_);
return l_Lean_registerTraceClass(v___x_3342_, v___x_3343_, v___x_3344_);
}
else
{
struct lean_results_1 _res = {v___y_3340_, v___y_3341_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2____boxed(lean_object* v_a_3347_){
_start:
{
lean_object* v_res_3348_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2_();
v_res_3348_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3348_, 0, _res.v0);
}
return v_res_3348_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__1_spec__2(lean_object* v_00_u03b1_3349_, lean_object* v_x_3350_, lean_object* v___y_3351_, lean_object* v___y_3352_){
_start:
{
return l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__1_spec__2___redArg(v_x_3350_);
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__1_spec__2___boxed(lean_object* v_00_u03b1_3356_, lean_object* v_x_3357_, lean_object* v___y_3358_, lean_object* v___y_3359_, lean_object* v___y_3360_){
_start:
{
lean_object* v_res_3361_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2__spec__1_spec__2(v_00_u03b1_3356_, v_x_3357_, v___y_3358_, v___y_3359_);
v_res_3361_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3361_, 0, _res.v0);
}
lean_dec(v___y_3359_);
lean_dec_ref(v___y_3358_);
lean_dec_ref(v_x_3357_);
return v_res_3361_;
}
}
lean_object* runtime_initialize_Lean_Meta_Match_MatcherInfo(uint8_t builtin);
lean_object* runtime_initialize_Lean_DefEqAttrib(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_RecExt(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_LetToHave(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_AppBuilder(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_ExprDefEq(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_WHNF(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Eqns(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Match_MatcherInfo(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_DefEqAttrib(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_RecExt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_LetToHave(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_ExprDefEq(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_WHNF(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_1128896756____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Meta_backward_eqns_nonrecursive = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Meta_backward_eqns_nonrecursive);
lean_dec_ref(res);
res = l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_1234379183____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Meta_backward_eqns_deepRecursiveSplit = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Meta_backward_eqns_deepRecursiveSplit);
lean_dec_ref(res);
l_Lean_Meta_eqnAffectingOptions = _init_l_Lean_Meta_eqnAffectingOptions();
lean_mark_persistent(l_Lean_Meta_eqnAffectingOptions);
res = l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Meta_eqnOptionsExt = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Meta_eqnOptionsExt);
lean_dec_ref(res);
res = l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_293013915____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3508565914____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFnsRef = lean_io_result_get_value(res);
lean_mark_persistent(l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFnsRef);
lean_dec_ref(res);
l_Lean_Meta_instInhabitedEqnsExtState_default = _init_l_Lean_Meta_instInhabitedEqnsExtState_default();
lean_mark_persistent(l_Lean_Meta_instInhabitedEqnsExtState_default);
l_Lean_Meta_instInhabitedEqnsExtState = _init_l_Lean_Meta_instInhabitedEqnsExtState();
lean_mark_persistent(l_Lean_Meta_instInhabitedEqnsExtState);
res = l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_222358314____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Meta_eqnsExt = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Meta_eqnsExt);
lean_dec_ref(res);
res = l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_408789758____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l___private_Lean_Meta_Eqns_0__Lean_Meta_getUnfoldEqnFnsRef = lean_io_result_get_value(res);
lean_mark_persistent(l___private_Lean_Meta_Eqns_0__Lean_Meta_getUnfoldEqnFnsRef);
lean_dec_ref(res);
res = l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn_00___x40_Lean_Meta_Eqns_3137104340____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Eqns(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Match_MatcherInfo(uint8_t builtin);
lean_object* initialize_Lean_DefEqAttrib(uint8_t builtin);
lean_object* initialize_Lean_Meta_RecExt(uint8_t builtin);
lean_object* initialize_Lean_Meta_LetToHave(uint8_t builtin);
lean_object* initialize_Lean_Meta_AppBuilder(uint8_t builtin);
lean_object* initialize_Lean_Meta_ExprDefEq(uint8_t builtin);
lean_object* initialize_Lean_Meta_WHNF(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Eqns(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Match_MatcherInfo(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_DefEqAttrib(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_RecExt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_LetToHave(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_ExprDefEq(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_WHNF(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Eqns(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Eqns(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Eqns(builtin);
}
#ifdef __cplusplus
}
#endif
