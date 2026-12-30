// Lean compiler output
// Module: Lean.AddDecl
// Imports: public import Lean.Meta.Sorry public import Lean.Util.CollectAxioms public import Lean.OriginalConstKind public import Lean.AutoDecl import Lean.Linter.Init import Lean.Compiler.MetaAttr import Lean.Util.RecDepth import Lean.Util.FoldConsts import all Lean.OriginalConstKind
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
lean_object* l_Lean_Level_ofNat(lean_object*);
lean_object* l_Lean_mkSort(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_expr_instantiate_rev(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint64_t l_Lean_Expr_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_ST_Prim_Ref_get___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_Declaration_getTopLevelNames(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Lean_MessageData_ofList(lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
lean_object* l_Lean_Declaration_getNames(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Core_getMaxHeartbeats(lean_object*);
extern lean_object* l_Lean_maxRecDepth;
extern lean_object* l_System_Platform_numBits;
lean_object* lean_nat_pow(lean_object*, lean_object*);
extern lean_object* l_Lean_debug_skipKernelTC;
struct lean_results_1 l_Lean_Environment_addDeclCore(lean_object*, size_t, size_t, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Kernel_Exception_toMessageData(lean_object*, lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
extern lean_object* l_Lean_interruptExceptionId;
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* lean_register_option(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
uint8_t l_Lean_Expr_isSyntheticSorry(lean_object*);
uint8_t l_Lean_MessageLog_hasErrors(lean_object*);
uint8_t l_Lean_Declaration_hasSorry(lean_object*);
uint64_t l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* l_Lean_Expr_getSorry_x3f(lean_object*);
lean_object* l_ST_Prim_mkRef___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageLog_add(lean_object*, lean_object*);
lean_object* l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(lean_object*);
lean_object* l_Lean_FileMap_toPosition(lean_object*, lean_object*);
uint8_t l_Lean_MessageData_hasTag(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getTailPos_x3f(lean_object*, uint8_t);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getPos_x3f(lean_object*, uint8_t);
uint8_t l_Lean_instBEqMessageSeverity_beq(uint8_t, uint8_t);
extern lean_object* l_Lean_warningAsError;
uint8_t l_Lean_MessageData_hasSyntheticSorry(lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Name_eraseMacroScopes(lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_string_memcmp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_find_expr(lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_mkPtrSet___redArg(lean_object*);
lean_object* l_Lean_Expr_FoldConstsImpl_fold___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_registerEnvExtension___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_privateToUserName(lean_object*);
uint8_t l_Lean_Name_isPrefixOf(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* l_Lean_MessageData_ofSyntax(lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* l_Lean_MessageData_joinSep(lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* lean_io_mono_nanos_now();
double lean_float_of_nat(lean_object*);
double lean_float_div(double, double);
lean_object* l_Lean_PersistentArray_toArray___redArg(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
extern lean_object* l_Lean_trace_profiler;
lean_object* l_Lean_PersistentArray_append___redArg(lean_object*, lean_object*);
double lean_float_sub(double, double);
uint8_t lean_float_decLt(double, double);
extern lean_object* l_Lean_trace_profiler_useHeartbeats;
extern lean_object* l_Lean_trace_profiler_threshold;
lean_object* lean_io_get_num_heartbeats();
struct lean_results_1 l_Lean_profileitIOUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Environment_AddConstAsyncResult_commitCheckEnv(lean_object*, lean_object*);
lean_object* lean_io_error_to_string(lean_object*);
lean_object* l_Lean_Environment_registerNamespace(lean_object*, lean_object*);
extern lean_object* l_Lean_Linter_instInhabitedLinterSetsState_default;
lean_object* l_Lean_instInhabitedPersistentEnvExtensionState___redArg(lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
uint8_t l_Lean_instBEqDefinitionSafety_beq(uint8_t, uint8_t);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
extern lean_object* l___private_Lean_OriginalConstKind_0__Lean_privateConstKindsExt;
lean_object* l_Lean_MapDeclarationExtension_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
extern lean_object* l_Lean_Linter_linterSetsExt;
uint8_t l_Lean_Linter_getLinterValue(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Environment_AddConstAsyncResult_commitConst(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_async;
lean_object* l_IO_CancelToken_new();
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
struct lean_results_1 l_Lean_Core_wrapAsyncAsSnapshot___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_io_map_task(lean_object*, lean_object*, lean_object*, uint8_t);
struct lean_results_1 l_Lean_Core_logSnapshotTask___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Environment_addConstAsync(lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, uint8_t);
uint8_t l_Lean_ConstantKind_ofConstantInfo(lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
uint8_t l_Lean_isPrivateName(lean_object*);
lean_object* l_Lean_MapDeclarationExtension_find_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
extern lean_object* l_Lean_ResolveName_backward_privateInPublic;
uint8_t l_Lean_Environment_containsOnBranch(lean_object*, lean_object*);
lean_object* lean_elab_environment_to_kernel_env(lean_object*);
lean_object* lean_add_decl(lean_object*, size_t, size_t, lean_object*, lean_object*);
lean_object* lean_add_decl_without_checking(lean_object*, lean_object*);
extern lean_object* l_Lean_Linter_envLinterOptionsRef;
struct lean_results_1 l_Lean_isAutoDeclOrPrivate__Internal___redArg(lean_object*, lean_object*);
extern lean_object* l_Lean_Linter_envLinterSnapshotExt;
lean_object* l_Lean_markMeta(lean_object*, lean_object*);
struct lean_results_1 l_Lean_compileDecl(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Environment_logDeclChange(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_AddDecl_0__Lean_kernelMaxRecDepth_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_AddDecl_0__Lean_kernelMaxRecDepth_spec__0___boxed(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_AddDecl_0__Lean_kernelMaxRecDepth___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_AddDecl_0__Lean_kernelMaxRecDepth___closed__0;
LEAN_EXPORT size_t l___private_Lean_AddDecl_0__Lean_kernelMaxRecDepth(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_kernelMaxRecDepth___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Kernel_Environment_addDecl(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Kernel_Environment_addDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_AddDecl_0__Lean_Environment_addDeclAux(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_Environment_addDeclAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_snapshotEnvLinterOptions_spec__1___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_snapshotEnvLinterOptions_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_snapshotEnvLinterOptions_spec__0_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_snapshotEnvLinterOptions_spec__0_spec__0___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_snapshotEnvLinterOptions_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_snapshotEnvLinterOptions_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_getLinterOptions___at___00Lean_snapshotEnvLinterOptions_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00Lean_snapshotEnvLinterOptions_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_snapshotEnvLinterOptions___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_snapshotEnvLinterOptions___closed__0;
static lean_once_cell_t l_Lean_snapshotEnvLinterOptions___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_snapshotEnvLinterOptions___closed__1;
static lean_once_cell_t l_Lean_snapshotEnvLinterOptions___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_snapshotEnvLinterOptions___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_snapshotEnvLinterOptions(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_snapshotEnvLinterOptions___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_snapshotEnvLinterOptions_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_snapshotEnvLinterOptions_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_snapshotEnvLinterOptions_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_snapshotEnvLinterOptions_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_AddDecl_0__Lean_isNamespaceName(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_isNamespaceName___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_registerNamePrefixes_go(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_registerNamePrefixes(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_AddDecl_0__Lean_initFn___closed__0_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "warn"};
static const lean_object* l___private_Lean_AddDecl_0__Lean_initFn___closed__0_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__0_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_AddDecl_0__Lean_initFn___closed__1_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "sorry"};
static const lean_object* l___private_Lean_AddDecl_0__Lean_initFn___closed__1_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__1_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_AddDecl_0__Lean_initFn___closed__2_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__0_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(187, 250, 156, 61, 219, 107, 141, 135)}};
static const lean_ctor_object l___private_Lean_AddDecl_0__Lean_initFn___closed__2_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__2_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__1_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(122, 28, 133, 152, 90, 118, 109, 25)}};
static const lean_object* l___private_Lean_AddDecl_0__Lean_initFn___closed__2_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__2_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_AddDecl_0__Lean_initFn___closed__3_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "warn about uses of `sorry` in declarations added to the environment"};
static const lean_object* l___private_Lean_AddDecl_0__Lean_initFn___closed__3_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__3_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_AddDecl_0__Lean_initFn___closed__4_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__3_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_AddDecl_0__Lean_initFn___closed__4_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__4_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_AddDecl_0__Lean_initFn___closed__5_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_AddDecl_0__Lean_initFn___closed__5_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__5_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_AddDecl_0__Lean_initFn___closed__6_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__5_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_AddDecl_0__Lean_initFn___closed__6_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__6_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__0_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(218, 70, 28, 226, 178, 151, 16, 11)}};
static const lean_ctor_object l___private_Lean_AddDecl_0__Lean_initFn___closed__6_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__6_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__1_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(239, 41, 235, 79, 240, 234, 67, 166)}};
static const lean_object* l___private_Lean_AddDecl_0__Lean_initFn___closed__6_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__6_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_warn_sorry;
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_warnIfUsesSorry_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_warnIfUsesSorry_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_warnIfUsesSorry___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_warnIfUsesSorry___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1_spec__1___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1_spec__1___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1_spec__1___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__0;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__1;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__2;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__3;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__4;
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0___closed__0_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0___closed__1 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0___closed__1_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "unsolvedGoals"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0___closed__2 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0___closed__2_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "synthPlaceholder"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0___closed__3 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0___closed__3_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lean"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0___closed__4 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0___closed__4_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "inductionWithNoAlts"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0___closed__5 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0___closed__5_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "_namedError"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0___closed__6 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0___closed__6_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0___closed__7 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0___closed__7_value;
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_warnIfUsesSorry_spec__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_warnIfUsesSorry_spec__5___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_warnIfUsesSorry_spec__5___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_warnIfUsesSorry_spec__5(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_warnIfUsesSorry_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11_spec__17___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11_spec__17___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23_spec__25___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23_spec__25___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23_spec__25___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23_spec__25___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27_spec__30___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27_spec__30___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__21___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__19___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__19___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__20_spec__21_spec__25___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__20_spec__21___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__20___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13___closed__0 = (const lean_object*)&l_Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14_spec__25___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14_spec__25___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14_spec__25(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14_spec__25___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___closed__0;
static lean_once_cell_t l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___closed__1;
static lean_once_cell_t l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_warnIfUsesSorry___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_warnIfUsesSorry___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_warnIfUsesSorry___closed__0 = (const lean_object*)&l_Lean_warnIfUsesSorry___closed__0_value;
static const lean_array_object l_Lean_warnIfUsesSorry___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_warnIfUsesSorry___closed__1 = (const lean_object*)&l_Lean_warnIfUsesSorry___closed__1_value;
static lean_once_cell_t l_Lean_warnIfUsesSorry___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_warnIfUsesSorry___closed__2;
static lean_once_cell_t l_Lean_warnIfUsesSorry___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_warnIfUsesSorry___closed__3;
static lean_once_cell_t l_Lean_warnIfUsesSorry___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_warnIfUsesSorry___closed__4;
static lean_once_cell_t l_Lean_warnIfUsesSorry___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_warnIfUsesSorry___closed__5;
static lean_once_cell_t l_Lean_warnIfUsesSorry___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_warnIfUsesSorry___closed__6;
static lean_once_cell_t l_Lean_warnIfUsesSorry___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_warnIfUsesSorry___closed__7;
static lean_once_cell_t l_Lean_warnIfUsesSorry___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_warnIfUsesSorry___closed__8;
static lean_once_cell_t l_Lean_warnIfUsesSorry___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_warnIfUsesSorry___closed__9;
static lean_once_cell_t l_Lean_warnIfUsesSorry___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_warnIfUsesSorry___closed__10;
static lean_once_cell_t l_Lean_warnIfUsesSorry___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_warnIfUsesSorry___closed__11;
static const lean_string_object l_Lean_warnIfUsesSorry___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "hasSorry"};
static const lean_object* l_Lean_warnIfUsesSorry___closed__12 = (const lean_object*)&l_Lean_warnIfUsesSorry___closed__12_value;
static const lean_ctor_object l_Lean_warnIfUsesSorry___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_warnIfUsesSorry___closed__12_value),LEAN_SCALAR_PTR_LITERAL(111, 250, 94, 52, 248, 92, 138, 251)}};
static const lean_object* l_Lean_warnIfUsesSorry___closed__13 = (const lean_object*)&l_Lean_warnIfUsesSorry___closed__13_value;
static const lean_string_object l_Lean_warnIfUsesSorry___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "declaration uses `"};
static const lean_object* l_Lean_warnIfUsesSorry___closed__14 = (const lean_object*)&l_Lean_warnIfUsesSorry___closed__14_value;
static lean_once_cell_t l_Lean_warnIfUsesSorry___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_warnIfUsesSorry___closed__15;
static const lean_string_object l_Lean_warnIfUsesSorry___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_warnIfUsesSorry___closed__16 = (const lean_object*)&l_Lean_warnIfUsesSorry___closed__16_value;
static lean_once_cell_t l_Lean_warnIfUsesSorry___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_warnIfUsesSorry___closed__17;
static const lean_string_object l_Lean_warnIfUsesSorry___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "declaration uses `sorry`"};
static const lean_object* l_Lean_warnIfUsesSorry___closed__18 = (const lean_object*)&l_Lean_warnIfUsesSorry___closed__18_value;
static lean_once_cell_t l_Lean_warnIfUsesSorry___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_warnIfUsesSorry___closed__19;
static lean_once_cell_t l_Lean_warnIfUsesSorry___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_warnIfUsesSorry___closed__20;
static const lean_ctor_object l_Lean_warnIfUsesSorry___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_warnIfUsesSorry___closed__21 = (const lean_object*)&l_Lean_warnIfUsesSorry___closed__21_value;
LEAN_EXPORT struct lean_results_1 l_Lean_warnIfUsesSorry(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_warnIfUsesSorry___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11_spec__17(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11_spec__17___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__19(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__19___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__20(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__21(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23_spec__25(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23_spec__25___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27_spec__30(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27_spec__30___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__20_spec__21(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__20_spec__21_spec__25(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_AddDecl_0__Lean_initFn___closed__0_00___x40_Lean_AddDecl_2905870216____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "trustEvalAsAxioms"};
static const lean_object* l___private_Lean_AddDecl_0__Lean_initFn___closed__0_00___x40_Lean_AddDecl_2905870216____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__0_00___x40_Lean_AddDecl_2905870216____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_AddDecl_0__Lean_initFn___closed__1_00___x40_Lean_AddDecl_2905870216____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__0_00___x40_Lean_AddDecl_2905870216____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(148, 84, 205, 38, 222, 62, 116, 227)}};
static const lean_object* l___private_Lean_AddDecl_0__Lean_initFn___closed__1_00___x40_Lean_AddDecl_2905870216____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__1_00___x40_Lean_AddDecl_2905870216____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_AddDecl_0__Lean_initFn___closed__2_00___x40_Lean_AddDecl_2905870216____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 268, .m_capacity = 268, .m_length = 267, .m_data = "allow proofs (e.g. by `native_decide`) that evaluate code like `#eval` does, following `@[implemented_by]` and `@[extern]` implementations, and assert the result as a new axiom; this axiom shows up in `#print axioms`, and makes `lake comparator` and `lake check` fail"};
static const lean_object* l___private_Lean_AddDecl_0__Lean_initFn___closed__2_00___x40_Lean_AddDecl_2905870216____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__2_00___x40_Lean_AddDecl_2905870216____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_AddDecl_0__Lean_initFn___closed__3_00___x40_Lean_AddDecl_2905870216____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__2_00___x40_Lean_AddDecl_2905870216____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_AddDecl_0__Lean_initFn___closed__3_00___x40_Lean_AddDecl_2905870216____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__3_00___x40_Lean_AddDecl_2905870216____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_AddDecl_0__Lean_initFn___closed__4_00___x40_Lean_AddDecl_2905870216____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__5_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_AddDecl_0__Lean_initFn___closed__4_00___x40_Lean_AddDecl_2905870216____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__4_00___x40_Lean_AddDecl_2905870216____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__0_00___x40_Lean_AddDecl_2905870216____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(173, 150, 213, 1, 185, 106, 240, 190)}};
static const lean_object* l___private_Lean_AddDecl_0__Lean_initFn___closed__4_00___x40_Lean_AddDecl_2905870216____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__4_00___x40_Lean_AddDecl_2905870216____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_2905870216____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_2905870216____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_trustEvalAsAxioms;
static const lean_string_object l_Lean_nativeComputationAxiomPrefix_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_native"};
static const lean_object* l_Lean_nativeComputationAxiomPrefix_x3f___closed__0 = (const lean_object*)&l_Lean_nativeComputationAxiomPrefix_x3f___closed__0_value;
static const lean_string_object l_Lean_nativeComputationAxiomPrefix_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "ax"};
static const lean_object* l_Lean_nativeComputationAxiomPrefix_x3f___closed__1 = (const lean_object*)&l_Lean_nativeComputationAxiomPrefix_x3f___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_nativeComputationAxiomPrefix_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_nativeComputationAxiomPrefix_x3f___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_isNativeComputationAxiomName(lean_object*);
LEAN_EXPORT lean_object* l_Lean_isNativeComputationAxiomName___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_AddDecl_0__Lean_initFn___lam__0_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2_(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_initFn___lam__0_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2____boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_AddDecl_0__Lean_initFn___closed__0_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_AddDecl_0__Lean_initFn___lam__0_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2____boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))} };
static const lean_object* l___private_Lean_AddDecl_0__Lean_initFn___closed__0_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__0_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_AddDecl_0__Lean_initFn___closed__1_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "nativeComputationRefExt"};
static const lean_object* l___private_Lean_AddDecl_0__Lean_initFn___closed__1_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__1_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_AddDecl_0__Lean_initFn___closed__2_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__5_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_AddDecl_0__Lean_initFn___closed__2_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__2_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__1_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(106, 85, 4, 206, 214, 217, 253, 82)}};
static const lean_object* l___private_Lean_AddDecl_0__Lean_initFn___closed__2_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__2_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_nativeComputationRefExt;
LEAN_EXPORT lean_object* l_Lean_addNativeComputationRef___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addNativeComputationRef(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_hasNativeComputationAxiom___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_hasNativeComputationAxiom___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_Expr_hasNativeComputationAxiom___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Expr_hasNativeComputationAxiom___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Expr_hasNativeComputationAxiom___closed__0 = (const lean_object*)&l_Lean_Expr_hasNativeComputationAxiom___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Expr_hasNativeComputationAxiom(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_hasNativeComputationAxiom___boxed(lean_object*);
static lean_once_cell_t l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__0;
static lean_once_cell_t l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__1;
static lean_once_cell_t l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__2;
static lean_once_cell_t l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3;
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Declaration_getNativeComputationAxioms_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Declaration_getNativeComputationAxioms_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_contains___at___00Lean_Declaration_getNativeComputationAxioms_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_contains___at___00Lean_Declaration_getNativeComputationAxioms_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__0(lean_object*, lean_object*);
static const lean_closure_object l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__0, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__7___closed__0 = (const lean_object*)&l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__7___closed__0_value;
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__7(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__6_spec__9(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__8_spec__12(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__8(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__2_spec__3(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__2_spec__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__2(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__4_spec__6(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__4_spec__6___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__4(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__4___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__3(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1___boxed(lean_object*, lean_object*);
static const lean_array_object l_Lean_Declaration_getNativeComputationAxioms___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Declaration_getNativeComputationAxioms___closed__0 = (const lean_object*)&l_Lean_Declaration_getNativeComputationAxioms___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Declaration_getNativeComputationAxioms(lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_checkTrustEvalAsAxioms_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_checkTrustEvalAsAxioms_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_checkTrustEvalAsAxioms_spec__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_checkTrustEvalAsAxioms_spec__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logErrorAt___at___00Lean_checkTrustEvalAsAxioms_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logErrorAt___at___00Lean_checkTrustEvalAsAxioms_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 513, .m_capacity = 513, .m_length = 512, .m_data = "` uses native computation, which requires trusting the Lean compiler\n\nIt proves the goal by evaluating code like `#eval` does, following `@[implemented_by]` and `@[extern]` implementations, and asserting the result as a new axiom, instead of constructing a proof that the kernel can check. Relying on such a proof means trusting the Lean compiler and all `@[implemented_by]` and `@[extern]` implementations involved, including those introduced by `unsafe` terms, in addition to the kernel. `#print axioms` lists "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__1;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 365, .m_capacity = 365, .m_length = 364, .m_data = " for this declaration and every declaration depending on it, and `lake comparator` and `lake check` fail on them.\n\nIf this is acceptable, native computation can be allowed for a single declaration using `set_option trustEvalAsAxioms true in`, or for an entire project by setting `trustEvalAsAxioms` to `true` in the `leanOptions` of the Lake package configuration."};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__2_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__3;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ", "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__4_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__4_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__5 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__5_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__5_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__6 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__6_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "the axioms "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__7 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__7_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__8;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "the axiom "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__9 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__9_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__10;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00Lean_checkTrustEvalAsAxioms_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00Lean_checkTrustEvalAsAxioms_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_any___at___00Lean_checkTrustEvalAsAxioms_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_any___at___00Lean_checkTrustEvalAsAxioms_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_checkTrustEvalAsAxioms_spec__0(lean_object*, lean_object*);
static const lean_array_object l_Lean_checkTrustEvalAsAxioms___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_checkTrustEvalAsAxioms___closed__0 = (const lean_object*)&l_Lean_checkTrustEvalAsAxioms___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_checkTrustEvalAsAxioms(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_checkTrustEvalAsAxioms___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_AddDecl_0__Lean_initFn___closed__0_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "addDecl"};
static const lean_object* l___private_Lean_AddDecl_0__Lean_initFn___closed__0_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__0_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_AddDecl_0__Lean_initFn___closed__1_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__0_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(105, 231, 4, 60, 254, 77, 195, 237)}};
static const lean_object* l___private_Lean_AddDecl_0__Lean_initFn___closed__1_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__1_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_AddDecl_0__Lean_initFn___closed__2_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_AddDecl_0__Lean_initFn___closed__2_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__2_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_AddDecl_0__Lean_initFn___closed__3_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__2_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_AddDecl_0__Lean_initFn___closed__3_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__3_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_AddDecl_0__Lean_initFn___closed__4_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__3_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__5_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_AddDecl_0__Lean_initFn___closed__4_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__4_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_AddDecl_0__Lean_initFn___closed__5_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "AddDecl"};
static const lean_object* l___private_Lean_AddDecl_0__Lean_initFn___closed__5_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__5_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_AddDecl_0__Lean_initFn___closed__6_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__4_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__5_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(15, 97, 208, 69, 128, 127, 228, 3)}};
static const lean_object* l___private_Lean_AddDecl_0__Lean_initFn___closed__6_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__6_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_AddDecl_0__Lean_initFn___closed__7_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__6_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(162, 171, 242, 31, 173, 26, 83, 224)}};
static const lean_object* l___private_Lean_AddDecl_0__Lean_initFn___closed__7_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__7_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_AddDecl_0__Lean_initFn___closed__8_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__7_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__5_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(131, 0, 147, 169, 205, 191, 49, 101)}};
static const lean_object* l___private_Lean_AddDecl_0__Lean_initFn___closed__8_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__8_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_AddDecl_0__Lean_initFn___closed__9_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_AddDecl_0__Lean_initFn___closed__9_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__9_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_AddDecl_0__Lean_initFn___closed__10_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__8_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__9_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(226, 50, 5, 71, 0, 154, 50, 2)}};
static const lean_object* l___private_Lean_AddDecl_0__Lean_initFn___closed__10_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__10_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_AddDecl_0__Lean_initFn___closed__11_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_AddDecl_0__Lean_initFn___closed__11_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__11_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_AddDecl_0__Lean_initFn___closed__12_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__10_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__11_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(107, 66, 231, 246, 189, 183, 24, 140)}};
static const lean_object* l___private_Lean_AddDecl_0__Lean_initFn___closed__12_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__12_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_AddDecl_0__Lean_initFn___closed__13_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__12_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__5_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(86, 225, 3, 95, 219, 217, 43, 37)}};
static const lean_object* l___private_Lean_AddDecl_0__Lean_initFn___closed__13_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__13_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_AddDecl_0__Lean_initFn___closed__14_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__13_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__5_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(11, 165, 226, 64, 111, 214, 252, 38)}};
static const lean_object* l___private_Lean_AddDecl_0__Lean_initFn___closed__14_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__14_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_AddDecl_0__Lean_initFn___closed__15_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__14_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value),((lean_object*)(((size_t)(337188874) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(137, 24, 7, 166, 250, 194, 253, 69)}};
static const lean_object* l___private_Lean_AddDecl_0__Lean_initFn___closed__15_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__15_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_AddDecl_0__Lean_initFn___closed__16_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_AddDecl_0__Lean_initFn___closed__16_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__16_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_AddDecl_0__Lean_initFn___closed__17_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__15_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__16_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(26, 77, 113, 4, 170, 120, 135, 144)}};
static const lean_object* l___private_Lean_AddDecl_0__Lean_initFn___closed__17_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__17_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_AddDecl_0__Lean_initFn___closed__18_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_AddDecl_0__Lean_initFn___closed__18_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__18_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_AddDecl_0__Lean_initFn___closed__19_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__17_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__18_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(102, 231, 39, 100, 49, 121, 171, 214)}};
static const lean_object* l___private_Lean_AddDecl_0__Lean_initFn___closed__19_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__19_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_AddDecl_0__Lean_initFn___closed__20_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__19_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value),((lean_object*)(((size_t)(2) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(167, 65, 246, 223, 87, 31, 234, 242)}};
static const lean_object* l___private_Lean_AddDecl_0__Lean_initFn___closed__20_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__20_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_recordOriginalConstKind(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_recordOriginalConstKind___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3___redArg();
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__0_value;
static const lean_string_object l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "sorryAx"};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__1 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__1_value;
static const lean_ctor_object l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(196, 190, 164, 146, 38, 179, 69, 72)}};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__2 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__2_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__3;
static lean_once_cell_t l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__4;
static lean_once_cell_t l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__5;
static lean_once_cell_t l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__6;
static lean_once_cell_t l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__7;
static const lean_string_object l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Bool"};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__8 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__8_value;
static const lean_string_object l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "true"};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__9 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__9_value;
static const lean_ctor_object l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__10_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__8_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__10_value_aux_0),((lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__9_value),LEAN_SCALAR_PTR_LITERAL(22, 245, 194, 28, 184, 9, 113, 128)}};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__10 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__10_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__11;
static lean_once_cell_t l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__12;
static const lean_ctor_object l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__13 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__13_value;
static const lean_ctor_object l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__13_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__14 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__14_value;
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_profileitM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_profileitM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__0(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "typechecking declarations "};
static const lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__0___closed__0 = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__0___closed__0_value;
static lean_once_cell_t l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__2_spec__4(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__3___redArg(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__4(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__4___boxed(lean_object*);
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "<exception thrown while producing trace node message>"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__0 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__0_value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0___closed__7_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0 = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "type checking"};
static const lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___closed__0 = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___closed__0_value;
static const lean_string_object l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Kernel"};
static const lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___closed__1 = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___closed__1_value;
static const lean_ctor_object l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___closed__1_value),LEAN_SCALAR_PTR_LITERAL(213, 59, 86, 63, 192, 192, 9, 44)}};
static const lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___closed__2 = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "adding declarations "};
static const lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__3___closed__0 = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__3___closed__0_value;
static lean_once_cell_t l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__3___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 53, .m_capacity = 53, .m_length = 52, .m_data = "no matching async adding rules, adding synchronously"};
static const lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4___closed__0 = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4___closed__0_value;
static lean_once_cell_t l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_all___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_List_all___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__2___boxed(lean_object*);
static const lean_string_object l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "addDeclCore"};
static const lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__0 = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__0_value;
static const lean_ctor_object l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__8_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 15, 132, 113, 234, 47, 152, 164)}};
static const lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__1 = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__1_value;
static const lean_string_object l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 45, .m_capacity = 45, .m_length = 44, .m_data = "no matching exporting rules, exporting as is"};
static const lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__2 = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__2_value;
static lean_once_cell_t l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3;
static const lean_string_object l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "not exporting private declaration at all"};
static const lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__4 = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__4_value;
static lean_once_cell_t l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5;
static const lean_string_object l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "private decl under `privateInPublic`, exporting as is"};
static const lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__6 = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__6_value;
static lean_once_cell_t l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7;
LEAN_EXPORT struct lean_results_1 l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "exporting definition "};
static const lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__0 = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__0_value;
static lean_once_cell_t l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1;
static const lean_string_object l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = " as axiom"};
static const lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__2 = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__2_value;
static lean_once_cell_t l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__7(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__14(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__11(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__1(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0;
static const lean_string_object l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "exporting theorem "};
static const lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__1 = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__1_value;
static lean_once_cell_t l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__2;
static const lean_string_object l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "exporting opaque "};
static const lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__3 = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__3_value;
static lean_once_cell_t l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__4;
LEAN_EXPORT struct lean_results_1 l___private_Lean_AddDecl_0__Lean_addDeclCore(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_addDecl_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_addDecl_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addDecl(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_addAndCompile_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_addAndCompile_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addAndCompile(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addAndCompile___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_addAndCompile_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_addAndCompile_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_AddDecl_0__Lean_kernelMaxRecDepth_spec__0(lean_object* v_opts_1_, lean_object* v_opt_2_){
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
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_AddDecl_0__Lean_kernelMaxRecDepth_spec__0___boxed(lean_object* v_opts_9_, lean_object* v_opt_10_){
_start:
{
lean_object* v_res_11_; 
v_res_11_ = l_Lean_Option_get___at___00__private_Lean_AddDecl_0__Lean_kernelMaxRecDepth_spec__0(v_opts_9_, v_opt_10_);
lean_dec_ref(v_opt_10_);
lean_dec_ref(v_opts_9_);
return v_res_11_;
}
}
static lean_object* _init_l___private_Lean_AddDecl_0__Lean_kernelMaxRecDepth___closed__0(void){
_start:
{
lean_object* v___x_12_; lean_object* v___x_13_; lean_object* v___x_14_; 
v___x_12_ = l_System_Platform_numBits;
v___x_13_ = lean_unsigned_to_nat(2u);
v___x_14_ = lean_nat_pow(v___x_13_, v___x_12_);
return v___x_14_;
}
}
LEAN_EXPORT size_t l___private_Lean_AddDecl_0__Lean_kernelMaxRecDepth(lean_object* v_opts_15_){
_start:
{
lean_object* v___x_16_; lean_object* v_max_17_; lean_object* v___x_18_; uint8_t v___x_19_; 
v___x_16_ = l_Lean_maxRecDepth;
v_max_17_ = l_Lean_Option_get___at___00__private_Lean_AddDecl_0__Lean_kernelMaxRecDepth_spec__0(v_opts_15_, v___x_16_);
v___x_18_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_kernelMaxRecDepth___closed__0, &l___private_Lean_AddDecl_0__Lean_kernelMaxRecDepth___closed__0_once, _init_l___private_Lean_AddDecl_0__Lean_kernelMaxRecDepth___closed__0);
v___x_19_ = lean_nat_dec_lt(v_max_17_, v___x_18_);
if (v___x_19_ == 0)
{
size_t v___x_20_; 
lean_dec(v_max_17_);
v___x_20_ = ((size_t)0ULL);
return v___x_20_;
}
else
{
size_t v___x_21_; 
v___x_21_ = lean_usize_of_nat(v_max_17_);
lean_dec(v_max_17_);
return v___x_21_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_kernelMaxRecDepth___boxed(lean_object* v_opts_22_){
_start:
{
size_t v_res_23_; lean_object* v_r_24_; 
v_res_23_ = l___private_Lean_AddDecl_0__Lean_kernelMaxRecDepth(v_opts_22_);
lean_dec_ref(v_opts_22_);
v_r_24_ = lean_box_usize(v_res_23_);
return v_r_24_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(lean_object* v_opts_25_, lean_object* v_opt_26_){
_start:
{
lean_object* v_name_27_; lean_object* v_defValue_28_; lean_object* v_map_29_; lean_object* v___x_30_; 
v_name_27_ = lean_ctor_get(v_opt_26_, 0);
v_defValue_28_ = lean_ctor_get(v_opt_26_, 1);
v_map_29_ = lean_ctor_get(v_opts_25_, 0);
v___x_30_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_29_, v_name_27_);
if (!lean_is_scalar(v___x_30_))
{
lean_object* v_val_32_; 
v_val_32_ = lean_ctor_get(v___x_30_, 0);
lean_inc(v_val_32_);
lean_dec_ref_known(v___x_30_, 1);
if (lean_obj_tag(v_val_32_) == 1)
{
uint8_t v_v_33_; 
v_v_33_ = lean_ctor_get_uint8(v_val_32_, 0);
lean_dec_ref_known(v_val_32_, 0);
return v_v_33_;
}
else
{
uint8_t v___x_34_; 
lean_dec(v_val_32_);
v___x_34_ = lean_unbox(v_defValue_28_);
return v___x_34_;
}
}
else
{
uint8_t v___x_31_; 
v___x_31_ = lean_unbox(v_defValue_28_);
return v___x_31_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0___boxed(lean_object* v_opts_35_, lean_object* v_opt_36_){
_start:
{
uint8_t v_res_37_; lean_object* v_r_38_; 
v_res_37_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v_opts_35_, v_opt_36_);
lean_dec_ref(v_opt_36_);
lean_dec_ref(v_opts_35_);
v_r_38_ = lean_box(v_res_37_);
return v_r_38_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Kernel_Environment_addDecl(lean_object* v_env_39_, lean_object* v_opts_40_, lean_object* v_decl_41_, lean_object* v_cancelTk_x3f_42_){
_start:
{
lean_object* v___x_43_; uint8_t v___x_44_; 
v___x_43_ = l_Lean_debug_skipKernelTC;
v___x_44_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v_opts_40_, v___x_43_);
if (v___x_44_ == 0)
{
lean_object* v___x_45_; size_t v___x_46_; size_t v___x_47_; lean_object* v___x_48_; 
v___x_45_ = l_Lean_Core_getMaxHeartbeats(v_opts_40_);
v___x_46_ = lean_usize_of_nat(v___x_45_);
lean_dec(v___x_45_);
v___x_47_ = l___private_Lean_AddDecl_0__Lean_kernelMaxRecDepth(v_opts_40_);
v___x_48_ = lean_add_decl(v_env_39_, v___x_46_, v___x_47_, v_decl_41_, v_cancelTk_x3f_42_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_48_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_48_);
lean_dec_ref(v___x_48_);
return _res;
}
else
{
lean_object* v___x_49_; 
v___x_49_ = lean_add_decl_without_checking(v_env_39_, v_decl_41_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_49_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_49_);
lean_dec_ref(v___x_49_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Kernel_Environment_addDecl___boxed(lean_object* v_env_50_, lean_object* v_opts_51_, lean_object* v_decl_52_, lean_object* v_cancelTk_x3f_53_){
_start:
{
lean_object* v_res_54_; 
{
struct lean_results_1 _res = l_Lean_Kernel_Environment_addDecl(v_env_50_, v_opts_51_, v_decl_52_, v_cancelTk_x3f_53_);
v_res_54_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_54_, 0, _res.v0);
}
lean_dec(v_cancelTk_x3f_53_);
lean_dec(v_decl_52_);
lean_dec_ref(v_opts_51_);
return v_res_54_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_AddDecl_0__Lean_Environment_addDeclAux(lean_object* v_env_55_, lean_object* v_opts_56_, lean_object* v_decl_57_, lean_object* v_cancelTk_x3f_58_){
_start:
{
lean_object* v___x_59_; size_t v___x_60_; size_t v___x_61_; lean_object* v___x_62_; uint8_t v___x_63_; 
v___x_59_ = l_Lean_Core_getMaxHeartbeats(v_opts_56_);
v___x_60_ = lean_usize_of_nat(v___x_59_);
lean_dec(v___x_59_);
v___x_61_ = l___private_Lean_AddDecl_0__Lean_kernelMaxRecDepth(v_opts_56_);
v___x_62_ = l_Lean_debug_skipKernelTC;
v___x_63_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v_opts_56_, v___x_62_);
if (v___x_63_ == 0)
{
uint8_t v___x_64_; 
v___x_64_ = 1;
return l_Lean_Environment_addDeclCore(v_env_55_, v___x_60_, v___x_61_, v_decl_57_, v_cancelTk_x3f_58_, v___x_64_);
}
else
{
uint8_t v___x_67_; 
v___x_67_ = 0;
return l_Lean_Environment_addDeclCore(v_env_55_, v___x_60_, v___x_61_, v_decl_57_, v_cancelTk_x3f_58_, v___x_67_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_Environment_addDeclAux___boxed(lean_object* v_env_70_, lean_object* v_opts_71_, lean_object* v_decl_72_, lean_object* v_cancelTk_x3f_73_){
_start:
{
lean_object* v_res_74_; 
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_Environment_addDeclAux(v_env_70_, v_opts_71_, v_decl_72_, v_cancelTk_x3f_73_);
v_res_74_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_74_, 0, _res.v0);
}
lean_dec(v_cancelTk_x3f_73_);
lean_dec(v_decl_72_);
lean_dec_ref(v_opts_71_);
return v_res_74_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_snapshotEnvLinterOptions_spec__1___redArg(lean_object* v_a_75_, lean_object* v_as_76_, size_t v_sz_77_, size_t v_i_78_, lean_object* v_b_79_){
_start:
{
uint8_t v___x_81_; 
v___x_81_ = lean_usize_dec_lt(v_i_78_, v_sz_77_);
if (v___x_81_ == 0)
{
uint8_t v_tag_82_; 
v_tag_82_ = 0;
struct lean_results_1 _res = {v_b_79_, v_tag_82_};
return _res;
}
else
{
lean_object* v_a_83_; lean_object* v_name_84_; uint8_t v___x_85_; lean_object* v___x_86_; lean_object* v___x_87_; size_t v___x_88_; size_t v___x_89_; 
v_a_83_ = lean_array_uget_borrowed(v_as_76_, v_i_78_);
v_name_84_ = lean_ctor_get(v_a_83_, 0);
v___x_85_ = l_Lean_Linter_getLinterValue(v_a_83_, v_a_75_);
v___x_86_ = lean_box(v___x_85_);
lean_inc(v_name_84_);
v___x_87_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_name_84_, v___x_86_, v_b_79_);
v___x_88_ = ((size_t)1ULL);
v___x_89_ = lean_usize_add(v_i_78_, v___x_88_);
v_i_78_ = v___x_89_;
v_b_79_ = v___x_87_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_snapshotEnvLinterOptions_spec__1___redArg___boxed(lean_object* v_a_92_, lean_object* v_as_93_, lean_object* v_sz_94_, lean_object* v_i_95_, lean_object* v_b_96_, lean_object* v___y_97_){
_start:
{
size_t v_sz_boxed_98_; size_t v_i_boxed_99_; lean_object* v_res_100_; 
v_sz_boxed_98_ = lean_unbox_usize(v_sz_94_);
lean_dec(v_sz_94_);
v_i_boxed_99_ = lean_unbox_usize(v_i_95_);
lean_dec(v_i_95_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_snapshotEnvLinterOptions_spec__1___redArg(v_a_92_, v_as_93_, v_sz_boxed_98_, v_i_boxed_99_, v_b_96_);
v_res_100_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_100_, 0, _res.v0);
}
lean_dec_ref(v_as_93_);
lean_dec_ref(v_a_92_);
return v_res_100_;
}
}
static lean_object* _init_l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_snapshotEnvLinterOptions_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_101_; lean_object* v___x_102_; 
v___x_101_ = l_Lean_Linter_instInhabitedLinterSetsState_default;
v___x_102_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_101_);
return v___x_102_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_snapshotEnvLinterOptions_spec__0_spec__0___redArg(lean_object* v_o_103_, lean_object* v___y_104_){
_start:
{
lean_object* v___x_106_; lean_object* v_env_107_; lean_object* v___x_108_; lean_object* v_toEnvExtension_109_; lean_object* v_asyncMode_110_; lean_object* v___x_111_; uint8_t v___x_112_; lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v_state_115_; lean_object* v_merged_116_; lean_object* v___x_118_; uint8_t v_isShared_119_; uint8_t v_isSharedCheck_124_; 
v___x_106_ = lean_st_ref_get(v___y_104_);
v_env_107_ = lean_ctor_get(v___x_106_, 0);
lean_inc_ref(v_env_107_);
lean_dec(v___x_106_);
v___x_108_ = l_Lean_Linter_linterSetsExt;
v_toEnvExtension_109_ = lean_ctor_get(v___x_108_, 0);
v_asyncMode_110_ = lean_ctor_get(v_toEnvExtension_109_, 2);
v___x_111_ = lean_box(0);
v___x_112_ = 0;
v___x_113_ = lean_obj_once(&l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_snapshotEnvLinterOptions_spec__0_spec__0___redArg___closed__0, &l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_snapshotEnvLinterOptions_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_snapshotEnvLinterOptions_spec__0_spec__0___redArg___closed__0);
v___x_114_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_113_, v_toEnvExtension_109_, v_env_107_, v_asyncMode_110_, v___x_111_, v___x_112_);
lean_dec_ref(v_env_107_);
v_state_115_ = lean_ctor_get(v___x_114_, 1);
lean_inc(v_state_115_);
lean_dec(v___x_114_);
v_merged_116_ = lean_ctor_get(v_state_115_, 0);
v_isSharedCheck_124_ = !lean_is_exclusive(v_state_115_);
if (v_isSharedCheck_124_ == 0)
{
lean_object* v_unused_125_; 
v_unused_125_ = lean_ctor_get(v_state_115_, 1);
lean_dec(v_unused_125_);
v___x_118_ = v_state_115_;
v_isShared_119_ = v_isSharedCheck_124_;
goto v_resetjp_117_;
}
else
{
lean_inc(v_merged_116_);
lean_dec(v_state_115_);
v___x_118_ = lean_box(0);
v_isShared_119_ = v_isSharedCheck_124_;
goto v_resetjp_117_;
}
v_resetjp_117_:
{
lean_object* v___x_121_; 
if (v_isShared_119_ == 0)
{
lean_ctor_set(v___x_118_, 1, v_merged_116_);
lean_ctor_set(v___x_118_, 0, v_o_103_);
v___x_121_ = v___x_118_;
goto v_reusejp_120_;
}
else
{
lean_object* v_reuseFailAlloc_123_; 
v_reuseFailAlloc_123_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_123_, 0, v_o_103_);
lean_ctor_set(v_reuseFailAlloc_123_, 1, v_merged_116_);
v___x_121_ = v_reuseFailAlloc_123_;
goto v_reusejp_120_;
}
v_reusejp_120_:
{
uint8_t v_tag_122_; 
v_tag_122_ = 0;
struct lean_results_1 _res = {v___x_121_, v_tag_122_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_snapshotEnvLinterOptions_spec__0_spec__0___redArg___boxed(lean_object* v_o_126_, lean_object* v___y_127_, lean_object* v___y_128_){
_start:
{
lean_object* v_res_129_; 
{
struct lean_results_1 _res = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_snapshotEnvLinterOptions_spec__0_spec__0___redArg(v_o_126_, v___y_127_);
v_res_129_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_129_, 0, _res.v0);
}
lean_dec(v___y_127_);
return v_res_129_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_getLinterOptions___at___00Lean_snapshotEnvLinterOptions_spec__0(lean_object* v___y_130_, lean_object* v___y_131_){
_start:
{
lean_object* v___x_133_; 
v___x_133_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_130_);
return l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_snapshotEnvLinterOptions_spec__0_spec__0___redArg(v___x_133_, v___y_131_);
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00Lean_snapshotEnvLinterOptions_spec__0___boxed(lean_object* v___y_136_, lean_object* v___y_137_, lean_object* v___y_138_){
_start:
{
lean_object* v_res_139_; 
{
struct lean_results_1 _res = l_Lean_Linter_getLinterOptions___at___00Lean_snapshotEnvLinterOptions_spec__0(v___y_136_, v___y_137_);
v_res_139_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_139_, 0, _res.v0);
}
lean_dec(v___y_137_);
lean_dec_ref(v___y_136_);
return v_res_139_;
}
}
static lean_object* _init_l_Lean_snapshotEnvLinterOptions___closed__0(void){
_start:
{
lean_object* v___x_140_; 
v___x_140_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_140_;
}
}
static lean_object* _init_l_Lean_snapshotEnvLinterOptions___closed__1(void){
_start:
{
lean_object* v___x_141_; lean_object* v___x_142_; 
v___x_141_ = lean_obj_once(&l_Lean_snapshotEnvLinterOptions___closed__0, &l_Lean_snapshotEnvLinterOptions___closed__0_once, _init_l_Lean_snapshotEnvLinterOptions___closed__0);
v___x_142_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_142_, 0, v___x_141_);
return v___x_142_;
}
}
static lean_object* _init_l_Lean_snapshotEnvLinterOptions___closed__2(void){
_start:
{
lean_object* v___x_143_; lean_object* v___x_144_; 
v___x_143_ = lean_obj_once(&l_Lean_snapshotEnvLinterOptions___closed__1, &l_Lean_snapshotEnvLinterOptions___closed__1_once, _init_l_Lean_snapshotEnvLinterOptions___closed__1);
v___x_144_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_144_, 0, v___x_143_);
lean_ctor_set(v___x_144_, 1, v___x_143_);
return v___x_144_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_snapshotEnvLinterOptions(lean_object* v_declName_145_, lean_object* v_a_146_, lean_object* v_a_147_){
_start:
{
lean_object* v___x_149_; lean_object* v___x_150_; lean_object* v___x_151_; lean_object* v___x_152_; uint8_t v___x_153_; 
v___x_149_ = l_Lean_Linter_envLinterOptionsRef;
v___x_150_ = lean_st_ref_get(v___x_149_);
v___x_151_ = lean_array_get_size(v___x_150_);
v___x_152_ = lean_unsigned_to_nat(0u);
v___x_153_ = lean_nat_dec_eq(v___x_151_, v___x_152_);
if (v___x_153_ == 0)
{
lean_object* v___y_154_; uint8_t v___y_155_; lean_object* v___y_156_; uint8_t v___y_157_; 
{
struct lean_results_1 _res = l_Lean_Linter_getLinterOptions___at___00Lean_snapshotEnvLinterOptions_spec__0(v_a_146_, v_a_147_);
v___y_154_ = _res.v0;
v___y_155_ = _res.v1;
}
lean_inc(v_declName_145_);
{
struct lean_results_1 _res = l_Lean_isAutoDeclOrPrivate__Internal___redArg(v_declName_145_, v_a_147_);
v___y_156_ = _res.v0;
v___y_157_ = _res.v1;
}
if (v___y_157_ == 0)
{
uint8_t v___x_158_; 
v___x_158_ = lean_unbox(v___y_156_);
if (v___x_158_ == 0)
{
lean_object* v___x_159_; size_t v_sz_160_; size_t v___x_161_; lean_object* v___y_162_; uint8_t v___y_163_; 
v___x_159_ = lean_box(1);
v_sz_160_ = lean_array_size(v___x_150_);
v___x_161_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_snapshotEnvLinterOptions_spec__1___redArg(v___y_154_, v___x_150_, v_sz_160_, v___x_161_, v___x_159_);
v___y_162_ = _res.v0;
v___y_163_ = _res.v1;
}
lean_dec(v___x_150_);
lean_dec(v___y_154_);
if (v___y_163_ == 0)
{
lean_object* v___x_164_; lean_object* v_env_165_; lean_object* v_nextMacroScope_166_; lean_object* v_ngen_167_; lean_object* v_auxDeclNGen_168_; lean_object* v_traceState_169_; lean_object* v_recordedDeps_170_; lean_object* v_messages_171_; lean_object* v_infoState_172_; lean_object* v_snapshotTasks_173_; lean_object* v___x_175_; uint8_t v_isShared_176_; uint8_t v_isSharedCheck_187_; 
v___x_164_ = lean_st_ref_take(v_a_147_);
v_env_165_ = lean_ctor_get(v___x_164_, 0);
v_nextMacroScope_166_ = lean_ctor_get(v___x_164_, 1);
v_ngen_167_ = lean_ctor_get(v___x_164_, 2);
v_auxDeclNGen_168_ = lean_ctor_get(v___x_164_, 3);
v_traceState_169_ = lean_ctor_get(v___x_164_, 4);
v_recordedDeps_170_ = lean_ctor_get(v___x_164_, 6);
v_messages_171_ = lean_ctor_get(v___x_164_, 7);
v_infoState_172_ = lean_ctor_get(v___x_164_, 8);
v_snapshotTasks_173_ = lean_ctor_get(v___x_164_, 9);
v_isSharedCheck_187_ = !lean_is_exclusive(v___x_164_);
if (v_isSharedCheck_187_ == 0)
{
lean_object* v_unused_188_; 
v_unused_188_ = lean_ctor_get(v___x_164_, 5);
lean_dec(v_unused_188_);
v___x_175_ = v___x_164_;
v_isShared_176_ = v_isSharedCheck_187_;
goto v_resetjp_174_;
}
else
{
lean_inc(v_snapshotTasks_173_);
lean_inc(v_infoState_172_);
lean_inc(v_messages_171_);
lean_inc(v_recordedDeps_170_);
lean_inc(v_traceState_169_);
lean_inc(v_auxDeclNGen_168_);
lean_inc(v_ngen_167_);
lean_inc(v_nextMacroScope_166_);
lean_inc(v_env_165_);
lean_dec(v___x_164_);
v___x_175_ = lean_box(0);
v_isShared_176_ = v_isSharedCheck_187_;
goto v_resetjp_174_;
}
v_resetjp_174_:
{
lean_object* v___x_177_; lean_object* v___x_178_; uint8_t v___x_179_; lean_object* v___x_180_; lean_object* v___x_181_; lean_object* v___x_183_; 
v___x_177_ = lean_box(0);
v___x_178_ = l_Lean_Linter_envLinterSnapshotExt;
v___x_179_ = lean_unbox(v___y_156_);
lean_dec(v___y_156_);
v___x_180_ = l_Lean_MapDeclarationExtension_insert___redArg(v___x_178_, v_env_165_, v_declName_145_, v___y_162_, v___x_179_);
v___x_181_ = lean_obj_once(&l_Lean_snapshotEnvLinterOptions___closed__2, &l_Lean_snapshotEnvLinterOptions___closed__2_once, _init_l_Lean_snapshotEnvLinterOptions___closed__2);
if (v_isShared_176_ == 0)
{
lean_ctor_set(v___x_175_, 5, v___x_181_);
lean_ctor_set(v___x_175_, 0, v___x_180_);
v___x_183_ = v___x_175_;
goto v_reusejp_182_;
}
else
{
lean_object* v_reuseFailAlloc_186_; 
v_reuseFailAlloc_186_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_186_, 0, v___x_180_);
lean_ctor_set(v_reuseFailAlloc_186_, 1, v_nextMacroScope_166_);
lean_ctor_set(v_reuseFailAlloc_186_, 2, v_ngen_167_);
lean_ctor_set(v_reuseFailAlloc_186_, 3, v_auxDeclNGen_168_);
lean_ctor_set(v_reuseFailAlloc_186_, 4, v_traceState_169_);
lean_ctor_set(v_reuseFailAlloc_186_, 5, v___x_181_);
lean_ctor_set(v_reuseFailAlloc_186_, 6, v_recordedDeps_170_);
lean_ctor_set(v_reuseFailAlloc_186_, 7, v_messages_171_);
lean_ctor_set(v_reuseFailAlloc_186_, 8, v_infoState_172_);
lean_ctor_set(v_reuseFailAlloc_186_, 9, v_snapshotTasks_173_);
v___x_183_ = v_reuseFailAlloc_186_;
goto v_reusejp_182_;
}
v_reusejp_182_:
{
lean_object* v___x_184_; uint8_t v_tag_185_; 
v___x_184_ = lean_st_ref_put(v_a_147_, v___x_183_);
v_tag_185_ = 0;
struct lean_results_1 _res = {v___x_177_, v_tag_185_};
return _res;
}
}
}
else
{
uint8_t v_tag_189_; 
lean_dec(v___y_156_);
lean_dec(v_declName_145_);
v_tag_189_ = 1;
struct lean_results_1 _res = {v___y_162_, v_tag_189_};
return _res;
}
}
else
{
lean_object* v___x_190_; uint8_t v_tag_191_; 
lean_dec(v___y_156_);
lean_dec(v___y_154_);
lean_dec(v___x_150_);
lean_dec(v_declName_145_);
v___x_190_ = lean_box(0);
v_tag_191_ = 0;
struct lean_results_1 _res = {v___x_190_, v_tag_191_};
return _res;
}
}
else
{
uint8_t v_tag_192_; 
lean_dec(v___y_154_);
lean_dec(v___x_150_);
lean_dec(v_declName_145_);
v_tag_192_ = 1;
struct lean_results_1 _res = {v___y_156_, v_tag_192_};
return _res;
}
}
else
{
lean_object* v___x_193_; uint8_t v_tag_194_; 
lean_dec(v___x_150_);
lean_dec(v_declName_145_);
v___x_193_ = lean_box(0);
v_tag_194_ = 0;
struct lean_results_1 _res = {v___x_193_, v_tag_194_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_snapshotEnvLinterOptions___boxed(lean_object* v_declName_195_, lean_object* v_a_196_, lean_object* v_a_197_, lean_object* v_a_198_){
_start:
{
lean_object* v_res_199_; 
{
struct lean_results_1 _res = l_Lean_snapshotEnvLinterOptions(v_declName_195_, v_a_196_, v_a_197_);
v_res_199_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_199_, 0, _res.v0);
}
lean_dec(v_a_197_);
lean_dec_ref(v_a_196_);
return v_res_199_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_snapshotEnvLinterOptions_spec__0_spec__0(lean_object* v_o_200_, lean_object* v___y_201_, lean_object* v___y_202_){
_start:
{
return l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_snapshotEnvLinterOptions_spec__0_spec__0___redArg(v_o_200_, v___y_202_);
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_snapshotEnvLinterOptions_spec__0_spec__0___boxed(lean_object* v_o_206_, lean_object* v___y_207_, lean_object* v___y_208_, lean_object* v___y_209_){
_start:
{
lean_object* v_res_210_; 
{
struct lean_results_1 _res = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_snapshotEnvLinterOptions_spec__0_spec__0(v_o_206_, v___y_207_, v___y_208_);
v_res_210_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_210_, 0, _res.v0);
}
lean_dec(v___y_208_);
lean_dec_ref(v___y_207_);
return v_res_210_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_snapshotEnvLinterOptions_spec__1(lean_object* v_a_211_, lean_object* v_as_212_, size_t v_sz_213_, size_t v_i_214_, lean_object* v_b_215_, lean_object* v___y_216_, lean_object* v___y_217_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_snapshotEnvLinterOptions_spec__1___redArg(v_a_211_, v_as_212_, v_sz_213_, v_i_214_, v_b_215_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_snapshotEnvLinterOptions_spec__1___boxed(lean_object* v_a_221_, lean_object* v_as_222_, lean_object* v_sz_223_, lean_object* v_i_224_, lean_object* v_b_225_, lean_object* v___y_226_, lean_object* v___y_227_, lean_object* v___y_228_){
_start:
{
size_t v_sz_boxed_229_; size_t v_i_boxed_230_; lean_object* v_res_231_; 
v_sz_boxed_229_ = lean_unbox_usize(v_sz_223_);
lean_dec(v_sz_223_);
v_i_boxed_230_ = lean_unbox_usize(v_i_224_);
lean_dec(v_i_224_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_snapshotEnvLinterOptions_spec__1(v_a_221_, v_as_222_, v_sz_boxed_229_, v_i_boxed_230_, v_b_225_, v___y_226_, v___y_227_);
v_res_231_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_231_, 0, _res.v0);
}
lean_dec(v___y_227_);
lean_dec_ref(v___y_226_);
lean_dec_ref(v_as_222_);
lean_dec_ref(v_a_221_);
return v_res_231_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_AddDecl_0__Lean_isNamespaceName(lean_object* v_x_232_){
_start:
{
if (lean_obj_tag(v_x_232_) == 1)
{
lean_object* v_pre_233_; 
v_pre_233_ = lean_ctor_get(v_x_232_, 0);
if (lean_obj_tag(v_pre_233_) == 0)
{
uint8_t v___x_234_; 
v___x_234_ = 1;
return v___x_234_;
}
else
{
v_x_232_ = v_pre_233_;
goto _start;
}
}
else
{
uint8_t v___x_236_; 
v___x_236_ = 0;
return v___x_236_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_isNamespaceName___boxed(lean_object* v_x_237_){
_start:
{
uint8_t v_res_238_; lean_object* v_r_239_; 
v_res_238_ = l___private_Lean_AddDecl_0__Lean_isNamespaceName(v_x_237_);
lean_dec(v_x_237_);
v_r_239_ = lean_box(v_res_238_);
return v_r_239_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_registerNamePrefixes_go(lean_object* v_env_240_, lean_object* v_x_241_){
_start:
{
if (lean_obj_tag(v_x_241_) == 1)
{
lean_object* v_pre_242_; uint8_t v___x_243_; 
v_pre_242_ = lean_ctor_get(v_x_241_, 0);
lean_inc(v_pre_242_);
lean_dec_ref_known(v_x_241_, 2);
v___x_243_ = l___private_Lean_AddDecl_0__Lean_isNamespaceName(v_pre_242_);
if (v___x_243_ == 0)
{
lean_dec(v_pre_242_);
return v_env_240_;
}
else
{
lean_object* v___x_244_; 
lean_inc(v_pre_242_);
v___x_244_ = l_Lean_Environment_registerNamespace(v_env_240_, v_pre_242_);
v_env_240_ = v___x_244_;
v_x_241_ = v_pre_242_;
goto _start;
}
}
else
{
lean_dec(v_x_241_);
return v_env_240_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_registerNamePrefixes(lean_object* v_env_246_, lean_object* v_name_247_){
_start:
{
lean_object* v_name_248_; uint32_t v___y_250_; 
v_name_248_ = l_Lean_privateToUserName(v_name_247_);
if (lean_obj_tag(v_name_248_) == 1)
{
lean_object* v_str_254_; lean_object* v___x_255_; lean_object* v___x_256_; uint8_t v_decide_257_; 
v_str_254_ = lean_ctor_get(v_name_248_, 1);
v___x_255_ = lean_unsigned_to_nat(0u);
v___x_256_ = lean_string_utf8_byte_size(v_str_254_);
v_decide_257_ = lean_nat_dec_eq(v___x_255_, v___x_256_);
if (v_decide_257_ == 0)
{
uint32_t v___x_258_; 
v___x_258_ = lean_string_utf8_get_fast(v_str_254_, v___x_255_);
v___y_250_ = v___x_258_;
goto v___jp_249_;
}
else
{
uint32_t v___x_259_; 
v___x_259_ = 65;
v___y_250_ = v___x_259_;
goto v___jp_249_;
}
}
else
{
lean_dec(v_name_248_);
return v_env_246_;
}
v___jp_249_:
{
uint32_t v___x_251_; uint8_t v___x_252_; 
v___x_251_ = 95;
v___x_252_ = lean_uint32_dec_eq(v___y_250_, v___x_251_);
if (v___x_252_ == 0)
{
lean_object* v___x_253_; 
v___x_253_ = l___private_Lean_AddDecl_0__Lean_registerNamePrefixes_go(v_env_246_, v_name_248_);
return v___x_253_;
}
else
{
lean_dec(v_name_248_);
return v_env_246_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4__spec__0(lean_object* v_name_260_, lean_object* v_decl_261_, lean_object* v_ref_262_){
_start:
{
lean_object* v_defValue_264_; lean_object* v_descr_265_; lean_object* v_deprecation_x3f_266_; lean_object* v___x_267_; uint8_t v___x_268_; lean_object* v___x_269_; lean_object* v___x_270_; 
v_defValue_264_ = lean_ctor_get(v_decl_261_, 0);
v_descr_265_ = lean_ctor_get(v_decl_261_, 1);
v_deprecation_x3f_266_ = lean_ctor_get(v_decl_261_, 2);
v___x_267_ = lean_alloc_ctor(1, 0, 1);
v___x_268_ = lean_unbox(v_defValue_264_);
lean_ctor_set_uint8(v___x_267_, 0, v___x_268_);
lean_inc(v_deprecation_x3f_266_);
lean_inc_ref(v_descr_265_);
lean_inc_n(v_name_260_, 2);
v___x_269_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_269_, 0, v_name_260_);
lean_ctor_set(v___x_269_, 1, v_ref_262_);
lean_ctor_set(v___x_269_, 2, v___x_267_);
lean_ctor_set(v___x_269_, 3, v_descr_265_);
lean_ctor_set(v___x_269_, 4, v_deprecation_x3f_266_);
v___x_270_ = lean_register_option(v_name_260_, v___x_269_);
if (lean_ptr_tag(v___x_270_) == 0)
{
lean_object* v___x_271_; uint8_t v_tag_272_; 
lean_dec_ref_known(v___x_270_, 1);
lean_inc(v_defValue_264_);
v___x_271_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_271_, 0, v_name_260_);
lean_ctor_set(v___x_271_, 1, v_defValue_264_);
v_tag_272_ = 0;
struct lean_results_1 _res = {v___x_271_, v_tag_272_};
return _res;
}
else
{
lean_object* v_a_273_; uint8_t v_tag_274_; 
lean_dec(v_name_260_);
v_a_273_ = lean_ctor_get(v___x_270_, 0);
lean_inc(v_a_273_);
lean_dec_ref_known(v___x_270_, 1);
v_tag_274_ = 1;
struct lean_results_1 _res = {v_a_273_, v_tag_274_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_275_, lean_object* v_decl_276_, lean_object* v_ref_277_, lean_object* v_a_278_){
_start:
{
lean_object* v_res_279_; 
{
struct lean_results_1 _res = l_Lean_Option_register___at___00__private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4__spec__0(v_name_275_, v_decl_276_, v_ref_277_);
v_res_279_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_279_, 0, _res.v0);
}
lean_dec_ref(v_decl_276_);
return v_res_279_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_297_; lean_object* v___x_298_; lean_object* v___x_299_; 
v___x_297_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_initFn___closed__2_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4_));
v___x_298_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_initFn___closed__4_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4_));
v___x_299_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_initFn___closed__6_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4__spec__0(v___x_297_, v___x_298_, v___x_299_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4____boxed(lean_object* v_a_302_){
_start:
{
lean_object* v_res_303_; 
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4_();
v_res_303_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_303_, 0, _res.v0);
}
return v_res_303_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_warnIfUsesSorry_spec__0(lean_object* v_msgData_304_, lean_object* v___y_305_, lean_object* v___y_306_, lean_object* v___y_307_, lean_object* v___y_308_){
_start:
{
lean_object* v___x_310_; lean_object* v_env_311_; uint8_t v___x_312_; lean_object* v_env_313_; lean_object* v___x_314_; lean_object* v_toCold_315_; lean_object* v_mctx_316_; lean_object* v_lctx_317_; lean_object* v_options_318_; lean_object* v___x_319_; lean_object* v___x_320_; uint8_t v_tag_321_; 
v___x_310_ = lean_st_ref_get(v___y_308_);
v_env_311_ = lean_ctor_get(v___x_310_, 0);
lean_inc_ref(v_env_311_);
lean_dec(v___x_310_);
v___x_312_ = 0;
v_env_313_ = l_Lean_Environment_setRecordingDeps(v_env_311_, v___x_312_);
v___x_314_ = lean_st_ref_get(v___y_306_);
v_toCold_315_ = lean_ctor_get(v___y_307_, 0);
v_mctx_316_ = lean_ctor_get(v___x_314_, 0);
lean_inc_ref(v_mctx_316_);
lean_dec(v___x_314_);
v_lctx_317_ = lean_ctor_get(v___y_305_, 2);
v_options_318_ = lean_ctor_get(v_toCold_315_, 2);
lean_inc_ref(v_options_318_);
lean_inc_ref(v_lctx_317_);
v___x_319_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_319_, 0, v_env_313_);
lean_ctor_set(v___x_319_, 1, v_mctx_316_);
lean_ctor_set(v___x_319_, 2, v_lctx_317_);
lean_ctor_set(v___x_319_, 3, v_options_318_);
v___x_320_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_320_, 0, v___x_319_);
lean_ctor_set(v___x_320_, 1, v_msgData_304_);
v_tag_321_ = 0;
struct lean_results_1 _res = {v___x_320_, v_tag_321_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_warnIfUsesSorry_spec__0___boxed(lean_object* v_msgData_322_, lean_object* v___y_323_, lean_object* v___y_324_, lean_object* v___y_325_, lean_object* v___y_326_, lean_object* v___y_327_){
_start:
{
lean_object* v_res_328_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_warnIfUsesSorry_spec__0(v_msgData_322_, v___y_323_, v___y_324_, v___y_325_, v___y_326_);
v_res_328_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_328_, 0, _res.v0);
}
lean_dec(v___y_326_);
lean_dec_ref(v___y_325_);
lean_dec(v___y_324_);
lean_dec_ref(v___y_323_);
return v_res_328_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_329_; lean_object* v___x_330_; 
v___x_329_ = lean_obj_once(&l_Lean_snapshotEnvLinterOptions___closed__0, &l_Lean_snapshotEnvLinterOptions___closed__0_once, _init_l_Lean_snapshotEnvLinterOptions___closed__0);
v___x_330_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_330_, 0, v___x_329_);
return v___x_330_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___redArg(){
_start:
{
lean_object* v___x_332_; 
v___x_332_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___redArg___closed__0);
return v___x_332_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___redArg___boxed(lean_object* v___dummy_333_){
_start:
{
lean_object* v_res_334_; 
v_res_334_ = l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___redArg();
return v_res_334_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___closed__0(void){
_start:
{
lean_object* v___x_335_; 
v___x_335_ = l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___redArg();
return v___x_335_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2(lean_object* v_00_u03b2_336_){
_start:
{
lean_object* v___x_337_; 
v___x_337_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___closed__0);
return v___x_337_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_warnIfUsesSorry___lam__0(lean_object* v_s_338_, lean_object* v___y_339_, lean_object* v___y_340_, lean_object* v___y_341_, lean_object* v___y_342_, lean_object* v___y_343_){
_start:
{
lean_object* v___x_345_; lean_object* v___y_346_; uint8_t v___y_347_; lean_object* v___x_348_; lean_object* v___x_349_; uint8_t v___x_350_; lean_object* v___x_351_; lean_object* v___x_352_; lean_object* v___x_353_; lean_object* v___x_354_; uint8_t v_tag_355_; 
lean_inc_ref(v_s_338_);
v___x_345_ = l_Lean_MessageData_ofExpr(v_s_338_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_warnIfUsesSorry_spec__0(v___x_345_, v___y_340_, v___y_341_, v___y_342_, v___y_343_);
v___y_346_ = _res.v0;
v___y_347_ = _res.v1;
}
v___x_348_ = lean_st_ref_take(v___y_339_);
v___x_349_ = lean_box(0);
v___x_350_ = l_Lean_Expr_isSyntheticSorry(v_s_338_);
lean_dec_ref(v_s_338_);
v___x_351_ = lean_box(v___x_350_);
v___x_352_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_352_, 0, v___x_351_);
lean_ctor_set(v___x_352_, 1, v___y_346_);
v___x_353_ = lean_array_push(v___x_348_, v___x_352_);
v___x_354_ = lean_st_ref_put(v___y_339_, v___x_353_);
v_tag_355_ = 0;
struct lean_results_1 _res = {v___x_349_, v_tag_355_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_warnIfUsesSorry___lam__0___boxed(lean_object* v_s_356_, lean_object* v___y_357_, lean_object* v___y_358_, lean_object* v___y_359_, lean_object* v___y_360_, lean_object* v___y_361_, lean_object* v___y_362_){
_start:
{
lean_object* v_res_363_; 
{
struct lean_results_1 _res = l_Lean_warnIfUsesSorry___lam__0(v_s_356_, v___y_357_, v___y_358_, v___y_359_, v___y_360_, v___y_361_);
v_res_363_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_363_, 0, _res.v0);
}
lean_dec(v___y_361_);
lean_dec_ref(v___y_360_);
lean_dec(v___y_359_);
lean_dec_ref(v___y_358_);
lean_dec(v___y_357_);
return v_res_363_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_364_; lean_object* v___x_365_; 
v___x_364_ = lean_obj_once(&l_Lean_snapshotEnvLinterOptions___closed__0, &l_Lean_snapshotEnvLinterOptions___closed__0_once, _init_l_Lean_snapshotEnvLinterOptions___closed__0);
v___x_365_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_365_, 0, v___x_364_);
return v___x_365_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1_spec__1___redArg(){
_start:
{
lean_object* v___x_367_; 
v___x_367_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1_spec__1___redArg___closed__0);
return v___x_367_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1_spec__1___redArg___boxed(lean_object* v___dummy_368_){
_start:
{
lean_object* v_res_369_; 
v_res_369_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1_spec__1___redArg();
return v_res_369_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__0(void){
_start:
{
lean_object* v___x_370_; lean_object* v___x_371_; 
v___x_370_ = lean_obj_once(&l_Lean_snapshotEnvLinterOptions___closed__0, &l_Lean_snapshotEnvLinterOptions___closed__0_once, _init_l_Lean_snapshotEnvLinterOptions___closed__0);
v___x_371_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_371_, 0, v___x_370_);
return v___x_371_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__1(void){
_start:
{
lean_object* v___x_372_; lean_object* v___x_373_; lean_object* v___x_374_; 
v___x_372_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__0);
v___x_373_ = lean_unsigned_to_nat(0u);
v___x_374_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_374_, 0, v___x_373_);
lean_ctor_set(v___x_374_, 1, v___x_373_);
lean_ctor_set(v___x_374_, 2, v___x_373_);
lean_ctor_set(v___x_374_, 3, v___x_373_);
lean_ctor_set(v___x_374_, 4, v___x_372_);
lean_ctor_set(v___x_374_, 5, v___x_372_);
lean_ctor_set(v___x_374_, 6, v___x_372_);
lean_ctor_set(v___x_374_, 7, v___x_372_);
lean_ctor_set(v___x_374_, 8, v___x_372_);
lean_ctor_set(v___x_374_, 9, v___x_372_);
lean_ctor_set(v___x_374_, 10, v___x_372_);
return v___x_374_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__2(void){
_start:
{
lean_object* v___x_375_; lean_object* v___x_376_; lean_object* v___x_377_; 
v___x_375_ = lean_unsigned_to_nat(32u);
v___x_376_ = lean_mk_empty_array_with_capacity(v___x_375_);
v___x_377_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_377_, 0, v___x_376_);
return v___x_377_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__3(void){
_start:
{
size_t v___x_378_; lean_object* v___x_379_; lean_object* v___x_380_; lean_object* v___x_381_; lean_object* v___x_382_; lean_object* v___x_383_; 
v___x_378_ = ((size_t)5ULL);
v___x_379_ = lean_unsigned_to_nat(0u);
v___x_380_ = lean_unsigned_to_nat(32u);
v___x_381_ = lean_mk_empty_array_with_capacity(v___x_380_);
v___x_382_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__2);
v___x_383_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_383_, 0, v___x_382_);
lean_ctor_set(v___x_383_, 1, v___x_381_);
lean_ctor_set(v___x_383_, 2, v___x_379_);
lean_ctor_set(v___x_383_, 3, v___x_379_);
lean_ctor_set_usize(v___x_383_, 4, v___x_378_);
return v___x_383_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__4(void){
_start:
{
lean_object* v___x_384_; lean_object* v___x_385_; lean_object* v___x_386_; lean_object* v___x_387_; 
v___x_384_ = lean_box(1);
v___x_385_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__3);
v___x_386_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__0);
v___x_387_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_387_, 0, v___x_386_);
lean_ctor_set(v___x_387_, 1, v___x_385_);
lean_ctor_set(v___x_387_, 2, v___x_384_);
return v___x_387_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15(lean_object* v_msgData_388_, lean_object* v___y_389_, lean_object* v___y_390_){
_start:
{
lean_object* v___x_392_; lean_object* v_toCold_393_; lean_object* v_env_394_; lean_object* v_options_395_; uint8_t v___x_396_; lean_object* v_env_397_; lean_object* v___x_398_; lean_object* v___x_399_; lean_object* v___x_400_; lean_object* v___x_401_; uint8_t v_tag_402_; 
v___x_392_ = lean_st_ref_get(v___y_390_);
v_toCold_393_ = lean_ctor_get(v___y_389_, 0);
v_env_394_ = lean_ctor_get(v___x_392_, 0);
lean_inc_ref(v_env_394_);
lean_dec(v___x_392_);
v_options_395_ = lean_ctor_get(v_toCold_393_, 2);
v___x_396_ = 0;
v_env_397_ = l_Lean_Environment_setRecordingDeps(v_env_394_, v___x_396_);
v___x_398_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__1);
v___x_399_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__4);
lean_inc_ref(v_options_395_);
v___x_400_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_400_, 0, v_env_397_);
lean_ctor_set(v___x_400_, 1, v___x_398_);
lean_ctor_set(v___x_400_, 2, v___x_399_);
lean_ctor_set(v___x_400_, 3, v_options_395_);
v___x_401_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_401_, 0, v___x_400_);
lean_ctor_set(v___x_401_, 1, v_msgData_388_);
v_tag_402_ = 0;
struct lean_results_1 _res = {v___x_401_, v_tag_402_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___boxed(lean_object* v_msgData_403_, lean_object* v___y_404_, lean_object* v___y_405_, lean_object* v___y_406_){
_start:
{
lean_object* v_res_407_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15(v_msgData_403_, v___y_404_, v___y_405_);
v_res_407_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_407_, 0, _res.v0);
}
lean_dec(v___y_405_);
lean_dec_ref(v___y_404_);
return v_res_407_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0(uint8_t v_suppressElabErrors_416_, lean_object* v_x_417_){
_start:
{
if (lean_obj_tag(v_x_417_) == 1)
{
lean_object* v_pre_418_; 
v_pre_418_ = lean_ctor_get(v_x_417_, 0);
switch(lean_obj_tag(v_pre_418_))
{
case 1:
{
lean_object* v_pre_419_; 
v_pre_419_ = lean_ctor_get(v_pre_418_, 0);
switch(lean_obj_tag(v_pre_419_))
{
case 0:
{
lean_object* v_str_420_; lean_object* v_str_421_; lean_object* v___x_422_; uint8_t v___x_423_; 
v_str_420_ = lean_ctor_get(v_x_417_, 1);
v_str_421_ = lean_ctor_get(v_pre_418_, 1);
v___x_422_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0___closed__0));
v___x_423_ = lean_string_dec_eq(v_str_421_, v___x_422_);
if (v___x_423_ == 0)
{
lean_object* v___x_424_; uint8_t v___x_425_; 
v___x_424_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0___closed__1));
v___x_425_ = lean_string_dec_eq(v_str_421_, v___x_424_);
if (v___x_425_ == 0)
{
return v___x_425_;
}
else
{
lean_object* v___x_426_; uint8_t v___x_427_; 
v___x_426_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0___closed__2));
v___x_427_ = lean_string_dec_eq(v_str_420_, v___x_426_);
if (v___x_427_ == 0)
{
return v___x_427_;
}
else
{
return v_suppressElabErrors_416_;
}
}
}
else
{
lean_object* v___x_428_; uint8_t v___x_429_; 
v___x_428_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0___closed__3));
v___x_429_ = lean_string_dec_eq(v_str_420_, v___x_428_);
if (v___x_429_ == 0)
{
return v___x_429_;
}
else
{
return v_suppressElabErrors_416_;
}
}
}
case 1:
{
lean_object* v_pre_430_; 
v_pre_430_ = lean_ctor_get(v_pre_419_, 0);
if (lean_obj_tag(v_pre_430_) == 0)
{
lean_object* v_str_431_; lean_object* v_str_432_; lean_object* v_str_433_; lean_object* v___x_434_; uint8_t v___x_435_; 
v_str_431_ = lean_ctor_get(v_x_417_, 1);
v_str_432_ = lean_ctor_get(v_pre_418_, 1);
v_str_433_ = lean_ctor_get(v_pre_419_, 1);
v___x_434_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0___closed__4));
v___x_435_ = lean_string_dec_eq(v_str_433_, v___x_434_);
if (v___x_435_ == 0)
{
return v___x_435_;
}
else
{
lean_object* v___x_436_; uint8_t v___x_437_; 
v___x_436_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0___closed__5));
v___x_437_ = lean_string_dec_eq(v_str_432_, v___x_436_);
if (v___x_437_ == 0)
{
return v___x_437_;
}
else
{
lean_object* v___x_438_; uint8_t v___x_439_; 
v___x_438_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0___closed__6));
v___x_439_ = lean_string_dec_eq(v_str_431_, v___x_438_);
if (v___x_439_ == 0)
{
return v___x_439_;
}
else
{
return v_suppressElabErrors_416_;
}
}
}
}
else
{
uint8_t v___x_440_; 
v___x_440_ = 0;
return v___x_440_;
}
}
default: 
{
uint8_t v___x_441_; 
v___x_441_ = 0;
return v___x_441_;
}
}
}
case 0:
{
lean_object* v_str_442_; lean_object* v___x_443_; uint8_t v___x_444_; 
v_str_442_ = lean_ctor_get(v_x_417_, 1);
v___x_443_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0___closed__7));
v___x_444_ = lean_string_dec_eq(v_str_442_, v___x_443_);
if (v___x_444_ == 0)
{
return v___x_444_;
}
else
{
return v_suppressElabErrors_416_;
}
}
default: 
{
uint8_t v___x_445_; 
v___x_445_ = 0;
return v___x_445_;
}
}
}
else
{
uint8_t v___x_446_; 
v___x_446_ = 0;
return v___x_446_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0___boxed(lean_object* v_suppressElabErrors_447_, lean_object* v_x_448_){
_start:
{
uint8_t v_suppressElabErrors_boxed_449_; uint8_t v_res_450_; lean_object* v_r_451_; 
v_suppressElabErrors_boxed_449_ = lean_unbox(v_suppressElabErrors_447_);
v_res_450_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0(v_suppressElabErrors_boxed_449_, v_x_448_);
lean_dec(v_x_448_);
v_r_451_ = lean_box(v_res_450_);
return v_r_451_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12(lean_object* v_ref_453_, lean_object* v_msgData_454_, uint8_t v_severity_455_, uint8_t v_isSilent_456_, lean_object* v___y_457_, lean_object* v___y_458_){
_start:
{
uint8_t v___y_461_; lean_object* v___y_462_; lean_object* v___y_463_; lean_object* v___y_464_; lean_object* v___y_465_; uint8_t v___y_466_; lean_object* v___y_467_; lean_object* v_toCold_468_; lean_object* v___y_469_; lean_object* v___y_498_; lean_object* v___y_499_; uint8_t v___y_500_; uint8_t v___y_501_; lean_object* v___y_502_; uint8_t v___y_503_; lean_object* v___y_504_; lean_object* v___y_505_; lean_object* v___y_519_; lean_object* v___y_520_; uint8_t v___y_521_; uint8_t v___y_522_; uint8_t v___y_523_; lean_object* v___y_524_; lean_object* v___y_525_; uint8_t v___y_529_; uint8_t v___y_530_; uint8_t v___x_540_; uint8_t v___y_542_; uint8_t v___x_548_; 
v___x_540_ = 2;
v___x_548_ = l_Lean_instBEqMessageSeverity_beq(v_severity_455_, v___x_540_);
if (v___x_548_ == 0)
{
v___y_542_ = v___x_548_;
goto v___jp_541_;
}
else
{
uint8_t v___x_549_; 
lean_inc_ref(v_msgData_454_);
v___x_549_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_454_);
if (v___x_549_ == 0)
{
v___y_542_ = v___x_549_;
goto v___jp_541_;
}
else
{
lean_object* v___x_550_; uint8_t v_tag_551_; 
lean_dec_ref(v_msgData_454_);
v___x_550_ = lean_box(0);
v_tag_551_ = 0;
struct lean_results_1 _res = {v___x_550_, v_tag_551_};
return _res;
}
}
v___jp_460_:
{
lean_object* v_currNamespace_470_; lean_object* v_openDecls_471_; lean_object* v___x_472_; lean_object* v___x_473_; lean_object* v___x_474_; lean_object* v___x_475_; lean_object* v_env_476_; lean_object* v_nextMacroScope_477_; lean_object* v_ngen_478_; lean_object* v_auxDeclNGen_479_; lean_object* v_traceState_480_; lean_object* v_cache_481_; lean_object* v_recordedDeps_482_; lean_object* v_messages_483_; lean_object* v_infoState_484_; lean_object* v_snapshotTasks_485_; lean_object* v___x_487_; uint8_t v_isShared_488_; uint8_t v_isSharedCheck_496_; 
v_currNamespace_470_ = lean_ctor_get(v_toCold_468_, 4);
v_openDecls_471_ = lean_ctor_get(v_toCold_468_, 5);
lean_inc(v_openDecls_471_);
lean_inc(v_currNamespace_470_);
v___x_472_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_472_, 0, v_currNamespace_470_);
lean_ctor_set(v___x_472_, 1, v_openDecls_471_);
v___x_473_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_473_, 0, v___x_472_);
lean_ctor_set(v___x_473_, 1, v___y_463_);
lean_inc_ref(v___y_464_);
lean_inc_ref(v___y_467_);
v___x_474_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_474_, 0, v___y_467_);
lean_ctor_set(v___x_474_, 1, v___y_465_);
lean_ctor_set(v___x_474_, 2, v___y_462_);
lean_ctor_set(v___x_474_, 3, v___y_464_);
lean_ctor_set(v___x_474_, 4, v___x_473_);
lean_ctor_set_uint8(v___x_474_, sizeof(void*)*5, v___y_466_);
lean_ctor_set_uint8(v___x_474_, sizeof(void*)*5 + 1, v___y_461_);
lean_ctor_set_uint8(v___x_474_, sizeof(void*)*5 + 2, v_isSilent_456_);
v___x_475_ = lean_st_ref_take(v___y_469_);
v_env_476_ = lean_ctor_get(v___x_475_, 0);
v_nextMacroScope_477_ = lean_ctor_get(v___x_475_, 1);
v_ngen_478_ = lean_ctor_get(v___x_475_, 2);
v_auxDeclNGen_479_ = lean_ctor_get(v___x_475_, 3);
v_traceState_480_ = lean_ctor_get(v___x_475_, 4);
v_cache_481_ = lean_ctor_get(v___x_475_, 5);
v_recordedDeps_482_ = lean_ctor_get(v___x_475_, 6);
v_messages_483_ = lean_ctor_get(v___x_475_, 7);
v_infoState_484_ = lean_ctor_get(v___x_475_, 8);
v_snapshotTasks_485_ = lean_ctor_get(v___x_475_, 9);
v_isSharedCheck_496_ = !lean_is_exclusive(v___x_475_);
if (v_isSharedCheck_496_ == 0)
{
v___x_487_ = v___x_475_;
v_isShared_488_ = v_isSharedCheck_496_;
goto v_resetjp_486_;
}
else
{
lean_inc(v_snapshotTasks_485_);
lean_inc(v_infoState_484_);
lean_inc(v_messages_483_);
lean_inc(v_recordedDeps_482_);
lean_inc(v_cache_481_);
lean_inc(v_traceState_480_);
lean_inc(v_auxDeclNGen_479_);
lean_inc(v_ngen_478_);
lean_inc(v_nextMacroScope_477_);
lean_inc(v_env_476_);
lean_dec(v___x_475_);
v___x_487_ = lean_box(0);
v_isShared_488_ = v_isSharedCheck_496_;
goto v_resetjp_486_;
}
v_resetjp_486_:
{
lean_object* v___x_489_; lean_object* v___x_490_; lean_object* v___x_492_; 
v___x_489_ = lean_box(0);
v___x_490_ = l_Lean_MessageLog_add(v___x_474_, v_messages_483_);
if (v_isShared_488_ == 0)
{
lean_ctor_set(v___x_487_, 7, v___x_490_);
v___x_492_ = v___x_487_;
goto v_reusejp_491_;
}
else
{
lean_object* v_reuseFailAlloc_495_; 
v_reuseFailAlloc_495_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_495_, 0, v_env_476_);
lean_ctor_set(v_reuseFailAlloc_495_, 1, v_nextMacroScope_477_);
lean_ctor_set(v_reuseFailAlloc_495_, 2, v_ngen_478_);
lean_ctor_set(v_reuseFailAlloc_495_, 3, v_auxDeclNGen_479_);
lean_ctor_set(v_reuseFailAlloc_495_, 4, v_traceState_480_);
lean_ctor_set(v_reuseFailAlloc_495_, 5, v_cache_481_);
lean_ctor_set(v_reuseFailAlloc_495_, 6, v_recordedDeps_482_);
lean_ctor_set(v_reuseFailAlloc_495_, 7, v___x_490_);
lean_ctor_set(v_reuseFailAlloc_495_, 8, v_infoState_484_);
lean_ctor_set(v_reuseFailAlloc_495_, 9, v_snapshotTasks_485_);
v___x_492_ = v_reuseFailAlloc_495_;
goto v_reusejp_491_;
}
v_reusejp_491_:
{
lean_object* v___x_493_; uint8_t v_tag_494_; 
v___x_493_ = lean_st_ref_put(v___y_469_, v___x_492_);
v_tag_494_ = 0;
struct lean_results_1 _res = {v___x_489_, v_tag_494_};
return _res;
}
}
}
v___jp_497_:
{
lean_object* v_fileName_506_; lean_object* v_fileMap_507_; lean_object* v___x_508_; lean_object* v___y_509_; uint8_t v___y_510_; lean_object* v___x_511_; lean_object* v___x_512_; lean_object* v___x_513_; lean_object* v___x_514_; 
v_fileName_506_ = lean_ctor_get(v___y_502_, 0);
v_fileMap_507_ = lean_ctor_get(v___y_502_, 1);
v___x_508_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_454_);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15(v___x_508_, v___y_457_, v___y_458_);
v___y_509_ = _res.v0;
v___y_510_ = _res.v1;
}
lean_inc_ref_n(v_fileMap_507_, 2);
v___x_511_ = l_Lean_FileMap_toPosition(v_fileMap_507_, v___y_504_);
lean_dec(v___y_504_);
v___x_512_ = l_Lean_FileMap_toPosition(v_fileMap_507_, v___y_505_);
lean_dec(v___y_505_);
v___x_513_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_513_, 0, v___x_512_);
v___x_514_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___closed__0));
if (v___y_503_ == 0)
{
lean_dec_ref(v___y_498_);
v___y_461_ = v___y_500_;
v___y_462_ = v___x_513_;
v___y_463_ = v___y_509_;
v___y_464_ = v___x_514_;
v___y_465_ = v___x_511_;
v___y_466_ = v___y_501_;
v___y_467_ = v_fileName_506_;
v_toCold_468_ = v___y_499_;
v___y_469_ = v___y_458_;
goto v___jp_460_;
}
else
{
uint8_t v___x_515_; 
lean_inc(v___y_509_);
v___x_515_ = l_Lean_MessageData_hasTag(v___y_498_, v___y_509_);
if (v___x_515_ == 0)
{
lean_object* v___x_516_; uint8_t v_tag_517_; 
lean_dec_ref_known(v___x_513_, 1);
lean_dec_ref(v___x_511_);
lean_dec(v___y_509_);
v___x_516_ = lean_box(0);
v_tag_517_ = 0;
struct lean_results_1 _res = {v___x_516_, v_tag_517_};
return _res;
}
else
{
v___y_461_ = v___y_500_;
v___y_462_ = v___x_513_;
v___y_463_ = v___y_509_;
v___y_464_ = v___x_514_;
v___y_465_ = v___x_511_;
v___y_466_ = v___y_501_;
v___y_467_ = v_fileName_506_;
v_toCold_468_ = v___y_499_;
v___y_469_ = v___y_458_;
goto v___jp_460_;
}
}
}
v___jp_518_:
{
lean_object* v___x_526_; 
v___x_526_ = l_Lean_Syntax_getTailPos_x3f(v___y_524_, v___y_523_);
lean_dec(v___y_524_);
if (!lean_is_scalar(v___x_526_))
{
lean_object* v_val_527_; 
v_val_527_ = lean_ctor_get(v___x_526_, 0);
lean_inc(v_val_527_);
lean_dec_ref_known(v___x_526_, 1);
v___y_498_ = v___y_519_;
v___y_499_ = v___y_520_;
v___y_500_ = v___y_522_;
v___y_501_ = v___y_523_;
v___y_502_ = v___y_520_;
v___y_503_ = v___y_521_;
v___y_504_ = v___y_525_;
v___y_505_ = v_val_527_;
goto v___jp_497_;
}
else
{
lean_inc(v___y_525_);
v___y_498_ = v___y_519_;
v___y_499_ = v___y_520_;
v___y_500_ = v___y_522_;
v___y_501_ = v___y_523_;
v___y_502_ = v___y_520_;
v___y_503_ = v___y_521_;
v___y_504_ = v___y_525_;
v___y_505_ = v___y_525_;
goto v___jp_497_;
}
}
v___jp_528_:
{
lean_object* v_toCold_531_; lean_object* v_ref_532_; uint8_t v_suppressElabErrors_533_; lean_object* v___x_534_; lean_object* v___f_535_; lean_object* v_ref_536_; lean_object* v___x_537_; 
v_toCold_531_ = lean_ctor_get(v___y_457_, 0);
v_ref_532_ = lean_ctor_get(v___y_457_, 2);
v_suppressElabErrors_533_ = lean_ctor_get_uint8(v___y_457_, sizeof(void*)*3 + 2);
v___x_534_ = lean_box(v_suppressElabErrors_533_);
v___f_535_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0___boxed), 2, 1);
lean_closure_set(v___f_535_, 0, v___x_534_);
v_ref_536_ = l_Lean_replaceRef(v_ref_453_, v_ref_532_);
v___x_537_ = l_Lean_Syntax_getPos_x3f(v_ref_536_, v___y_529_);
if (!lean_is_scalar(v___x_537_))
{
lean_object* v_val_539_; 
v_val_539_ = lean_ctor_get(v___x_537_, 0);
lean_inc(v_val_539_);
lean_dec_ref_known(v___x_537_, 1);
v___y_519_ = v___f_535_;
v___y_520_ = v_toCold_531_;
v___y_521_ = v_suppressElabErrors_533_;
v___y_522_ = v___y_530_;
v___y_523_ = v___y_529_;
v___y_524_ = v_ref_536_;
v___y_525_ = v_val_539_;
goto v___jp_518_;
}
else
{
lean_object* v___x_538_; 
v___x_538_ = lean_unsigned_to_nat(0u);
v___y_519_ = v___f_535_;
v___y_520_ = v_toCold_531_;
v___y_521_ = v_suppressElabErrors_533_;
v___y_522_ = v___y_530_;
v___y_523_ = v___y_529_;
v___y_524_ = v_ref_536_;
v___y_525_ = v___x_538_;
goto v___jp_518_;
}
}
v___jp_541_:
{
uint8_t v___x_543_; uint8_t v___x_544_; 
v___x_543_ = 1;
v___x_544_ = l_Lean_instBEqMessageSeverity_beq(v_severity_455_, v___x_543_);
if (v___x_544_ == 0)
{
v___y_529_ = v___y_542_;
v___y_530_ = v_severity_455_;
goto v___jp_528_;
}
else
{
lean_object* v___x_545_; lean_object* v___x_546_; uint8_t v___x_547_; 
v___x_545_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_457_);
v___x_546_ = l_Lean_warningAsError;
v___x_547_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v___x_545_, v___x_546_);
lean_dec_ref(v___x_545_);
if (v___x_547_ == 0)
{
v___y_529_ = v___y_542_;
v___y_530_ = v_severity_455_;
goto v___jp_528_;
}
else
{
v___y_529_ = v___y_542_;
v___y_530_ = v___x_540_;
goto v___jp_528_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___boxed(lean_object* v_ref_552_, lean_object* v_msgData_553_, lean_object* v_severity_554_, lean_object* v_isSilent_555_, lean_object* v___y_556_, lean_object* v___y_557_, lean_object* v___y_558_){
_start:
{
uint8_t v_severity_boxed_559_; uint8_t v_isSilent_boxed_560_; lean_object* v_res_561_; 
v_severity_boxed_559_ = lean_unbox(v_severity_554_);
v_isSilent_boxed_560_ = lean_unbox(v_isSilent_555_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12(v_ref_552_, v_msgData_553_, v_severity_boxed_559_, v_isSilent_boxed_560_, v___y_556_, v___y_557_);
v_res_561_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_561_, 0, _res.v0);
}
lean_dec(v___y_557_);
lean_dec_ref(v___y_556_);
lean_dec(v_ref_552_);
return v_res_561_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7(lean_object* v_msgData_562_, uint8_t v_severity_563_, uint8_t v_isSilent_564_, lean_object* v___y_565_, lean_object* v___y_566_){
_start:
{
lean_object* v_ref_568_; 
v_ref_568_ = lean_ctor_get(v___y_565_, 2);
return l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12(v_ref_568_, v_msgData_562_, v_severity_563_, v_isSilent_564_, v___y_565_, v___y_566_);
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7___boxed(lean_object* v_msgData_571_, lean_object* v_severity_572_, lean_object* v_isSilent_573_, lean_object* v___y_574_, lean_object* v___y_575_, lean_object* v___y_576_){
_start:
{
uint8_t v_severity_boxed_577_; uint8_t v_isSilent_boxed_578_; lean_object* v_res_579_; 
v_severity_boxed_577_ = lean_unbox(v_severity_572_);
v_isSilent_boxed_578_ = lean_unbox(v_isSilent_573_);
{
struct lean_results_1 _res = l_Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7(v_msgData_571_, v_severity_boxed_577_, v_isSilent_boxed_578_, v___y_574_, v___y_575_);
v_res_579_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_579_, 0, _res.v0);
}
lean_dec(v___y_575_);
lean_dec_ref(v___y_574_);
return v_res_579_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4(lean_object* v_msgData_580_, lean_object* v___y_581_, lean_object* v___y_582_){
_start:
{
uint8_t v___x_584_; uint8_t v___x_585_; 
v___x_584_ = 1;
v___x_585_ = 0;
return l_Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7(v_msgData_580_, v___x_584_, v___x_585_, v___y_581_, v___y_582_);
}
}
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4___boxed(lean_object* v_msgData_588_, lean_object* v___y_589_, lean_object* v___y_590_, lean_object* v___y_591_){
_start:
{
lean_object* v_res_592_; 
{
struct lean_results_1 _res = l_Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4(v_msgData_588_, v___y_589_, v___y_590_);
v_res_592_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_592_, 0, _res.v0);
}
lean_dec(v___y_590_);
lean_dec_ref(v___y_589_);
return v_res_592_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_warnIfUsesSorry_spec__5(lean_object* v_as_596_, size_t v_sz_597_, size_t v_i_598_, lean_object* v_b_599_){
_start:
{
uint8_t v___x_600_; 
v___x_600_ = lean_usize_dec_lt(v_i_598_, v_sz_597_);
if (v___x_600_ == 0)
{
lean_inc_ref(v_b_599_);
return v_b_599_;
}
else
{
lean_object* v_a_601_; lean_object* v_fst_602_; lean_object* v___x_603_; uint8_t v___x_604_; 
v_a_601_ = lean_array_uget_borrowed(v_as_596_, v_i_598_);
v_fst_602_ = lean_ctor_get(v_a_601_, 0);
v___x_603_ = lean_box(0);
v___x_604_ = lean_unbox(v_fst_602_);
if (v___x_604_ == 0)
{
lean_object* v___x_605_; size_t v___x_606_; size_t v___x_607_; 
v___x_605_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_warnIfUsesSorry_spec__5___closed__0));
v___x_606_ = ((size_t)1ULL);
v___x_607_ = lean_usize_add(v_i_598_, v___x_606_);
v_i_598_ = v___x_607_;
v_b_599_ = v___x_605_;
goto _start;
}
else
{
lean_object* v___x_609_; lean_object* v___x_610_; lean_object* v___x_611_; 
lean_inc(v_a_601_);
v___x_609_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_609_, 0, v_a_601_);
v___x_610_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_610_, 0, v___x_609_);
v___x_611_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_611_, 0, v___x_610_);
lean_ctor_set(v___x_611_, 1, v___x_603_);
return v___x_611_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_warnIfUsesSorry_spec__5___boxed(lean_object* v_as_612_, lean_object* v_sz_613_, lean_object* v_i_614_, lean_object* v_b_615_){
_start:
{
size_t v_sz_boxed_616_; size_t v_i_boxed_617_; lean_object* v_res_618_; 
v_sz_boxed_616_ = lean_unbox_usize(v_sz_613_);
lean_dec(v_sz_613_);
v_i_boxed_617_ = lean_unbox_usize(v_i_614_);
lean_dec(v_i_614_);
v_res_618_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_warnIfUsesSorry_spec__5(v_as_612_, v_sz_boxed_616_, v_i_boxed_617_, v_b_615_);
lean_dec_ref(v_b_615_);
lean_dec_ref(v_as_612_);
return v_res_618_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4___lam__0(lean_object* v_fn_619_, lean_object* v_e_620_, lean_object* v___y_621_, lean_object* v___y_622_, lean_object* v___y_623_, lean_object* v___y_624_, lean_object* v___y_625_){
_start:
{
lean_object* v___x_627_; 
v___x_627_ = l_Lean_Expr_getSorry_x3f(v_e_620_);
if (lean_obj_tag(v___x_627_) == 1)
{
lean_object* v_val_628_; lean_object* v___x_629_; 
v_val_628_ = lean_ctor_get(v___x_627_, 0);
lean_inc(v_val_628_);
lean_dec_ref_known(v___x_627_, 1);
lean_inc(v___y_625_);
lean_inc_ref(v___y_624_);
lean_inc(v___y_623_);
lean_inc_ref(v___y_622_);
lean_inc(v___y_621_);
v___x_629_ = lean_apply_7(v_fn_619_, v_val_628_, v___y_621_, v___y_622_, v___y_623_, v___y_624_, v___y_625_, lean_box(0));
if (lean_ptr_tag(v___x_629_) == 0)
{
uint8_t v___x_630_; uint8_t v_tag_631_; lean_object* v___x_632_; 
lean_dec_ref_known(v___x_629_, 1);
v___x_630_ = 0;
v_tag_631_ = 0;
v___x_632_ = lean_box(v___x_630_);
struct lean_results_1 _res = {v___x_632_, v_tag_631_};
return _res;
}
else
{
lean_object* v_a_633_; uint8_t v_tag_634_; 
v_a_633_ = lean_ctor_get(v___x_629_, 0);
lean_inc(v_a_633_);
lean_dec_ref_known(v___x_629_, 1);
v_tag_634_ = 1;
struct lean_results_1 _res = {v_a_633_, v_tag_634_};
return _res;
}
}
else
{
uint8_t v___x_635_; uint8_t v_tag_636_; lean_object* v___x_637_; 
lean_dec(v___x_627_);
lean_dec_ref(v_fn_619_);
v___x_635_ = 1;
v_tag_636_ = 0;
v___x_637_ = lean_box(v___x_635_);
struct lean_results_1 _res = {v___x_637_, v_tag_636_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4___lam__0___boxed(lean_object* v_fn_638_, lean_object* v_e_639_, lean_object* v___y_640_, lean_object* v___y_641_, lean_object* v___y_642_, lean_object* v___y_643_, lean_object* v___y_644_, lean_object* v___y_645_){
_start:
{
lean_object* v_res_646_; 
{
struct lean_results_1 _res = l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4___lam__0(v_fn_638_, v_e_639_, v___y_640_, v___y_641_, v___y_642_, v___y_643_, v___y_644_);
v_res_646_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_646_, 0, _res.v0);
}
lean_dec(v___y_644_);
lean_dec_ref(v___y_643_);
lean_dec(v___y_642_);
lean_dec_ref(v___y_641_);
lean_dec(v___y_640_);
lean_dec_ref(v_e_639_);
return v_res_646_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8___lam__0(lean_object* v_00_u03b1_647_, lean_object* v_x_648_, lean_object* v___y_649_, lean_object* v___y_650_, lean_object* v___y_651_, lean_object* v___y_652_, lean_object* v___y_653_){
_start:
{
lean_object* v___x_655_; uint8_t v_tag_656_; 
v___x_655_ = lean_apply_1(v_x_648_, lean_box(0));
v_tag_656_ = 0;
struct lean_results_1 _res = {v___x_655_, v_tag_656_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8___lam__0___boxed(lean_object* v_00_u03b1_657_, lean_object* v_x_658_, lean_object* v___y_659_, lean_object* v___y_660_, lean_object* v___y_661_, lean_object* v___y_662_, lean_object* v___y_663_, lean_object* v___y_664_){
_start:
{
lean_object* v_res_665_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8___lam__0(v_00_u03b1_657_, v_x_658_, v___y_659_, v___y_660_, v___y_661_, v___y_662_, v___y_663_);
v_res_665_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_665_, 0, _res.v0);
}
lean_dec(v___y_663_);
lean_dec_ref(v___y_662_);
lean_dec(v___y_661_);
lean_dec_ref(v___y_660_);
lean_dec(v___y_659_);
return v_res_665_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11_spec__17___redArg(lean_object* v_a_666_, lean_object* v_x_667_){
_start:
{
if (!lean_is_scalar(v_x_667_))
{
lean_object* v_key_669_; lean_object* v_value_670_; lean_object* v_tail_671_; uint8_t v___x_672_; 
v_key_669_ = lean_ctor_get(v_x_667_, 0);
v_value_670_ = lean_ctor_get(v_x_667_, 1);
v_tail_671_ = lean_ctor_get(v_x_667_, 2);
v___x_672_ = lean_expr_eqv(v_key_669_, v_a_666_);
if (v___x_672_ == 0)
{
v_x_667_ = v_tail_671_;
goto _start;
}
else
{
lean_object* v___x_674_; 
lean_inc(v_value_670_);
v___x_674_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_674_, 0, v_value_670_);
return v___x_674_;
}
}
else
{
lean_object* v___x_668_; 
v___x_668_ = lean_box(0);
return v___x_668_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11_spec__17___redArg___boxed(lean_object* v_a_675_, lean_object* v_x_676_){
_start:
{
lean_object* v_res_677_; 
v_res_677_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11_spec__17___redArg(v_a_675_, v_x_676_);
lean_dec(v_x_676_);
lean_dec_ref(v_a_675_);
return v_res_677_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11___redArg(lean_object* v_m_678_, lean_object* v_a_679_){
_start:
{
lean_object* v_buckets_680_; lean_object* v___x_681_; uint64_t v___x_682_; uint64_t v___x_683_; uint64_t v___x_684_; uint64_t v_fold_685_; uint64_t v___x_686_; uint64_t v___x_687_; uint64_t v___x_688_; size_t v___x_689_; size_t v___x_690_; size_t v___x_691_; size_t v___x_692_; size_t v___x_693_; lean_object* v___x_694_; lean_object* v___x_695_; 
v_buckets_680_ = lean_ctor_get(v_m_678_, 1);
v___x_681_ = lean_array_get_size(v_buckets_680_);
v___x_682_ = l_Lean_Expr_hash(v_a_679_);
v___x_683_ = 32ULL;
v___x_684_ = lean_uint64_shift_right(v___x_682_, v___x_683_);
v_fold_685_ = lean_uint64_xor(v___x_682_, v___x_684_);
v___x_686_ = 16ULL;
v___x_687_ = lean_uint64_shift_right(v_fold_685_, v___x_686_);
v___x_688_ = lean_uint64_xor(v_fold_685_, v___x_687_);
v___x_689_ = lean_uint64_to_usize(v___x_688_);
v___x_690_ = lean_usize_of_nat(v___x_681_);
v___x_691_ = ((size_t)1ULL);
v___x_692_ = lean_usize_sub(v___x_690_, v___x_691_);
v___x_693_ = lean_usize_land(v___x_689_, v___x_692_);
v___x_694_ = lean_array_uget_borrowed(v_buckets_680_, v___x_693_);
v___x_695_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11_spec__17___redArg(v_a_679_, v___x_694_);
return v___x_695_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11___redArg___boxed(lean_object* v_m_696_, lean_object* v_a_697_){
_start:
{
lean_object* v_res_698_; 
v_res_698_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11___redArg(v_m_696_, v_a_697_);
lean_dec_ref(v_a_697_);
lean_dec_ref(v_m_696_);
return v_res_698_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23_spec__25___redArg___lam__0(lean_object* v_k_699_, lean_object* v___y_700_, lean_object* v___y_701_, lean_object* v_b_702_, lean_object* v___y_703_, lean_object* v___y_704_, lean_object* v___y_705_, lean_object* v___y_706_){
_start:
{
lean_object* v___x_708_; 
lean_inc(v___y_706_);
lean_inc_ref(v___y_705_);
lean_inc(v___y_704_);
lean_inc_ref(v___y_703_);
lean_inc(v___y_701_);
lean_inc(v___y_700_);
v___x_708_ = lean_apply_8(v_k_699_, v_b_702_, v___y_700_, v___y_701_, v___y_703_, v___y_704_, v___y_705_, v___y_706_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_708_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_708_);
lean_dec_ref(v___x_708_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23_spec__25___redArg___lam__0___boxed(lean_object* v_k_709_, lean_object* v___y_710_, lean_object* v___y_711_, lean_object* v_b_712_, lean_object* v___y_713_, lean_object* v___y_714_, lean_object* v___y_715_, lean_object* v___y_716_, lean_object* v___y_717_){
_start:
{
lean_object* v_res_718_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23_spec__25___redArg___lam__0(v_k_709_, v___y_710_, v___y_711_, v_b_712_, v___y_713_, v___y_714_, v___y_715_, v___y_716_);
v_res_718_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_718_, 0, _res.v0);
}
lean_dec(v___y_716_);
lean_dec_ref(v___y_715_);
lean_dec(v___y_714_);
lean_dec_ref(v___y_713_);
lean_dec(v___y_711_);
lean_dec(v___y_710_);
return v_res_718_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23_spec__25___redArg(lean_object* v_name_719_, uint8_t v_bi_720_, lean_object* v_type_721_, lean_object* v_k_722_, uint8_t v_kind_723_, lean_object* v___y_724_, lean_object* v___y_725_, lean_object* v___y_726_, lean_object* v___y_727_, lean_object* v___y_728_, lean_object* v___y_729_){
_start:
{
lean_object* v___f_731_; lean_object* v___y_732_; uint8_t v___y_733_; 
lean_inc(v___y_725_);
lean_inc(v___y_724_);
v___f_731_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23_spec__25___redArg___lam__0___boxed), 9, 3);
lean_closure_set(v___f_731_, 0, v_k_722_);
lean_closure_set(v___f_731_, 1, v___y_724_);
lean_closure_set(v___f_731_, 2, v___y_725_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_719_, v_bi_720_, v_type_721_, v___f_731_, v_kind_723_, v___y_726_, v___y_727_, v___y_728_, v___y_729_);
v___y_732_ = _res.v0;
v___y_733_ = _res.v1;
}
if (v___y_733_ == 0)
{
struct lean_results_1 _res = {v___y_732_, v___y_733_};
return _res;
}
else
{
uint8_t v_tag_734_; 
v_tag_734_ = 1;
struct lean_results_1 _res = {v___y_732_, v_tag_734_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23_spec__25___redArg___boxed(lean_object* v_name_735_, lean_object* v_bi_736_, lean_object* v_type_737_, lean_object* v_k_738_, lean_object* v_kind_739_, lean_object* v___y_740_, lean_object* v___y_741_, lean_object* v___y_742_, lean_object* v___y_743_, lean_object* v___y_744_, lean_object* v___y_745_, lean_object* v___y_746_){
_start:
{
uint8_t v_bi_boxed_747_; uint8_t v_kind_boxed_748_; lean_object* v_res_749_; 
v_bi_boxed_747_ = lean_unbox(v_bi_736_);
v_kind_boxed_748_ = lean_unbox(v_kind_739_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23_spec__25___redArg(v_name_735_, v_bi_boxed_747_, v_type_737_, v_k_738_, v_kind_boxed_748_, v___y_740_, v___y_741_, v___y_742_, v___y_743_, v___y_744_, v___y_745_);
v_res_749_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_749_, 0, _res.v0);
}
lean_dec(v___y_745_);
lean_dec_ref(v___y_744_);
lean_dec(v___y_743_);
lean_dec_ref(v___y_742_);
lean_dec(v___y_741_);
lean_dec(v___y_740_);
return v_res_749_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27_spec__30___redArg(lean_object* v_name_750_, lean_object* v_type_751_, lean_object* v_val_752_, lean_object* v_k_753_, uint8_t v_nondep_754_, uint8_t v_kind_755_, lean_object* v___y_756_, lean_object* v___y_757_, lean_object* v___y_758_, lean_object* v___y_759_, lean_object* v___y_760_, lean_object* v___y_761_){
_start:
{
lean_object* v___f_763_; lean_object* v___y_764_; uint8_t v___y_765_; 
lean_inc(v___y_757_);
lean_inc(v___y_756_);
v___f_763_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23_spec__25___redArg___lam__0___boxed), 9, 3);
lean_closure_set(v___f_763_, 0, v_k_753_);
lean_closure_set(v___f_763_, 1, v___y_756_);
lean_closure_set(v___f_763_, 2, v___y_757_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_box(0), v_name_750_, v_type_751_, v_val_752_, v___f_763_, v_nondep_754_, v_kind_755_, v___y_758_, v___y_759_, v___y_760_, v___y_761_);
v___y_764_ = _res.v0;
v___y_765_ = _res.v1;
}
if (v___y_765_ == 0)
{
struct lean_results_1 _res = {v___y_764_, v___y_765_};
return _res;
}
else
{
uint8_t v_tag_766_; 
v_tag_766_ = 1;
struct lean_results_1 _res = {v___y_764_, v_tag_766_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27_spec__30___redArg___boxed(lean_object* v_name_767_, lean_object* v_type_768_, lean_object* v_val_769_, lean_object* v_k_770_, lean_object* v_nondep_771_, lean_object* v_kind_772_, lean_object* v___y_773_, lean_object* v___y_774_, lean_object* v___y_775_, lean_object* v___y_776_, lean_object* v___y_777_, lean_object* v___y_778_, lean_object* v___y_779_){
_start:
{
uint8_t v_nondep_boxed_780_; uint8_t v_kind_boxed_781_; lean_object* v_res_782_; 
v_nondep_boxed_780_ = lean_unbox(v_nondep_771_);
v_kind_boxed_781_ = lean_unbox(v_kind_772_);
{
struct lean_results_1 _res = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27_spec__30___redArg(v_name_767_, v_type_768_, v_val_769_, v_k_770_, v_nondep_boxed_780_, v_kind_boxed_781_, v___y_773_, v___y_774_, v___y_775_, v___y_776_, v___y_777_, v___y_778_);
v_res_782_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_782_, 0, _res.v0);
}
lean_dec(v___y_778_);
lean_dec_ref(v___y_777_);
lean_dec(v___y_776_);
lean_dec_ref(v___y_775_);
lean_dec(v___y_774_);
lean_dec(v___y_773_);
return v_res_782_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__21___redArg(lean_object* v_a_783_, lean_object* v_b_784_, lean_object* v_x_785_){
_start:
{
if (!lean_is_scalar(v_x_785_))
{
lean_object* v_key_786_; lean_object* v_value_787_; lean_object* v_tail_788_; lean_object* v___x_790_; uint8_t v_isShared_791_; uint8_t v_isSharedCheck_800_; 
v_key_786_ = lean_ctor_get(v_x_785_, 0);
v_value_787_ = lean_ctor_get(v_x_785_, 1);
v_tail_788_ = lean_ctor_get(v_x_785_, 2);
v_isSharedCheck_800_ = !lean_is_exclusive(v_x_785_);
if (v_isSharedCheck_800_ == 0)
{
v___x_790_ = v_x_785_;
v_isShared_791_ = v_isSharedCheck_800_;
goto v_resetjp_789_;
}
else
{
lean_inc(v_tail_788_);
lean_inc(v_value_787_);
lean_inc(v_key_786_);
lean_dec(v_x_785_);
v___x_790_ = lean_box(0);
v_isShared_791_ = v_isSharedCheck_800_;
goto v_resetjp_789_;
}
v_resetjp_789_:
{
uint8_t v___x_792_; 
v___x_792_ = lean_expr_eqv(v_key_786_, v_a_783_);
if (v___x_792_ == 0)
{
lean_object* v___x_793_; lean_object* v___x_795_; 
v___x_793_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__21___redArg(v_a_783_, v_b_784_, v_tail_788_);
if (v_isShared_791_ == 0)
{
lean_ctor_set(v___x_790_, 2, v___x_793_);
v___x_795_ = v___x_790_;
goto v_reusejp_794_;
}
else
{
lean_object* v_reuseFailAlloc_796_; 
v_reuseFailAlloc_796_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_796_, 0, v_key_786_);
lean_ctor_set(v_reuseFailAlloc_796_, 1, v_value_787_);
lean_ctor_set(v_reuseFailAlloc_796_, 2, v___x_793_);
v___x_795_ = v_reuseFailAlloc_796_;
goto v_reusejp_794_;
}
v_reusejp_794_:
{
return v___x_795_;
}
}
else
{
lean_object* v___x_798_; 
lean_dec(v_value_787_);
lean_dec(v_key_786_);
if (v_isShared_791_ == 0)
{
lean_ctor_set(v___x_790_, 1, v_b_784_);
lean_ctor_set(v___x_790_, 0, v_a_783_);
v___x_798_ = v___x_790_;
goto v_reusejp_797_;
}
else
{
lean_object* v_reuseFailAlloc_799_; 
v_reuseFailAlloc_799_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_799_, 0, v_a_783_);
lean_ctor_set(v_reuseFailAlloc_799_, 1, v_b_784_);
lean_ctor_set(v_reuseFailAlloc_799_, 2, v_tail_788_);
v___x_798_ = v_reuseFailAlloc_799_;
goto v_reusejp_797_;
}
v_reusejp_797_:
{
return v___x_798_;
}
}
}
}
else
{
lean_dec(v_b_784_);
lean_dec_ref(v_a_783_);
return v_x_785_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__19___redArg(lean_object* v_a_801_, lean_object* v_x_802_){
_start:
{
if (!lean_is_scalar(v_x_802_))
{
lean_object* v_key_804_; lean_object* v_tail_805_; uint8_t v___x_806_; 
v_key_804_ = lean_ctor_get(v_x_802_, 0);
v_tail_805_ = lean_ctor_get(v_x_802_, 2);
v___x_806_ = lean_expr_eqv(v_key_804_, v_a_801_);
if (v___x_806_ == 0)
{
v_x_802_ = v_tail_805_;
goto _start;
}
else
{
return v___x_806_;
}
}
else
{
uint8_t v___x_803_; 
v___x_803_ = 0;
return v___x_803_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__19___redArg___boxed(lean_object* v_a_808_, lean_object* v_x_809_){
_start:
{
uint8_t v_res_810_; lean_object* v_r_811_; 
v_res_810_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__19___redArg(v_a_808_, v_x_809_);
lean_dec(v_x_809_);
lean_dec_ref(v_a_808_);
v_r_811_ = lean_box(v_res_810_);
return v_r_811_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__20_spec__21_spec__25___redArg(lean_object* v_x_812_, lean_object* v_x_813_){
_start:
{
if (!lean_is_scalar(v_x_813_))
{
lean_object* v_key_814_; lean_object* v_value_815_; lean_object* v_tail_816_; lean_object* v___x_818_; uint8_t v_isShared_819_; uint8_t v_isSharedCheck_839_; 
v_key_814_ = lean_ctor_get(v_x_813_, 0);
v_value_815_ = lean_ctor_get(v_x_813_, 1);
v_tail_816_ = lean_ctor_get(v_x_813_, 2);
v_isSharedCheck_839_ = !lean_is_exclusive(v_x_813_);
if (v_isSharedCheck_839_ == 0)
{
v___x_818_ = v_x_813_;
v_isShared_819_ = v_isSharedCheck_839_;
goto v_resetjp_817_;
}
else
{
lean_inc(v_tail_816_);
lean_inc(v_value_815_);
lean_inc(v_key_814_);
lean_dec(v_x_813_);
v___x_818_ = lean_box(0);
v_isShared_819_ = v_isSharedCheck_839_;
goto v_resetjp_817_;
}
v_resetjp_817_:
{
lean_object* v___x_820_; uint64_t v___x_821_; uint64_t v___x_822_; uint64_t v___x_823_; uint64_t v_fold_824_; uint64_t v___x_825_; uint64_t v___x_826_; uint64_t v___x_827_; size_t v___x_828_; size_t v___x_829_; size_t v___x_830_; size_t v___x_831_; size_t v___x_832_; lean_object* v___x_833_; lean_object* v___x_835_; 
v___x_820_ = lean_array_get_size(v_x_812_);
v___x_821_ = l_Lean_Expr_hash(v_key_814_);
v___x_822_ = 32ULL;
v___x_823_ = lean_uint64_shift_right(v___x_821_, v___x_822_);
v_fold_824_ = lean_uint64_xor(v___x_821_, v___x_823_);
v___x_825_ = 16ULL;
v___x_826_ = lean_uint64_shift_right(v_fold_824_, v___x_825_);
v___x_827_ = lean_uint64_xor(v_fold_824_, v___x_826_);
v___x_828_ = lean_uint64_to_usize(v___x_827_);
v___x_829_ = lean_usize_of_nat(v___x_820_);
v___x_830_ = ((size_t)1ULL);
v___x_831_ = lean_usize_sub(v___x_829_, v___x_830_);
v___x_832_ = lean_usize_land(v___x_828_, v___x_831_);
v___x_833_ = lean_array_uget_borrowed(v_x_812_, v___x_832_);
lean_inc(v___x_833_);
if (v_isShared_819_ == 0)
{
lean_ctor_set(v___x_818_, 2, v___x_833_);
v___x_835_ = v___x_818_;
goto v_reusejp_834_;
}
else
{
lean_object* v_reuseFailAlloc_838_; 
v_reuseFailAlloc_838_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_838_, 0, v_key_814_);
lean_ctor_set(v_reuseFailAlloc_838_, 1, v_value_815_);
lean_ctor_set(v_reuseFailAlloc_838_, 2, v___x_833_);
v___x_835_ = v_reuseFailAlloc_838_;
goto v_reusejp_834_;
}
v_reusejp_834_:
{
lean_object* v___x_836_; 
v___x_836_ = lean_array_uset(v_x_812_, v___x_832_, v___x_835_);
v_x_812_ = v___x_836_;
v_x_813_ = v_tail_816_;
goto _start;
}
}
}
else
{
return v_x_812_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__20_spec__21___redArg(lean_object* v_i_840_, lean_object* v_source_841_, lean_object* v_target_842_){
_start:
{
lean_object* v___x_843_; uint8_t v___x_844_; 
v___x_843_ = lean_array_get_size(v_source_841_);
v___x_844_ = lean_nat_dec_lt(v_i_840_, v___x_843_);
if (v___x_844_ == 0)
{
lean_dec_ref(v_source_841_);
lean_dec(v_i_840_);
return v_target_842_;
}
else
{
lean_object* v_xs_845_; lean_object* v_es_846_; lean_object* v___x_847_; lean_object* v_source_848_; lean_object* v_target_849_; lean_object* v___x_850_; lean_object* v___x_851_; 
v_xs_845_ = lean_ensure_exclusive_array(v_source_841_);
v_es_846_ = lean_array_fget_borrowed(v_xs_845_, v_i_840_);
v___x_847_ = lean_box(0);
v_source_848_ = lean_array_fset_exclusive_no_dec(v_xs_845_, v_i_840_, v___x_847_);
v_target_849_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__20_spec__21_spec__25___redArg(v_target_842_, v_es_846_);
v___x_850_ = lean_unsigned_to_nat(1u);
v___x_851_ = lean_nat_add(v_i_840_, v___x_850_);
lean_dec(v_i_840_);
v_i_840_ = v___x_851_;
v_source_841_ = v_source_848_;
v_target_842_ = v_target_849_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__20___redArg(lean_object* v_data_853_){
_start:
{
lean_object* v___x_854_; lean_object* v___x_855_; lean_object* v_nbuckets_856_; lean_object* v___x_857_; lean_object* v___x_858_; lean_object* v___x_859_; lean_object* v___x_860_; lean_object* v___x_861_; 
v___x_854_ = lean_array_get_size(v_data_853_);
v___x_855_ = lean_unsigned_to_nat(2u);
v_nbuckets_856_ = lean_nat_mul(v___x_854_, v___x_855_);
v___x_857_ = lean_unsigned_to_nat(0u);
v___x_858_ = lean_box(0);
v___x_859_ = lean_mk_array(v_nbuckets_856_, v___x_858_);
v___x_860_ = lean_array_propagate_mark(v_data_853_, v___x_859_);
v___x_861_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__20_spec__21___redArg(v___x_857_, v_data_853_, v___x_860_);
return v___x_861_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12___redArg(lean_object* v_m_862_, lean_object* v_a_863_, lean_object* v_b_864_){
_start:
{
lean_object* v_size_865_; lean_object* v_buckets_866_; lean_object* v___x_868_; uint8_t v_isShared_869_; uint8_t v_isSharedCheck_909_; 
v_size_865_ = lean_ctor_get(v_m_862_, 0);
v_buckets_866_ = lean_ctor_get(v_m_862_, 1);
v_isSharedCheck_909_ = !lean_is_exclusive(v_m_862_);
if (v_isSharedCheck_909_ == 0)
{
v___x_868_ = v_m_862_;
v_isShared_869_ = v_isSharedCheck_909_;
goto v_resetjp_867_;
}
else
{
lean_inc(v_buckets_866_);
lean_inc(v_size_865_);
lean_dec(v_m_862_);
v___x_868_ = lean_box(0);
v_isShared_869_ = v_isSharedCheck_909_;
goto v_resetjp_867_;
}
v_resetjp_867_:
{
lean_object* v___x_870_; uint64_t v___x_871_; uint64_t v___x_872_; uint64_t v___x_873_; uint64_t v_fold_874_; uint64_t v___x_875_; uint64_t v___x_876_; uint64_t v___x_877_; size_t v___x_878_; size_t v___x_879_; size_t v___x_880_; size_t v___x_881_; size_t v___x_882_; lean_object* v_bkt_883_; uint8_t v___x_884_; 
v___x_870_ = lean_array_get_size(v_buckets_866_);
v___x_871_ = l_Lean_Expr_hash(v_a_863_);
v___x_872_ = 32ULL;
v___x_873_ = lean_uint64_shift_right(v___x_871_, v___x_872_);
v_fold_874_ = lean_uint64_xor(v___x_871_, v___x_873_);
v___x_875_ = 16ULL;
v___x_876_ = lean_uint64_shift_right(v_fold_874_, v___x_875_);
v___x_877_ = lean_uint64_xor(v_fold_874_, v___x_876_);
v___x_878_ = lean_uint64_to_usize(v___x_877_);
v___x_879_ = lean_usize_of_nat(v___x_870_);
v___x_880_ = ((size_t)1ULL);
v___x_881_ = lean_usize_sub(v___x_879_, v___x_880_);
v___x_882_ = lean_usize_land(v___x_878_, v___x_881_);
v_bkt_883_ = lean_array_uget_borrowed(v_buckets_866_, v___x_882_);
v___x_884_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__19___redArg(v_a_863_, v_bkt_883_);
if (v___x_884_ == 0)
{
lean_object* v___x_885_; lean_object* v_size_x27_886_; lean_object* v___x_887_; lean_object* v_buckets_x27_888_; lean_object* v___x_889_; lean_object* v___x_890_; lean_object* v___x_891_; lean_object* v___x_892_; lean_object* v___x_893_; uint8_t v___x_894_; 
v___x_885_ = lean_unsigned_to_nat(1u);
v_size_x27_886_ = lean_nat_add(v_size_865_, v___x_885_);
lean_dec(v_size_865_);
lean_inc(v_bkt_883_);
v___x_887_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_887_, 0, v_a_863_);
lean_ctor_set(v___x_887_, 1, v_b_864_);
lean_ctor_set(v___x_887_, 2, v_bkt_883_);
v_buckets_x27_888_ = lean_array_uset(v_buckets_866_, v___x_882_, v___x_887_);
v___x_889_ = lean_unsigned_to_nat(4u);
v___x_890_ = lean_nat_mul(v_size_x27_886_, v___x_889_);
v___x_891_ = lean_unsigned_to_nat(3u);
v___x_892_ = lean_nat_div(v___x_890_, v___x_891_);
lean_dec(v___x_890_);
v___x_893_ = lean_array_get_size(v_buckets_x27_888_);
v___x_894_ = lean_nat_dec_le(v___x_892_, v___x_893_);
lean_dec(v___x_892_);
if (v___x_894_ == 0)
{
lean_object* v_val_895_; lean_object* v___x_897_; 
v_val_895_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__20___redArg(v_buckets_x27_888_);
if (v_isShared_869_ == 0)
{
lean_ctor_set(v___x_868_, 1, v_val_895_);
lean_ctor_set(v___x_868_, 0, v_size_x27_886_);
v___x_897_ = v___x_868_;
goto v_reusejp_896_;
}
else
{
lean_object* v_reuseFailAlloc_898_; 
v_reuseFailAlloc_898_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_898_, 0, v_size_x27_886_);
lean_ctor_set(v_reuseFailAlloc_898_, 1, v_val_895_);
v___x_897_ = v_reuseFailAlloc_898_;
goto v_reusejp_896_;
}
v_reusejp_896_:
{
return v___x_897_;
}
}
else
{
lean_object* v___x_900_; 
if (v_isShared_869_ == 0)
{
lean_ctor_set(v___x_868_, 1, v_buckets_x27_888_);
lean_ctor_set(v___x_868_, 0, v_size_x27_886_);
v___x_900_ = v___x_868_;
goto v_reusejp_899_;
}
else
{
lean_object* v_reuseFailAlloc_901_; 
v_reuseFailAlloc_901_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_901_, 0, v_size_x27_886_);
lean_ctor_set(v_reuseFailAlloc_901_, 1, v_buckets_x27_888_);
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
lean_object* v___x_902_; lean_object* v_buckets_x27_903_; lean_object* v___x_904_; lean_object* v___x_905_; lean_object* v___x_907_; 
lean_inc(v_bkt_883_);
v___x_902_ = lean_box(0);
v_buckets_x27_903_ = lean_array_uset(v_buckets_866_, v___x_882_, v___x_902_);
v___x_904_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__21___redArg(v_a_863_, v_b_864_, v_bkt_883_);
v___x_905_ = lean_array_uset(v_buckets_x27_903_, v___x_882_, v___x_904_);
if (v_isShared_869_ == 0)
{
lean_ctor_set(v___x_868_, 1, v___x_905_);
v___x_907_ = v___x_868_;
goto v_reusejp_906_;
}
else
{
lean_object* v_reuseFailAlloc_908_; 
v_reuseFailAlloc_908_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_908_, 0, v_size_865_);
lean_ctor_set(v_reuseFailAlloc_908_, 1, v___x_905_);
v___x_907_ = v_reuseFailAlloc_908_;
goto v_reusejp_906_;
}
v_reusejp_906_:
{
return v___x_907_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8___lam__1(lean_object* v_a_910_, lean_object* v_e_911_, lean_object* v_a_912_){
_start:
{
lean_object* v___x_914_; lean_object* v___x_915_; lean_object* v___x_916_; lean_object* v___x_917_; 
v___x_914_ = lean_st_ref_take(v_a_910_);
v___x_915_ = lean_box(0);
v___x_916_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12___redArg(v___x_914_, v_e_911_, v_a_912_);
v___x_917_ = lean_st_ref_put(v_a_910_, v___x_916_);
return v___x_915_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8___lam__1___boxed(lean_object* v_a_918_, lean_object* v_e_919_, lean_object* v_a_920_, lean_object* v___y_921_){
_start:
{
lean_object* v_res_922_; 
v_res_922_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8___lam__1(v_a_918_, v_e_919_, v_a_920_);
lean_dec(v_a_918_);
return v_res_922_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23___lam__0___boxed(lean_object* v_fvars_923_, lean_object* v_fn_924_, lean_object* v_body_925_, lean_object* v_x_926_, lean_object* v___y_927_, lean_object* v___y_928_, lean_object* v___y_929_, lean_object* v___y_930_, lean_object* v___y_931_, lean_object* v___y_932_, lean_object* v___y_933_){
_start:
{
lean_object* v_res_934_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23___lam__0(v_fvars_923_, v_fn_924_, v_body_925_, v_x_926_, v___y_927_, v___y_928_, v___y_929_, v___y_930_, v___y_931_, v___y_932_);
v_res_934_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_934_, 0, _res.v0);
}
lean_dec(v___y_932_);
lean_dec_ref(v___y_931_);
lean_dec(v___y_930_);
lean_dec_ref(v___y_929_);
lean_dec(v___y_928_);
lean_dec(v___y_927_);
return v_res_934_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13(lean_object* v_fn_937_, lean_object* v_e_938_, lean_object* v___y_939_, lean_object* v___y_940_, lean_object* v___y_941_, lean_object* v___y_942_, lean_object* v___y_943_, lean_object* v___y_944_){
_start:
{
lean_object* v___x_946_; 
v___x_946_ = ((lean_object*)(l_Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13___closed__0));
return l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23(v_fn_937_, v___x_946_, v_e_938_, v___y_939_, v___y_940_, v___y_941_, v___y_942_, v___y_943_, v___y_944_);
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14_spec__25___lam__0(lean_object* v_fvars_949_, lean_object* v_fn_950_, lean_object* v_body_951_, lean_object* v_x_952_, lean_object* v___y_953_, lean_object* v___y_954_, lean_object* v___y_955_, lean_object* v___y_956_, lean_object* v___y_957_, lean_object* v___y_958_){
_start:
{
lean_object* v___x_960_; 
v___x_960_ = lean_array_push(v_fvars_949_, v_x_952_);
return l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14_spec__25(v_fn_950_, v___x_960_, v_body_951_, v___y_953_, v___y_954_, v___y_955_, v___y_956_, v___y_957_, v___y_958_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14_spec__25___lam__0___boxed(lean_object* v_fvars_963_, lean_object* v_fn_964_, lean_object* v_body_965_, lean_object* v_x_966_, lean_object* v___y_967_, lean_object* v___y_968_, lean_object* v___y_969_, lean_object* v___y_970_, lean_object* v___y_971_, lean_object* v___y_972_, lean_object* v___y_973_){
_start:
{
lean_object* v_res_974_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14_spec__25___lam__0(v_fvars_963_, v_fn_964_, v_body_965_, v_x_966_, v___y_967_, v___y_968_, v___y_969_, v___y_970_, v___y_971_, v___y_972_);
v_res_974_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_974_, 0, _res.v0);
}
lean_dec(v___y_972_);
lean_dec_ref(v___y_971_);
lean_dec(v___y_970_);
lean_dec_ref(v___y_969_);
lean_dec(v___y_968_);
lean_dec(v___y_967_);
return v_res_974_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14_spec__25(lean_object* v_fn_975_, lean_object* v_fvars_976_, lean_object* v_a_977_, lean_object* v___y_978_, lean_object* v___y_979_, lean_object* v___y_980_, lean_object* v___y_981_, lean_object* v___y_982_, lean_object* v___y_983_){
_start:
{
if (lean_ptr_tag(v_a_977_) == 6)
{
lean_object* v_binderName_985_; lean_object* v_binderType_986_; lean_object* v_body_987_; uint8_t v_binderInfo_988_; lean_object* v___f_989_; lean_object* v_d_990_; lean_object* v___y_991_; uint8_t v___y_992_; 
v_binderName_985_ = lean_ctor_get(v_a_977_, 0);
lean_inc(v_binderName_985_);
v_binderType_986_ = lean_ctor_get(v_a_977_, 1);
lean_inc_ref(v_binderType_986_);
v_body_987_ = lean_ctor_get(v_a_977_, 2);
lean_inc_ref(v_body_987_);
v_binderInfo_988_ = lean_ctor_get_uint8(v_a_977_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_a_977_, 3);
lean_inc_ref(v_fn_975_);
lean_inc_ref(v_fvars_976_);
v___f_989_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14_spec__25___lam__0___boxed), 11, 3);
lean_closure_set(v___f_989_, 0, v_fvars_976_);
lean_closure_set(v___f_989_, 1, v_fn_975_);
lean_closure_set(v___f_989_, 2, v_body_987_);
v_d_990_ = lean_expr_instantiate_rev(v_binderType_986_, v_fvars_976_);
lean_dec_ref(v_fvars_976_);
lean_dec_ref(v_binderType_986_);
lean_inc_ref(v_d_990_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8(v_fn_975_, v_d_990_, v___y_978_, v___y_979_, v___y_980_, v___y_981_, v___y_982_, v___y_983_);
v___y_991_ = _res.v0;
v___y_992_ = _res.v1;
}
if (v___y_992_ == 0)
{
uint8_t v___x_993_; 
lean_dec(v___y_991_);
v___x_993_ = 0;
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23_spec__25___redArg(v_binderName_985_, v_binderInfo_988_, v_d_990_, v___f_989_, v___x_993_, v___y_978_, v___y_979_, v___y_980_, v___y_981_, v___y_982_, v___y_983_);
}
else
{
lean_dec_ref(v_d_990_);
lean_dec_ref(v___f_989_);
lean_dec(v_binderName_985_);
struct lean_results_1 _res = {v___y_991_, v___y_992_};
return _res;
}
}
else
{
lean_object* v___x_996_; 
v___x_996_ = lean_expr_instantiate_rev(v_a_977_, v_fvars_976_);
lean_dec_ref(v_fvars_976_);
lean_dec_ref(v_a_977_);
return l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8(v_fn_975_, v___x_996_, v___y_978_, v___y_979_, v___y_980_, v___y_981_, v___y_982_, v___y_983_);
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14(lean_object* v_fn_999_, lean_object* v_e_1000_, lean_object* v___y_1001_, lean_object* v___y_1002_, lean_object* v___y_1003_, lean_object* v___y_1004_, lean_object* v___y_1005_, lean_object* v___y_1006_){
_start:
{
lean_object* v___x_1008_; 
v___x_1008_ = ((lean_object*)(l_Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13___closed__0));
return l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14_spec__25(v_fn_999_, v___x_1008_, v_e_1000_, v___y_1001_, v___y_1002_, v___y_1003_, v___y_1004_, v___y_1005_, v___y_1006_);
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27___lam__0(lean_object* v_fvars_1011_, lean_object* v_fn_1012_, lean_object* v_body_1013_, lean_object* v_x_1014_, lean_object* v___y_1015_, lean_object* v___y_1016_, lean_object* v___y_1017_, lean_object* v___y_1018_, lean_object* v___y_1019_, lean_object* v___y_1020_){
_start:
{
lean_object* v___x_1022_; 
v___x_1022_ = lean_array_push(v_fvars_1011_, v_x_1014_);
return l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27(v_fn_1012_, v___x_1022_, v_body_1013_, v___y_1015_, v___y_1016_, v___y_1017_, v___y_1018_, v___y_1019_, v___y_1020_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27___lam__0___boxed(lean_object* v_fvars_1025_, lean_object* v_fn_1026_, lean_object* v_body_1027_, lean_object* v_x_1028_, lean_object* v___y_1029_, lean_object* v___y_1030_, lean_object* v___y_1031_, lean_object* v___y_1032_, lean_object* v___y_1033_, lean_object* v___y_1034_, lean_object* v___y_1035_){
_start:
{
lean_object* v_res_1036_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27___lam__0(v_fvars_1025_, v_fn_1026_, v_body_1027_, v_x_1028_, v___y_1029_, v___y_1030_, v___y_1031_, v___y_1032_, v___y_1033_, v___y_1034_);
v_res_1036_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1036_, 0, _res.v0);
}
lean_dec(v___y_1034_);
lean_dec_ref(v___y_1033_);
lean_dec(v___y_1032_);
lean_dec_ref(v___y_1031_);
lean_dec(v___y_1030_);
lean_dec(v___y_1029_);
return v_res_1036_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27(lean_object* v_fn_1037_, lean_object* v_fvars_1038_, lean_object* v_a_1039_, lean_object* v___y_1040_, lean_object* v___y_1041_, lean_object* v___y_1042_, lean_object* v___y_1043_, lean_object* v___y_1044_, lean_object* v___y_1045_){
_start:
{
if (lean_ptr_tag(v_a_1039_) == 8)
{
lean_object* v_declName_1047_; lean_object* v_type_1048_; lean_object* v_value_1049_; lean_object* v_body_1050_; lean_object* v___f_1051_; lean_object* v_d_1052_; lean_object* v_v_1053_; lean_object* v___y_1054_; uint8_t v___y_1055_; 
v_declName_1047_ = lean_ctor_get(v_a_1039_, 0);
lean_inc(v_declName_1047_);
v_type_1048_ = lean_ctor_get(v_a_1039_, 1);
lean_inc_ref(v_type_1048_);
v_value_1049_ = lean_ctor_get(v_a_1039_, 2);
lean_inc_ref(v_value_1049_);
v_body_1050_ = lean_ctor_get(v_a_1039_, 3);
lean_inc_ref(v_body_1050_);
lean_dec_ref_known(v_a_1039_, 4);
lean_inc_ref_n(v_fn_1037_, 2);
lean_inc_ref(v_fvars_1038_);
v___f_1051_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27___lam__0___boxed), 11, 3);
lean_closure_set(v___f_1051_, 0, v_fvars_1038_);
lean_closure_set(v___f_1051_, 1, v_fn_1037_);
lean_closure_set(v___f_1051_, 2, v_body_1050_);
v_d_1052_ = lean_expr_instantiate_rev(v_type_1048_, v_fvars_1038_);
lean_dec_ref(v_type_1048_);
v_v_1053_ = lean_expr_instantiate_rev(v_value_1049_, v_fvars_1038_);
lean_dec_ref(v_fvars_1038_);
lean_dec_ref(v_value_1049_);
lean_inc_ref(v_d_1052_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8(v_fn_1037_, v_d_1052_, v___y_1040_, v___y_1041_, v___y_1042_, v___y_1043_, v___y_1044_, v___y_1045_);
v___y_1054_ = _res.v0;
v___y_1055_ = _res.v1;
}
if (v___y_1055_ == 0)
{
lean_object* v___y_1056_; uint8_t v___y_1057_; 
lean_dec(v___y_1054_);
lean_inc_ref(v_v_1053_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8(v_fn_1037_, v_v_1053_, v___y_1040_, v___y_1041_, v___y_1042_, v___y_1043_, v___y_1044_, v___y_1045_);
v___y_1056_ = _res.v0;
v___y_1057_ = _res.v1;
}
if (v___y_1057_ == 0)
{
uint8_t v___x_1058_; uint8_t v___x_1059_; 
lean_dec(v___y_1056_);
v___x_1058_ = 0;
v___x_1059_ = 0;
return l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27_spec__30___redArg(v_declName_1047_, v_d_1052_, v_v_1053_, v___f_1051_, v___x_1058_, v___x_1059_, v___y_1040_, v___y_1041_, v___y_1042_, v___y_1043_, v___y_1044_, v___y_1045_);
}
else
{
lean_dec_ref(v_v_1053_);
lean_dec_ref(v_d_1052_);
lean_dec_ref(v___f_1051_);
lean_dec(v_declName_1047_);
struct lean_results_1 _res = {v___y_1056_, v___y_1057_};
return _res;
}
}
else
{
lean_dec_ref(v_v_1053_);
lean_dec_ref(v_d_1052_);
lean_dec_ref(v___f_1051_);
lean_dec(v_declName_1047_);
lean_dec_ref(v_fn_1037_);
struct lean_results_1 _res = {v___y_1054_, v___y_1055_};
return _res;
}
}
else
{
lean_object* v___x_1062_; 
v___x_1062_ = lean_expr_instantiate_rev(v_a_1039_, v_fvars_1038_);
lean_dec_ref(v_fvars_1038_);
lean_dec_ref(v_a_1039_);
return l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8(v_fn_1037_, v___x_1062_, v___y_1040_, v___y_1041_, v___y_1042_, v___y_1043_, v___y_1044_, v___y_1045_);
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15(lean_object* v_fn_1065_, lean_object* v_e_1066_, lean_object* v___y_1067_, lean_object* v___y_1068_, lean_object* v___y_1069_, lean_object* v___y_1070_, lean_object* v___y_1071_, lean_object* v___y_1072_){
_start:
{
lean_object* v___x_1074_; 
v___x_1074_ = ((lean_object*)(l_Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13___closed__0));
return l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27(v_fn_1065_, v___x_1074_, v_e_1066_, v___y_1067_, v___y_1068_, v___y_1069_, v___y_1070_, v___y_1071_, v___y_1072_);
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8(lean_object* v_fn_1077_, lean_object* v_e_1078_, lean_object* v_a_1079_, lean_object* v___y_1080_, lean_object* v___y_1081_, lean_object* v___y_1082_, lean_object* v___y_1083_, lean_object* v___y_1084_){
_start:
{
lean_object* v_a_1087_; lean_object* v___y_1093_; lean_object* v___x_1095_; lean_object* v___y_1096_; uint8_t v___y_1097_; 
lean_inc(v_a_1079_);
v___x_1095_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_1095_, 0, lean_box(0));
lean_closure_set(v___x_1095_, 1, lean_box(0));
lean_closure_set(v___x_1095_, 2, v_a_1079_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8___lam__0(lean_box(0), v___x_1095_, v___y_1080_, v___y_1081_, v___y_1082_, v___y_1083_, v___y_1084_);
v___y_1096_ = _res.v0;
v___y_1097_ = _res.v1;
}
if (v___y_1097_ == 0)
{
lean_object* v___x_1098_; 
v___x_1098_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11___redArg(v___y_1096_, v_e_1078_);
lean_dec(v___y_1096_);
if (!lean_is_scalar(v___x_1098_))
{
lean_object* v_val_1118_; uint8_t v_tag_1119_; 
lean_dec_ref(v_e_1078_);
lean_dec_ref(v_fn_1077_);
v_val_1118_ = lean_ctor_get(v___x_1098_, 0);
lean_inc(v_val_1118_);
lean_dec_ref_known(v___x_1098_, 1);
v_tag_1119_ = 0;
struct lean_results_1 _res = {v_val_1118_, v_tag_1119_};
return _res;
}
else
{
lean_object* v___x_1099_; 
lean_inc_ref(v_fn_1077_);
lean_inc(v___y_1084_);
lean_inc_ref(v___y_1083_);
lean_inc(v___y_1082_);
lean_inc_ref(v___y_1081_);
lean_inc(v___y_1080_);
lean_inc_ref(v_e_1078_);
v___x_1099_ = lean_apply_7(v_fn_1077_, v_e_1078_, v___y_1080_, v___y_1081_, v___y_1082_, v___y_1083_, v___y_1084_, lean_box(0));
if (lean_ptr_tag(v___x_1099_) == 0)
{
lean_object* v_a_1100_; uint8_t v___x_1101_; 
v_a_1100_ = lean_ctor_get(v___x_1099_, 0);
lean_inc(v_a_1100_);
lean_dec_ref_known(v___x_1099_, 1);
v___x_1101_ = lean_unbox(v_a_1100_);
lean_dec(v_a_1100_);
if (v___x_1101_ == 0)
{
lean_object* v___x_1102_; 
lean_dec_ref(v_fn_1077_);
v___x_1102_ = lean_box(0);
v_a_1087_ = v___x_1102_;
goto v___jp_1086_;
}
else
{
switch(lean_ptr_tag(v_e_1078_))
{
case 7:
{
lean_object* v___x_1103_; 
lean_inc_ref(v_e_1078_);
{
struct lean_results_1 _res = l_Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13(v_fn_1077_, v_e_1078_, v_a_1079_, v___y_1080_, v___y_1081_, v___y_1082_, v___y_1083_, v___y_1084_);
v___x_1103_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1103_, 0, _res.v0);
}
v___y_1093_ = v___x_1103_;
goto v___jp_1092_;
}
case 6:
{
lean_object* v___x_1104_; 
lean_inc_ref(v_e_1078_);
{
struct lean_results_1 _res = l_Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14(v_fn_1077_, v_e_1078_, v_a_1079_, v___y_1080_, v___y_1081_, v___y_1082_, v___y_1083_, v___y_1084_);
v___x_1104_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1104_, 0, _res.v0);
}
v___y_1093_ = v___x_1104_;
goto v___jp_1092_;
}
case 8:
{
lean_object* v___x_1105_; 
lean_inc_ref(v_e_1078_);
{
struct lean_results_1 _res = l_Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15(v_fn_1077_, v_e_1078_, v_a_1079_, v___y_1080_, v___y_1081_, v___y_1082_, v___y_1083_, v___y_1084_);
v___x_1105_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1105_, 0, _res.v0);
}
v___y_1093_ = v___x_1105_;
goto v___jp_1092_;
}
case 5:
{
lean_object* v_fn_1106_; lean_object* v_arg_1107_; lean_object* v___y_1108_; uint8_t v___y_1109_; 
v_fn_1106_ = lean_ctor_get(v_e_1078_, 0);
v_arg_1107_ = lean_ctor_get(v_e_1078_, 1);
lean_inc_ref(v_fn_1106_);
lean_inc_ref(v_fn_1077_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8(v_fn_1077_, v_fn_1106_, v_a_1079_, v___y_1080_, v___y_1081_, v___y_1082_, v___y_1083_, v___y_1084_);
v___y_1108_ = _res.v0;
v___y_1109_ = _res.v1;
}
if (v___y_1109_ == 0)
{
lean_object* v___x_1110_; 
lean_dec(v___y_1108_);
lean_inc_ref(v_arg_1107_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8(v_fn_1077_, v_arg_1107_, v_a_1079_, v___y_1080_, v___y_1081_, v___y_1082_, v___y_1083_, v___y_1084_);
v___x_1110_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1110_, 0, _res.v0);
}
v___y_1093_ = v___x_1110_;
goto v___jp_1092_;
}
else
{
lean_dec_ref_known(v_e_1078_, 2);
lean_dec_ref(v_fn_1077_);
struct lean_results_1 _res = {v___y_1108_, v___y_1109_};
return _res;
}
}
case 10:
{
lean_object* v_expr_1111_; lean_object* v___x_1112_; 
v_expr_1111_ = lean_ctor_get(v_e_1078_, 1);
lean_inc_ref(v_expr_1111_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8(v_fn_1077_, v_expr_1111_, v_a_1079_, v___y_1080_, v___y_1081_, v___y_1082_, v___y_1083_, v___y_1084_);
v___x_1112_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1112_, 0, _res.v0);
}
v___y_1093_ = v___x_1112_;
goto v___jp_1092_;
}
case 11:
{
lean_object* v_struct_1113_; lean_object* v___x_1114_; 
v_struct_1113_ = lean_ctor_get(v_e_1078_, 2);
lean_inc_ref(v_struct_1113_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8(v_fn_1077_, v_struct_1113_, v_a_1079_, v___y_1080_, v___y_1081_, v___y_1082_, v___y_1083_, v___y_1084_);
v___x_1114_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1114_, 0, _res.v0);
}
v___y_1093_ = v___x_1114_;
goto v___jp_1092_;
}
default: 
{
lean_object* v___x_1115_; 
lean_dec_ref(v_fn_1077_);
v___x_1115_ = lean_box(0);
v_a_1087_ = v___x_1115_;
goto v___jp_1086_;
}
}
}
}
else
{
lean_object* v_a_1116_; uint8_t v_tag_1117_; 
lean_dec_ref(v_e_1078_);
lean_dec_ref(v_fn_1077_);
v_a_1116_ = lean_ctor_get(v___x_1099_, 0);
lean_inc(v_a_1116_);
lean_dec_ref_known(v___x_1099_, 1);
v_tag_1117_ = 1;
struct lean_results_1 _res = {v_a_1116_, v_tag_1117_};
return _res;
}
}
}
else
{
uint8_t v_tag_1120_; 
lean_dec_ref(v_e_1078_);
lean_dec_ref(v_fn_1077_);
v_tag_1120_ = 1;
struct lean_results_1 _res = {v___y_1096_, v_tag_1120_};
return _res;
}
v___jp_1086_:
{
lean_object* v___f_1088_; lean_object* v___y_1089_; uint8_t v___y_1090_; 
lean_inc(v_a_1079_);
v___f_1088_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8___lam__1___boxed), 4, 3);
lean_closure_set(v___f_1088_, 0, v_a_1079_);
lean_closure_set(v___f_1088_, 1, v_e_1078_);
lean_closure_set(v___f_1088_, 2, v_a_1087_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8___lam__0(lean_box(0), v___f_1088_, v___y_1080_, v___y_1081_, v___y_1082_, v___y_1083_, v___y_1084_);
v___y_1089_ = _res.v0;
v___y_1090_ = _res.v1;
}
if (v___y_1090_ == 0)
{
uint8_t v_tag_1091_; 
lean_dec(v___y_1089_);
v_tag_1091_ = 0;
struct lean_results_1 _res = {v_a_1087_, v_tag_1091_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1089_, v___y_1090_};
return _res;
}
}
v___jp_1092_:
{
if (lean_ptr_tag(v___y_1093_) == 0)
{
lean_object* v_a_1094_; 
v_a_1094_ = lean_ctor_get(v___y_1093_, 0);
lean_inc(v_a_1094_);
lean_dec_ref_known(v___y_1093_, 1);
v_a_1087_ = v_a_1094_;
goto v___jp_1086_;
}
else
{
lean_dec_ref(v_e_1078_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_1093_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_1093_);
lean_dec_ref(v___y_1093_);
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23(lean_object* v_fn_1121_, lean_object* v_fvars_1122_, lean_object* v_a_1123_, lean_object* v___y_1124_, lean_object* v___y_1125_, lean_object* v___y_1126_, lean_object* v___y_1127_, lean_object* v___y_1128_, lean_object* v___y_1129_){
_start:
{
if (lean_ptr_tag(v_a_1123_) == 7)
{
lean_object* v_binderName_1131_; lean_object* v_binderType_1132_; lean_object* v_body_1133_; uint8_t v_binderInfo_1134_; lean_object* v___f_1135_; lean_object* v_d_1136_; lean_object* v___y_1137_; uint8_t v___y_1138_; 
v_binderName_1131_ = lean_ctor_get(v_a_1123_, 0);
lean_inc(v_binderName_1131_);
v_binderType_1132_ = lean_ctor_get(v_a_1123_, 1);
lean_inc_ref(v_binderType_1132_);
v_body_1133_ = lean_ctor_get(v_a_1123_, 2);
lean_inc_ref(v_body_1133_);
v_binderInfo_1134_ = lean_ctor_get_uint8(v_a_1123_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_a_1123_, 3);
lean_inc_ref(v_fn_1121_);
lean_inc_ref(v_fvars_1122_);
v___f_1135_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23___lam__0___boxed), 11, 3);
lean_closure_set(v___f_1135_, 0, v_fvars_1122_);
lean_closure_set(v___f_1135_, 1, v_fn_1121_);
lean_closure_set(v___f_1135_, 2, v_body_1133_);
v_d_1136_ = lean_expr_instantiate_rev(v_binderType_1132_, v_fvars_1122_);
lean_dec_ref(v_fvars_1122_);
lean_dec_ref(v_binderType_1132_);
lean_inc_ref(v_d_1136_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8(v_fn_1121_, v_d_1136_, v___y_1124_, v___y_1125_, v___y_1126_, v___y_1127_, v___y_1128_, v___y_1129_);
v___y_1137_ = _res.v0;
v___y_1138_ = _res.v1;
}
if (v___y_1138_ == 0)
{
uint8_t v___x_1139_; 
lean_dec(v___y_1137_);
v___x_1139_ = 0;
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23_spec__25___redArg(v_binderName_1131_, v_binderInfo_1134_, v_d_1136_, v___f_1135_, v___x_1139_, v___y_1124_, v___y_1125_, v___y_1126_, v___y_1127_, v___y_1128_, v___y_1129_);
}
else
{
lean_dec_ref(v_d_1136_);
lean_dec_ref(v___f_1135_);
lean_dec(v_binderName_1131_);
struct lean_results_1 _res = {v___y_1137_, v___y_1138_};
return _res;
}
}
else
{
lean_object* v___x_1142_; 
v___x_1142_ = lean_expr_instantiate_rev(v_a_1123_, v_fvars_1122_);
lean_dec_ref(v_fvars_1122_);
lean_dec_ref(v_a_1123_);
return l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8(v_fn_1121_, v___x_1142_, v___y_1124_, v___y_1125_, v___y_1126_, v___y_1127_, v___y_1128_, v___y_1129_);
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23___lam__0(lean_object* v_fvars_1145_, lean_object* v_fn_1146_, lean_object* v_body_1147_, lean_object* v_x_1148_, lean_object* v___y_1149_, lean_object* v___y_1150_, lean_object* v___y_1151_, lean_object* v___y_1152_, lean_object* v___y_1153_, lean_object* v___y_1154_){
_start:
{
lean_object* v___x_1156_; 
v___x_1156_ = lean_array_push(v_fvars_1145_, v_x_1148_);
return l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23(v_fn_1146_, v___x_1156_, v_body_1147_, v___y_1149_, v___y_1150_, v___y_1151_, v___y_1152_, v___y_1153_, v___y_1154_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13___boxed(lean_object* v_fn_1159_, lean_object* v_e_1160_, lean_object* v___y_1161_, lean_object* v___y_1162_, lean_object* v___y_1163_, lean_object* v___y_1164_, lean_object* v___y_1165_, lean_object* v___y_1166_, lean_object* v___y_1167_){
_start:
{
lean_object* v_res_1168_; 
{
struct lean_results_1 _res = l_Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13(v_fn_1159_, v_e_1160_, v___y_1161_, v___y_1162_, v___y_1163_, v___y_1164_, v___y_1165_, v___y_1166_);
v_res_1168_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1168_, 0, _res.v0);
}
lean_dec(v___y_1166_);
lean_dec_ref(v___y_1165_);
lean_dec(v___y_1164_);
lean_dec_ref(v___y_1163_);
lean_dec(v___y_1162_);
lean_dec(v___y_1161_);
return v_res_1168_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14___boxed(lean_object* v_fn_1169_, lean_object* v_e_1170_, lean_object* v___y_1171_, lean_object* v___y_1172_, lean_object* v___y_1173_, lean_object* v___y_1174_, lean_object* v___y_1175_, lean_object* v___y_1176_, lean_object* v___y_1177_){
_start:
{
lean_object* v_res_1178_; 
{
struct lean_results_1 _res = l_Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14(v_fn_1169_, v_e_1170_, v___y_1171_, v___y_1172_, v___y_1173_, v___y_1174_, v___y_1175_, v___y_1176_);
v_res_1178_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1178_, 0, _res.v0);
}
lean_dec(v___y_1176_);
lean_dec_ref(v___y_1175_);
lean_dec(v___y_1174_);
lean_dec_ref(v___y_1173_);
lean_dec(v___y_1172_);
lean_dec(v___y_1171_);
return v_res_1178_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15___boxed(lean_object* v_fn_1179_, lean_object* v_e_1180_, lean_object* v___y_1181_, lean_object* v___y_1182_, lean_object* v___y_1183_, lean_object* v___y_1184_, lean_object* v___y_1185_, lean_object* v___y_1186_, lean_object* v___y_1187_){
_start:
{
lean_object* v_res_1188_; 
{
struct lean_results_1 _res = l_Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15(v_fn_1179_, v_e_1180_, v___y_1181_, v___y_1182_, v___y_1183_, v___y_1184_, v___y_1185_, v___y_1186_);
v_res_1188_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1188_, 0, _res.v0);
}
lean_dec(v___y_1186_);
lean_dec_ref(v___y_1185_);
lean_dec(v___y_1184_);
lean_dec_ref(v___y_1183_);
lean_dec(v___y_1182_);
lean_dec(v___y_1181_);
return v_res_1188_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23___boxed(lean_object* v_fn_1189_, lean_object* v_fvars_1190_, lean_object* v_a_1191_, lean_object* v___y_1192_, lean_object* v___y_1193_, lean_object* v___y_1194_, lean_object* v___y_1195_, lean_object* v___y_1196_, lean_object* v___y_1197_, lean_object* v___y_1198_){
_start:
{
lean_object* v_res_1199_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23(v_fn_1189_, v_fvars_1190_, v_a_1191_, v___y_1192_, v___y_1193_, v___y_1194_, v___y_1195_, v___y_1196_, v___y_1197_);
v_res_1199_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1199_, 0, _res.v0);
}
lean_dec(v___y_1197_);
lean_dec_ref(v___y_1196_);
lean_dec(v___y_1195_);
lean_dec_ref(v___y_1194_);
lean_dec(v___y_1193_);
lean_dec(v___y_1192_);
return v_res_1199_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14_spec__25___boxed(lean_object* v_fn_1200_, lean_object* v_fvars_1201_, lean_object* v_a_1202_, lean_object* v___y_1203_, lean_object* v___y_1204_, lean_object* v___y_1205_, lean_object* v___y_1206_, lean_object* v___y_1207_, lean_object* v___y_1208_, lean_object* v___y_1209_){
_start:
{
lean_object* v_res_1210_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14_spec__25(v_fn_1200_, v_fvars_1201_, v_a_1202_, v___y_1203_, v___y_1204_, v___y_1205_, v___y_1206_, v___y_1207_, v___y_1208_);
v_res_1210_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1210_, 0, _res.v0);
}
lean_dec(v___y_1208_);
lean_dec_ref(v___y_1207_);
lean_dec(v___y_1206_);
lean_dec_ref(v___y_1205_);
lean_dec(v___y_1204_);
lean_dec(v___y_1203_);
return v_res_1210_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27___boxed(lean_object* v_fn_1211_, lean_object* v_fvars_1212_, lean_object* v_a_1213_, lean_object* v___y_1214_, lean_object* v___y_1215_, lean_object* v___y_1216_, lean_object* v___y_1217_, lean_object* v___y_1218_, lean_object* v___y_1219_, lean_object* v___y_1220_){
_start:
{
lean_object* v_res_1221_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27(v_fn_1211_, v_fvars_1212_, v_a_1213_, v___y_1214_, v___y_1215_, v___y_1216_, v___y_1217_, v___y_1218_, v___y_1219_);
v_res_1221_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1221_, 0, _res.v0);
}
lean_dec(v___y_1219_);
lean_dec_ref(v___y_1218_);
lean_dec(v___y_1217_);
lean_dec_ref(v___y_1216_);
lean_dec(v___y_1215_);
lean_dec(v___y_1214_);
return v_res_1221_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8___boxed(lean_object* v_fn_1222_, lean_object* v_e_1223_, lean_object* v_a_1224_, lean_object* v___y_1225_, lean_object* v___y_1226_, lean_object* v___y_1227_, lean_object* v___y_1228_, lean_object* v___y_1229_, lean_object* v___y_1230_){
_start:
{
lean_object* v_res_1231_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8(v_fn_1222_, v_e_1223_, v_a_1224_, v___y_1225_, v___y_1226_, v___y_1227_, v___y_1228_, v___y_1229_);
v_res_1231_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1231_, 0, _res.v0);
}
lean_dec(v___y_1229_);
lean_dec_ref(v___y_1228_);
lean_dec(v___y_1227_);
lean_dec_ref(v___y_1226_);
lean_dec(v___y_1225_);
lean_dec(v_a_1224_);
return v_res_1231_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___lam__0(lean_object* v_00_u03b1_1232_, lean_object* v_x_1233_, lean_object* v___y_1234_, lean_object* v___y_1235_, lean_object* v___y_1236_, lean_object* v___y_1237_, lean_object* v___y_1238_){
_start:
{
lean_object* v___x_1240_; uint8_t v_tag_1241_; 
v___x_1240_ = lean_apply_1(v_x_1233_, lean_box(0));
v_tag_1241_ = 0;
struct lean_results_1 _res = {v___x_1240_, v_tag_1241_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___lam__0___boxed(lean_object* v_00_u03b1_1242_, lean_object* v_x_1243_, lean_object* v___y_1244_, lean_object* v___y_1245_, lean_object* v___y_1246_, lean_object* v___y_1247_, lean_object* v___y_1248_, lean_object* v___y_1249_){
_start:
{
lean_object* v_res_1250_; 
{
struct lean_results_1 _res = l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___lam__0(v_00_u03b1_1242_, v_x_1243_, v___y_1244_, v___y_1245_, v___y_1246_, v___y_1247_, v___y_1248_);
v_res_1250_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1250_, 0, _res.v0);
}
lean_dec(v___y_1248_);
lean_dec_ref(v___y_1247_);
lean_dec(v___y_1246_);
lean_dec_ref(v___y_1245_);
lean_dec(v___y_1244_);
return v_res_1250_;
}
}
static lean_object* _init_l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___closed__0(void){
_start:
{
lean_object* v___x_1251_; lean_object* v___x_1252_; lean_object* v___x_1253_; 
v___x_1251_ = lean_box(0);
v___x_1252_ = lean_unsigned_to_nat(16u);
v___x_1253_ = lean_mk_array(v___x_1252_, v___x_1251_);
return v___x_1253_;
}
}
static lean_object* _init_l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___closed__1(void){
_start:
{
lean_object* v___x_1254_; lean_object* v___x_1255_; lean_object* v___x_1256_; 
v___x_1254_ = lean_obj_once(&l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___closed__0, &l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___closed__0_once, _init_l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___closed__0);
v___x_1255_ = lean_unsigned_to_nat(0u);
v___x_1256_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1256_, 0, v___x_1255_);
lean_ctor_set(v___x_1256_, 1, v___x_1254_);
return v___x_1256_;
}
}
static lean_object* _init_l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___closed__2(void){
_start:
{
lean_object* v___x_1257_; lean_object* v___x_1258_; 
v___x_1257_ = lean_obj_once(&l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___closed__1, &l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___closed__1_once, _init_l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___closed__1);
v___x_1258_ = lean_alloc_closure((void*)(l_ST_Prim_mkRef___boxed), 4, 3);
lean_closure_set(v___x_1258_, 0, lean_box(0));
lean_closure_set(v___x_1258_, 1, lean_box(0));
lean_closure_set(v___x_1258_, 2, v___x_1257_);
return v___x_1258_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5(lean_object* v_input_1259_, lean_object* v_fn_1260_, lean_object* v___y_1261_, lean_object* v___y_1262_, lean_object* v___y_1263_, lean_object* v___y_1264_, lean_object* v___y_1265_){
_start:
{
lean_object* v___x_1267_; lean_object* v___y_1268_; uint8_t v___y_1269_; lean_object* v___y_1270_; uint8_t v___y_1271_; 
v___x_1267_ = lean_obj_once(&l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___closed__2, &l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___closed__2_once, _init_l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___closed__2);
{
struct lean_results_1 _res = l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___lam__0(lean_box(0), v___x_1267_, v___y_1261_, v___y_1262_, v___y_1263_, v___y_1264_, v___y_1265_);
v___y_1268_ = _res.v0;
v___y_1269_ = _res.v1;
}
{
struct lean_results_1 _res = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8(v_fn_1260_, v_input_1259_, v___y_1268_, v___y_1261_, v___y_1262_, v___y_1263_, v___y_1264_, v___y_1265_);
v___y_1270_ = _res.v0;
v___y_1271_ = _res.v1;
}
if (v___y_1271_ == 0)
{
lean_object* v___x_1272_; lean_object* v___y_1273_; uint8_t v___y_1274_; uint8_t v_tag_1275_; 
v___x_1272_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_1272_, 0, lean_box(0));
lean_closure_set(v___x_1272_, 1, lean_box(0));
lean_closure_set(v___x_1272_, 2, v___y_1268_);
{
struct lean_results_1 _res = l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___lam__0(lean_box(0), v___x_1272_, v___y_1261_, v___y_1262_, v___y_1263_, v___y_1264_, v___y_1265_);
v___y_1273_ = _res.v0;
v___y_1274_ = _res.v1;
}
lean_dec(v___y_1273_);
v_tag_1275_ = 0;
struct lean_results_1 _res = {v___y_1270_, v_tag_1275_};
return _res;
}
else
{
lean_dec(v___y_1268_);
struct lean_results_1 _res = {v___y_1270_, v___y_1271_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___boxed(lean_object* v_input_1276_, lean_object* v_fn_1277_, lean_object* v___y_1278_, lean_object* v___y_1279_, lean_object* v___y_1280_, lean_object* v___y_1281_, lean_object* v___y_1282_, lean_object* v___y_1283_){
_start:
{
lean_object* v_res_1284_; 
{
struct lean_results_1 _res = l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5(v_input_1276_, v_fn_1277_, v___y_1278_, v___y_1279_, v___y_1280_, v___y_1281_, v___y_1282_);
v_res_1284_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1284_, 0, _res.v0);
}
lean_dec(v___y_1282_);
lean_dec_ref(v___y_1281_);
lean_dec(v___y_1280_);
lean_dec_ref(v___y_1279_);
lean_dec(v___y_1278_);
return v_res_1284_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4(lean_object* v_input_1285_, lean_object* v_fn_1286_, lean_object* v___y_1287_, lean_object* v___y_1288_, lean_object* v___y_1289_, lean_object* v___y_1290_, lean_object* v___y_1291_){
_start:
{
lean_object* v___f_1293_; 
v___f_1293_ = lean_alloc_closure((void*)(l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4___lam__0___boxed), 8, 1);
lean_closure_set(v___f_1293_, 0, v_fn_1286_);
return l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5(v_input_1285_, v___f_1293_, v___y_1287_, v___y_1288_, v___y_1289_, v___y_1290_, v___y_1291_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4___boxed(lean_object* v_input_1296_, lean_object* v_fn_1297_, lean_object* v___y_1298_, lean_object* v___y_1299_, lean_object* v___y_1300_, lean_object* v___y_1301_, lean_object* v___y_1302_, lean_object* v___y_1303_){
_start:
{
lean_object* v_res_1304_; 
{
struct lean_results_1 _res = l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4(v_input_1296_, v_fn_1297_, v___y_1298_, v___y_1299_, v___y_1300_, v___y_1301_, v___y_1302_);
v_res_1304_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1304_, 0, _res.v0);
}
lean_dec(v___y_1302_);
lean_dec_ref(v___y_1301_);
lean_dec(v___y_1300_);
lean_dec_ref(v___y_1299_);
lean_dec(v___y_1298_);
return v_res_1304_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5_spec__7(lean_object* v_fn_1305_, lean_object* v_x_1306_, lean_object* v_x_1307_, lean_object* v___y_1308_, lean_object* v___y_1309_, lean_object* v___y_1310_, lean_object* v___y_1311_, lean_object* v___y_1312_){
_start:
{
if (!lean_is_scalar(v_x_1307_))
{
lean_object* v_head_1315_; lean_object* v_tail_1316_; lean_object* v_type_1317_; lean_object* v___y_1318_; uint8_t v___y_1319_; 
v_head_1315_ = lean_ctor_get(v_x_1307_, 0);
lean_inc(v_head_1315_);
v_tail_1316_ = lean_ctor_get(v_x_1307_, 1);
lean_inc(v_tail_1316_);
lean_dec_ref_known(v_x_1307_, 2);
v_type_1317_ = lean_ctor_get(v_head_1315_, 1);
lean_inc_ref(v_type_1317_);
lean_dec(v_head_1315_);
lean_inc_ref(v_fn_1305_);
{
struct lean_results_1 _res = l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4(v_type_1317_, v_fn_1305_, v___y_1308_, v___y_1309_, v___y_1310_, v___y_1311_, v___y_1312_);
v___y_1318_ = _res.v0;
v___y_1319_ = _res.v1;
}
if (v___y_1319_ == 0)
{
v_x_1306_ = v___y_1318_;
v_x_1307_ = v_tail_1316_;
goto _start;
}
else
{
lean_dec(v_tail_1316_);
lean_dec_ref(v_fn_1305_);
struct lean_results_1 _res = {v___y_1318_, v___y_1319_};
return _res;
}
}
else
{
uint8_t v_tag_1314_; 
lean_dec_ref(v_fn_1305_);
v_tag_1314_ = 0;
struct lean_results_1 _res = {v_x_1306_, v_tag_1314_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5_spec__7___boxed(lean_object* v_fn_1322_, lean_object* v_x_1323_, lean_object* v_x_1324_, lean_object* v___y_1325_, lean_object* v___y_1326_, lean_object* v___y_1327_, lean_object* v___y_1328_, lean_object* v___y_1329_, lean_object* v___y_1330_){
_start:
{
lean_object* v_res_1331_; 
{
struct lean_results_1 _res = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5_spec__7(v_fn_1322_, v_x_1323_, v_x_1324_, v___y_1325_, v___y_1326_, v___y_1327_, v___y_1328_, v___y_1329_);
v_res_1331_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1331_, 0, _res.v0);
}
lean_dec(v___y_1329_);
lean_dec_ref(v___y_1328_);
lean_dec(v___y_1327_);
lean_dec_ref(v___y_1326_);
lean_dec(v___y_1325_);
return v_res_1331_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5_spec__9(lean_object* v_fn_1332_, lean_object* v_x_1333_, lean_object* v_x_1334_, lean_object* v___y_1335_, lean_object* v___y_1336_, lean_object* v___y_1337_, lean_object* v___y_1338_, lean_object* v___y_1339_){
_start:
{
if (!lean_is_scalar(v_x_1334_))
{
lean_object* v_head_1342_; lean_object* v_tail_1343_; lean_object* v_type_1344_; lean_object* v_ctors_1345_; lean_object* v___y_1346_; uint8_t v___y_1347_; 
v_head_1342_ = lean_ctor_get(v_x_1334_, 0);
lean_inc(v_head_1342_);
v_tail_1343_ = lean_ctor_get(v_x_1334_, 1);
lean_inc(v_tail_1343_);
lean_dec_ref_known(v_x_1334_, 2);
v_type_1344_ = lean_ctor_get(v_head_1342_, 1);
lean_inc_ref(v_type_1344_);
v_ctors_1345_ = lean_ctor_get(v_head_1342_, 2);
lean_inc(v_ctors_1345_);
lean_dec(v_head_1342_);
lean_inc_ref(v_fn_1332_);
{
struct lean_results_1 _res = l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4(v_type_1344_, v_fn_1332_, v___y_1335_, v___y_1336_, v___y_1337_, v___y_1338_, v___y_1339_);
v___y_1346_ = _res.v0;
v___y_1347_ = _res.v1;
}
if (v___y_1347_ == 0)
{
lean_object* v___y_1348_; uint8_t v___y_1349_; 
lean_inc_ref(v_fn_1332_);
{
struct lean_results_1 _res = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5_spec__7(v_fn_1332_, v___y_1346_, v_ctors_1345_, v___y_1335_, v___y_1336_, v___y_1337_, v___y_1338_, v___y_1339_);
v___y_1348_ = _res.v0;
v___y_1349_ = _res.v1;
}
if (v___y_1349_ == 0)
{
v_x_1333_ = v___y_1348_;
v_x_1334_ = v_tail_1343_;
goto _start;
}
else
{
lean_dec(v_tail_1343_);
lean_dec_ref(v_fn_1332_);
struct lean_results_1 _res = {v___y_1348_, v___y_1349_};
return _res;
}
}
else
{
lean_dec(v_ctors_1345_);
lean_dec(v_tail_1343_);
lean_dec_ref(v_fn_1332_);
struct lean_results_1 _res = {v___y_1346_, v___y_1347_};
return _res;
}
}
else
{
uint8_t v_tag_1341_; 
lean_dec_ref(v_fn_1332_);
v_tag_1341_ = 0;
struct lean_results_1 _res = {v_x_1333_, v_tag_1341_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5_spec__9___boxed(lean_object* v_fn_1352_, lean_object* v_x_1353_, lean_object* v_x_1354_, lean_object* v___y_1355_, lean_object* v___y_1356_, lean_object* v___y_1357_, lean_object* v___y_1358_, lean_object* v___y_1359_, lean_object* v___y_1360_){
_start:
{
lean_object* v_res_1361_; 
{
struct lean_results_1 _res = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5_spec__9(v_fn_1352_, v_x_1353_, v_x_1354_, v___y_1355_, v___y_1356_, v___y_1357_, v___y_1358_, v___y_1359_);
v_res_1361_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1361_, 0, _res.v0);
}
lean_dec(v___y_1359_);
lean_dec_ref(v___y_1358_);
lean_dec(v___y_1357_);
lean_dec_ref(v___y_1356_);
lean_dec(v___y_1355_);
return v_res_1361_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5_spec__8(lean_object* v_fn_1362_, lean_object* v_x_1363_, lean_object* v_x_1364_, lean_object* v___y_1365_, lean_object* v___y_1366_, lean_object* v___y_1367_, lean_object* v___y_1368_, lean_object* v___y_1369_){
_start:
{
if (!lean_is_scalar(v_x_1364_))
{
lean_object* v_head_1372_; lean_object* v_toConstantVal_1373_; lean_object* v_tail_1374_; lean_object* v_value_1375_; lean_object* v_type_1376_; lean_object* v___y_1377_; uint8_t v___y_1378_; 
v_head_1372_ = lean_ctor_get(v_x_1364_, 0);
lean_inc(v_head_1372_);
v_toConstantVal_1373_ = lean_ctor_get(v_head_1372_, 0);
lean_inc_ref(v_toConstantVal_1373_);
v_tail_1374_ = lean_ctor_get(v_x_1364_, 1);
lean_inc(v_tail_1374_);
lean_dec_ref_known(v_x_1364_, 2);
v_value_1375_ = lean_ctor_get(v_head_1372_, 1);
lean_inc_ref(v_value_1375_);
lean_dec(v_head_1372_);
v_type_1376_ = lean_ctor_get(v_toConstantVal_1373_, 2);
lean_inc_ref(v_type_1376_);
lean_dec_ref(v_toConstantVal_1373_);
lean_inc_ref(v_fn_1362_);
{
struct lean_results_1 _res = l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4(v_type_1376_, v_fn_1362_, v___y_1365_, v___y_1366_, v___y_1367_, v___y_1368_, v___y_1369_);
v___y_1377_ = _res.v0;
v___y_1378_ = _res.v1;
}
if (v___y_1378_ == 0)
{
lean_object* v___y_1379_; uint8_t v___y_1380_; 
lean_dec(v___y_1377_);
lean_inc_ref(v_fn_1362_);
{
struct lean_results_1 _res = l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4(v_value_1375_, v_fn_1362_, v___y_1365_, v___y_1366_, v___y_1367_, v___y_1368_, v___y_1369_);
v___y_1379_ = _res.v0;
v___y_1380_ = _res.v1;
}
if (v___y_1380_ == 0)
{
v_x_1363_ = v___y_1379_;
v_x_1364_ = v_tail_1374_;
goto _start;
}
else
{
lean_dec(v_tail_1374_);
lean_dec_ref(v_fn_1362_);
struct lean_results_1 _res = {v___y_1379_, v___y_1380_};
return _res;
}
}
else
{
lean_dec_ref(v_value_1375_);
lean_dec(v_tail_1374_);
lean_dec_ref(v_fn_1362_);
struct lean_results_1 _res = {v___y_1377_, v___y_1378_};
return _res;
}
}
else
{
uint8_t v_tag_1371_; 
lean_dec_ref(v_fn_1362_);
v_tag_1371_ = 0;
struct lean_results_1 _res = {v_x_1363_, v_tag_1371_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5_spec__8___boxed(lean_object* v_fn_1383_, lean_object* v_x_1384_, lean_object* v_x_1385_, lean_object* v___y_1386_, lean_object* v___y_1387_, lean_object* v___y_1388_, lean_object* v___y_1389_, lean_object* v___y_1390_, lean_object* v___y_1391_){
_start:
{
lean_object* v_res_1392_; 
{
struct lean_results_1 _res = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5_spec__8(v_fn_1383_, v_x_1384_, v_x_1385_, v___y_1386_, v___y_1387_, v___y_1388_, v___y_1389_, v___y_1390_);
v_res_1392_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1392_, 0, _res.v0);
}
lean_dec(v___y_1390_);
lean_dec_ref(v___y_1389_);
lean_dec(v___y_1388_);
lean_dec_ref(v___y_1387_);
lean_dec(v___y_1386_);
return v_res_1392_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5(lean_object* v_fn_1393_, lean_object* v_d_1394_, lean_object* v_a_1395_, lean_object* v___y_1396_, lean_object* v___y_1397_, lean_object* v___y_1398_, lean_object* v___y_1399_, lean_object* v___y_1400_){
_start:
{
switch(lean_obj_tag(v_d_1394_))
{
case 0:
{
lean_object* v_val_1402_; lean_object* v_toConstantVal_1403_; lean_object* v_type_1404_; 
v_val_1402_ = lean_ctor_get(v_d_1394_, 0);
lean_inc_ref(v_val_1402_);
lean_dec_ref_known(v_d_1394_, 1);
v_toConstantVal_1403_ = lean_ctor_get(v_val_1402_, 0);
lean_inc_ref(v_toConstantVal_1403_);
lean_dec_ref(v_val_1402_);
v_type_1404_ = lean_ctor_get(v_toConstantVal_1403_, 2);
lean_inc_ref(v_type_1404_);
lean_dec_ref(v_toConstantVal_1403_);
return l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4(v_type_1404_, v_fn_1393_, v___y_1396_, v___y_1397_, v___y_1398_, v___y_1399_, v___y_1400_);
}
case 4:
{
uint8_t v_tag_1407_; 
lean_dec_ref(v_fn_1393_);
v_tag_1407_ = 0;
struct lean_results_1 _res = {v_a_1395_, v_tag_1407_};
return _res;
}
case 5:
{
lean_object* v_defns_1408_; 
v_defns_1408_ = lean_ctor_get(v_d_1394_, 0);
lean_inc(v_defns_1408_);
lean_dec_ref_known(v_d_1394_, 1);
return l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5_spec__8(v_fn_1393_, v_a_1395_, v_defns_1408_, v___y_1396_, v___y_1397_, v___y_1398_, v___y_1399_, v___y_1400_);
}
case 6:
{
lean_object* v_types_1411_; 
v_types_1411_ = lean_ctor_get(v_d_1394_, 2);
lean_inc(v_types_1411_);
lean_dec_ref_known(v_d_1394_, 3);
return l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5_spec__9(v_fn_1393_, v_a_1395_, v_types_1411_, v___y_1396_, v___y_1397_, v___y_1398_, v___y_1399_, v___y_1400_);
}
default: 
{
lean_object* v_val_1414_; lean_object* v_toConstantVal_1415_; lean_object* v_value_1416_; lean_object* v_type_1417_; lean_object* v___y_1418_; uint8_t v___y_1419_; 
v_val_1414_ = lean_ctor_get(v_d_1394_, 0);
lean_inc_ref(v_val_1414_);
lean_dec(v_d_1394_);
v_toConstantVal_1415_ = lean_ctor_get(v_val_1414_, 0);
lean_inc_ref(v_toConstantVal_1415_);
v_value_1416_ = lean_ctor_get(v_val_1414_, 1);
lean_inc_ref(v_value_1416_);
lean_dec_ref(v_val_1414_);
v_type_1417_ = lean_ctor_get(v_toConstantVal_1415_, 2);
lean_inc_ref(v_type_1417_);
lean_dec_ref(v_toConstantVal_1415_);
lean_inc_ref(v_fn_1393_);
{
struct lean_results_1 _res = l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4(v_type_1417_, v_fn_1393_, v___y_1396_, v___y_1397_, v___y_1398_, v___y_1399_, v___y_1400_);
v___y_1418_ = _res.v0;
v___y_1419_ = _res.v1;
}
if (v___y_1419_ == 0)
{
lean_dec(v___y_1418_);
return l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4(v_value_1416_, v_fn_1393_, v___y_1396_, v___y_1397_, v___y_1398_, v___y_1399_, v___y_1400_);
}
else
{
lean_dec_ref(v_value_1416_);
lean_dec_ref(v_fn_1393_);
struct lean_results_1 _res = {v___y_1418_, v___y_1419_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5___boxed(lean_object* v_fn_1422_, lean_object* v_d_1423_, lean_object* v_a_1424_, lean_object* v___y_1425_, lean_object* v___y_1426_, lean_object* v___y_1427_, lean_object* v___y_1428_, lean_object* v___y_1429_, lean_object* v___y_1430_){
_start:
{
lean_object* v_res_1431_; 
{
struct lean_results_1 _res = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5(v_fn_1422_, v_d_1423_, v_a_1424_, v___y_1425_, v___y_1426_, v___y_1427_, v___y_1428_, v___y_1429_);
v_res_1431_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1431_, 0, _res.v0);
}
lean_dec(v___y_1429_);
lean_dec_ref(v___y_1428_);
lean_dec(v___y_1427_);
lean_dec_ref(v___y_1426_);
lean_dec(v___y_1425_);
return v_res_1431_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3(lean_object* v_decl_1432_, lean_object* v_fn_1433_, lean_object* v___y_1434_, lean_object* v___y_1435_, lean_object* v___y_1436_, lean_object* v___y_1437_, lean_object* v___y_1438_){
_start:
{
lean_object* v___x_1440_; 
v___x_1440_ = lean_box(0);
return l_Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5(v_fn_1433_, v_decl_1432_, v___x_1440_, v___y_1434_, v___y_1435_, v___y_1436_, v___y_1437_, v___y_1438_);
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3___boxed(lean_object* v_decl_1443_, lean_object* v_fn_1444_, lean_object* v___y_1445_, lean_object* v___y_1446_, lean_object* v___y_1447_, lean_object* v___y_1448_, lean_object* v___y_1449_, lean_object* v___y_1450_){
_start:
{
lean_object* v_res_1451_; 
{
struct lean_results_1 _res = l_Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3(v_decl_1443_, v_fn_1444_, v___y_1445_, v___y_1446_, v___y_1447_, v___y_1448_, v___y_1449_);
v_res_1451_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1451_, 0, _res.v0);
}
lean_dec(v___y_1449_);
lean_dec_ref(v___y_1448_);
lean_dec(v___y_1447_);
lean_dec_ref(v___y_1446_);
lean_dec(v___y_1445_);
return v_res_1451_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__2(void){
_start:
{
lean_object* v___x_1455_; lean_object* v___x_1456_; 
v___x_1455_ = lean_obj_once(&l_Lean_snapshotEnvLinterOptions___closed__0, &l_Lean_snapshotEnvLinterOptions___closed__0_once, _init_l_Lean_snapshotEnvLinterOptions___closed__0);
v___x_1456_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1456_, 0, v___x_1455_);
return v___x_1456_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__3(void){
_start:
{
lean_object* v___x_1457_; lean_object* v___x_1458_; lean_object* v___x_1459_; lean_object* v___x_1460_; 
v___x_1457_ = lean_box(1);
v___x_1458_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__3);
v___x_1459_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__2, &l_Lean_warnIfUsesSorry___closed__2_once, _init_l_Lean_warnIfUsesSorry___closed__2);
v___x_1460_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1460_, 0, v___x_1459_);
lean_ctor_set(v___x_1460_, 1, v___x_1458_);
lean_ctor_set(v___x_1460_, 2, v___x_1457_);
return v___x_1460_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__4(void){
_start:
{
lean_object* v___x_1461_; lean_object* v___x_1462_; lean_object* v___x_1463_; 
v___x_1461_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__2, &l_Lean_warnIfUsesSorry___closed__2_once, _init_l_Lean_warnIfUsesSorry___closed__2);
v___x_1462_ = lean_unsigned_to_nat(0u);
v___x_1463_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_1463_, 0, v___x_1462_);
lean_ctor_set(v___x_1463_, 1, v___x_1462_);
lean_ctor_set(v___x_1463_, 2, v___x_1462_);
lean_ctor_set(v___x_1463_, 3, v___x_1462_);
lean_ctor_set(v___x_1463_, 4, v___x_1461_);
lean_ctor_set(v___x_1463_, 5, v___x_1461_);
lean_ctor_set(v___x_1463_, 6, v___x_1461_);
lean_ctor_set(v___x_1463_, 7, v___x_1461_);
lean_ctor_set(v___x_1463_, 8, v___x_1461_);
lean_ctor_set(v___x_1463_, 9, v___x_1461_);
lean_ctor_set(v___x_1463_, 10, v___x_1461_);
return v___x_1463_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__5(void){
_start:
{
lean_object* v___x_1464_; 
v___x_1464_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1_spec__1___redArg();
return v___x_1464_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__6(void){
_start:
{
lean_object* v___x_1465_; lean_object* v___x_1466_; 
v___x_1465_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__2, &l_Lean_warnIfUsesSorry___closed__2_once, _init_l_Lean_warnIfUsesSorry___closed__2);
v___x_1466_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1466_, 0, v___x_1465_);
lean_ctor_set(v___x_1466_, 1, v___x_1465_);
return v___x_1466_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__7(void){
_start:
{
lean_object* v___x_1467_; lean_object* v___x_1468_; lean_object* v___x_1469_; 
v___x_1467_ = lean_unsigned_to_nat(0u);
v___x_1468_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__2, &l_Lean_warnIfUsesSorry___closed__2_once, _init_l_Lean_warnIfUsesSorry___closed__2);
v___x_1469_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1469_, 0, v___x_1468_);
lean_ctor_set(v___x_1469_, 1, v___x_1468_);
lean_ctor_set(v___x_1469_, 2, v___x_1467_);
return v___x_1469_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__8(void){
_start:
{
lean_object* v___x_1470_; lean_object* v___x_1471_; 
v___x_1470_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___closed__0);
v___x_1471_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1471_, 0, v___x_1470_);
lean_ctor_set(v___x_1471_, 1, v___x_1470_);
return v___x_1471_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__9(void){
_start:
{
lean_object* v___x_1472_; lean_object* v___x_1473_; lean_object* v___x_1474_; lean_object* v___x_1475_; lean_object* v___x_1476_; lean_object* v___x_1477_; lean_object* v___x_1478_; 
v___x_1472_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___closed__0);
v___x_1473_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__8, &l_Lean_warnIfUsesSorry___closed__8_once, _init_l_Lean_warnIfUsesSorry___closed__8);
v___x_1474_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__7, &l_Lean_warnIfUsesSorry___closed__7_once, _init_l_Lean_warnIfUsesSorry___closed__7);
v___x_1475_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__6, &l_Lean_warnIfUsesSorry___closed__6_once, _init_l_Lean_warnIfUsesSorry___closed__6);
v___x_1476_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__2, &l_Lean_warnIfUsesSorry___closed__2_once, _init_l_Lean_warnIfUsesSorry___closed__2);
v___x_1477_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__5, &l_Lean_warnIfUsesSorry___closed__5_once, _init_l_Lean_warnIfUsesSorry___closed__5);
v___x_1478_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_1478_, 0, v___x_1477_);
lean_ctor_set(v___x_1478_, 1, v___x_1476_);
lean_ctor_set(v___x_1478_, 2, v___x_1475_);
lean_ctor_set(v___x_1478_, 3, v___x_1476_);
lean_ctor_set(v___x_1478_, 4, v___x_1476_);
lean_ctor_set(v___x_1478_, 5, v___x_1476_);
lean_ctor_set(v___x_1478_, 6, v___x_1474_);
lean_ctor_set(v___x_1478_, 7, v___x_1473_);
lean_ctor_set(v___x_1478_, 8, v___x_1472_);
return v___x_1478_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__10(void){
_start:
{
lean_object* v___x_1479_; lean_object* v___x_1480_; 
v___x_1479_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__2, &l_Lean_warnIfUsesSorry___closed__2_once, _init_l_Lean_warnIfUsesSorry___closed__2);
v___x_1480_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1480_, 0, v___x_1479_);
lean_ctor_set(v___x_1480_, 1, v___x_1479_);
lean_ctor_set(v___x_1480_, 2, v___x_1479_);
lean_ctor_set(v___x_1480_, 3, v___x_1479_);
lean_ctor_set(v___x_1480_, 4, v___x_1479_);
return v___x_1480_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__11(void){
_start:
{
lean_object* v___x_1481_; lean_object* v___x_1482_; lean_object* v___x_1483_; lean_object* v___x_1484_; lean_object* v___x_1485_; lean_object* v___x_1486_; 
v___x_1481_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__10, &l_Lean_warnIfUsesSorry___closed__10_once, _init_l_Lean_warnIfUsesSorry___closed__10);
v___x_1482_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__3);
v___x_1483_ = lean_box(1);
v___x_1484_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__9, &l_Lean_warnIfUsesSorry___closed__9_once, _init_l_Lean_warnIfUsesSorry___closed__9);
v___x_1485_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__4, &l_Lean_warnIfUsesSorry___closed__4_once, _init_l_Lean_warnIfUsesSorry___closed__4);
v___x_1486_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1486_, 0, v___x_1485_);
lean_ctor_set(v___x_1486_, 1, v___x_1484_);
lean_ctor_set(v___x_1486_, 2, v___x_1483_);
lean_ctor_set(v___x_1486_, 3, v___x_1482_);
lean_ctor_set(v___x_1486_, 4, v___x_1481_);
return v___x_1486_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__15(void){
_start:
{
lean_object* v___x_1491_; lean_object* v___x_1492_; 
v___x_1491_ = ((lean_object*)(l_Lean_warnIfUsesSorry___closed__14));
v___x_1492_ = l_Lean_stringToMessageData(v___x_1491_);
return v___x_1492_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__17(void){
_start:
{
lean_object* v___x_1494_; lean_object* v___x_1495_; 
v___x_1494_ = ((lean_object*)(l_Lean_warnIfUsesSorry___closed__16));
v___x_1495_ = l_Lean_stringToMessageData(v___x_1494_);
return v___x_1495_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__19(void){
_start:
{
lean_object* v___x_1497_; lean_object* v___x_1498_; 
v___x_1497_ = ((lean_object*)(l_Lean_warnIfUsesSorry___closed__18));
v___x_1498_ = l_Lean_stringToMessageData(v___x_1497_);
return v___x_1498_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__20(void){
_start:
{
lean_object* v___x_1499_; lean_object* v___x_1500_; lean_object* v___x_1501_; 
v___x_1499_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__19, &l_Lean_warnIfUsesSorry___closed__19_once, _init_l_Lean_warnIfUsesSorry___closed__19);
v___x_1500_ = ((lean_object*)(l_Lean_warnIfUsesSorry___closed__13));
v___x_1501_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_1501_, 0, v___x_1500_);
lean_ctor_set(v___x_1501_, 1, v___x_1499_);
return v___x_1501_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_warnIfUsesSorry(lean_object* v_decl_1505_, lean_object* v_a_1506_, lean_object* v_a_1507_){
_start:
{
lean_object* v___x_1509_; lean_object* v___x_1510_; uint8_t v___x_1511_; 
v___x_1509_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_1506_);
v___x_1510_ = l_Lean_warn_sorry;
v___x_1511_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v___x_1509_, v___x_1510_);
lean_dec_ref(v___x_1509_);
if (v___x_1511_ == 0)
{
lean_object* v___x_1512_; uint8_t v_tag_1513_; 
lean_dec(v_decl_1505_);
v___x_1512_ = lean_box(0);
v_tag_1513_ = 0;
struct lean_results_1 _res = {v___x_1512_, v_tag_1513_};
return _res;
}
else
{
lean_object* v___f_1514_; lean_object* v___x_1515_; lean_object* v___x_1516_; lean_object* v_messages_1520_; uint8_t v___x_1521_; 
v___f_1514_ = ((lean_object*)(l_Lean_warnIfUsesSorry___closed__0));
v___x_1515_ = lean_box(1);
v___x_1516_ = lean_st_ref_get(v_a_1507_);
v_messages_1520_ = lean_ctor_get(v___x_1516_, 7);
lean_inc_ref(v_messages_1520_);
lean_dec(v___x_1516_);
v___x_1521_ = l_Lean_MessageLog_hasErrors(v_messages_1520_);
lean_dec_ref(v_messages_1520_);
if (v___x_1521_ == 0)
{
uint8_t v___x_1522_; 
v___x_1522_ = l_Lean_Declaration_hasSorry(v_decl_1505_);
if (v___x_1522_ == 0)
{
lean_dec(v_decl_1505_);
goto v___jp_1517_;
}
else
{
lean_object* v___x_1523_; lean_object* v___x_1524_; uint8_t v___x_1525_; uint8_t v___x_1526_; uint8_t v___x_1527_; lean_object* v___x_1528_; uint64_t v___x_1529_; lean_object* v___x_1530_; lean_object* v___x_1531_; lean_object* v___x_1532_; lean_object* v___x_1533_; lean_object* v___x_1534_; lean_object* v___x_1535_; lean_object* v___x_1536_; lean_object* v___y_1537_; uint8_t v___y_1538_; 
v___x_1523_ = lean_unsigned_to_nat(0u);
v___x_1524_ = ((lean_object*)(l_Lean_warnIfUsesSorry___closed__1));
v___x_1525_ = 1;
v___x_1526_ = 0;
v___x_1527_ = 2;
v___x_1528_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v___x_1528_, 0, v___x_1521_);
lean_ctor_set_uint8(v___x_1528_, 1, v___x_1521_);
lean_ctor_set_uint8(v___x_1528_, 2, v___x_1521_);
lean_ctor_set_uint8(v___x_1528_, 3, v___x_1521_);
lean_ctor_set_uint8(v___x_1528_, 4, v___x_1521_);
lean_ctor_set_uint8(v___x_1528_, 5, v___x_1522_);
lean_ctor_set_uint8(v___x_1528_, 6, v___x_1522_);
lean_ctor_set_uint8(v___x_1528_, 7, v___x_1521_);
lean_ctor_set_uint8(v___x_1528_, 8, v___x_1522_);
lean_ctor_set_uint8(v___x_1528_, 9, v___x_1525_);
lean_ctor_set_uint8(v___x_1528_, 10, v___x_1526_);
lean_ctor_set_uint8(v___x_1528_, 11, v___x_1522_);
lean_ctor_set_uint8(v___x_1528_, 12, v___x_1522_);
lean_ctor_set_uint8(v___x_1528_, 13, v___x_1522_);
lean_ctor_set_uint8(v___x_1528_, 14, v___x_1527_);
lean_ctor_set_uint8(v___x_1528_, 15, v___x_1522_);
lean_ctor_set_uint8(v___x_1528_, 16, v___x_1522_);
lean_ctor_set_uint8(v___x_1528_, 17, v___x_1522_);
lean_ctor_set_uint8(v___x_1528_, 18, v___x_1522_);
lean_ctor_set_uint8(v___x_1528_, 19, v___x_1521_);
lean_ctor_set_uint8(v___x_1528_, 20, v___x_1522_);
v___x_1529_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_1528_);
v___x_1530_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_1530_, 0, v___x_1528_);
lean_ctor_set_uint64(v___x_1530_, sizeof(void*)*1, v___x_1529_);
v___x_1531_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__3, &l_Lean_warnIfUsesSorry___closed__3_once, _init_l_Lean_warnIfUsesSorry___closed__3);
v___x_1532_ = lean_box(0);
v___x_1533_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_1533_, 0, v___x_1530_);
lean_ctor_set(v___x_1533_, 1, v___x_1515_);
lean_ctor_set(v___x_1533_, 2, v___x_1531_);
lean_ctor_set(v___x_1533_, 3, v___x_1524_);
lean_ctor_set(v___x_1533_, 4, v___x_1532_);
lean_ctor_set(v___x_1533_, 5, v___x_1523_);
lean_ctor_set(v___x_1533_, 6, v___x_1532_);
lean_ctor_set_uint8(v___x_1533_, sizeof(void*)*7, v___x_1521_);
lean_ctor_set_uint8(v___x_1533_, sizeof(void*)*7 + 1, v___x_1521_);
lean_ctor_set_uint8(v___x_1533_, sizeof(void*)*7 + 2, v___x_1521_);
lean_ctor_set_uint8(v___x_1533_, sizeof(void*)*7 + 3, v___x_1511_);
v___x_1534_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__11, &l_Lean_warnIfUsesSorry___closed__11_once, _init_l_Lean_warnIfUsesSorry___closed__11);
v___x_1535_ = lean_st_mk_ref(v___x_1534_);
v___x_1536_ = lean_st_mk_ref(v___x_1524_);
{
struct lean_results_1 _res = l_Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3(v_decl_1505_, v___f_1514_, v___x_1536_, v___x_1533_, v___x_1535_, v_a_1506_, v_a_1507_);
v___y_1537_ = _res.v0;
v___y_1538_ = _res.v1;
}
lean_dec_ref_known(v___x_1533_, 7);
if (v___y_1538_ == 0)
{
lean_object* v___x_1539_; lean_object* v___x_1540_; lean_object* v_val_1542_; lean_object* v___x_1566_; size_t v_sz_1567_; size_t v___x_1568_; lean_object* v___x_1569_; lean_object* v_fst_1570_; 
lean_dec(v___y_1537_);
v___x_1539_ = lean_st_ref_get(v___x_1536_);
lean_dec(v___x_1536_);
v___x_1540_ = lean_st_ref_get(v___x_1535_);
lean_dec(v___x_1535_);
lean_dec(v___x_1540_);
v___x_1566_ = ((lean_object*)(l_Lean_warnIfUsesSorry___closed__21));
v_sz_1567_ = lean_array_size(v___x_1539_);
v___x_1568_ = ((size_t)0ULL);
v___x_1569_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_warnIfUsesSorry_spec__5(v___x_1539_, v_sz_1567_, v___x_1568_, v___x_1566_);
v_fst_1570_ = lean_ctor_get(v___x_1569_, 0);
lean_inc(v_fst_1570_);
lean_dec_ref(v___x_1569_);
if (!lean_is_scalar(v_fst_1570_))
{
lean_object* v_val_1571_; 
v_val_1571_ = lean_ctor_get(v_fst_1570_, 0);
lean_inc(v_val_1571_);
lean_dec_ref_known(v_fst_1570_, 1);
if (!lean_is_scalar(v_val_1571_))
{
lean_object* v_val_1572_; 
lean_dec(v___x_1539_);
v_val_1572_ = lean_ctor_get(v_val_1571_, 0);
lean_inc(v_val_1572_);
lean_dec_ref_known(v_val_1571_, 1);
v_val_1542_ = v_val_1572_;
goto v___jp_1541_;
}
else
{
goto v___jp_1559_;
}
}
else
{
goto v___jp_1559_;
}
v___jp_1541_:
{
lean_object* v_snd_1543_; lean_object* v___x_1545_; uint8_t v_isShared_1546_; uint8_t v_isSharedCheck_1557_; 
v_snd_1543_ = lean_ctor_get(v_val_1542_, 1);
v_isSharedCheck_1557_ = !lean_is_exclusive(v_val_1542_);
if (v_isSharedCheck_1557_ == 0)
{
lean_object* v_unused_1558_; 
v_unused_1558_ = lean_ctor_get(v_val_1542_, 0);
lean_dec(v_unused_1558_);
v___x_1545_ = v_val_1542_;
v_isShared_1546_ = v_isSharedCheck_1557_;
goto v_resetjp_1544_;
}
else
{
lean_inc(v_snd_1543_);
lean_dec(v_val_1542_);
v___x_1545_ = lean_box(0);
v_isShared_1546_ = v_isSharedCheck_1557_;
goto v_resetjp_1544_;
}
v_resetjp_1544_:
{
lean_object* v___x_1547_; lean_object* v___x_1548_; lean_object* v___x_1550_; 
v___x_1547_ = ((lean_object*)(l_Lean_warnIfUsesSorry___closed__13));
v___x_1548_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__15, &l_Lean_warnIfUsesSorry___closed__15_once, _init_l_Lean_warnIfUsesSorry___closed__15);
if (v_isShared_1546_ == 0)
{
lean_ctor_set_tag(v___x_1545_, 8);
lean_ctor_set(v___x_1545_, 0, v___x_1548_);
v___x_1550_ = v___x_1545_;
goto v_reusejp_1549_;
}
else
{
lean_object* v_reuseFailAlloc_1556_; 
v_reuseFailAlloc_1556_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1556_, 0, v___x_1548_);
lean_ctor_set(v_reuseFailAlloc_1556_, 1, v_snd_1543_);
v___x_1550_ = v_reuseFailAlloc_1556_;
goto v_reusejp_1549_;
}
v_reusejp_1549_:
{
lean_object* v___x_1551_; lean_object* v___x_1552_; lean_object* v___x_1553_; 
v___x_1551_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__17, &l_Lean_warnIfUsesSorry___closed__17_once, _init_l_Lean_warnIfUsesSorry___closed__17);
v___x_1552_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1552_, 0, v___x_1550_);
lean_ctor_set(v___x_1552_, 1, v___x_1551_);
v___x_1553_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_1553_, 0, v___x_1547_);
lean_ctor_set(v___x_1553_, 1, v___x_1552_);
return l_Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4(v___x_1553_, v_a_1506_, v_a_1507_);
}
}
}
v___jp_1559_:
{
lean_object* v___x_1560_; uint8_t v___x_1561_; 
v___x_1560_ = lean_array_get_size(v___x_1539_);
v___x_1561_ = lean_nat_dec_lt(v___x_1523_, v___x_1560_);
if (v___x_1561_ == 0)
{
lean_object* v___x_1562_; 
lean_dec(v___x_1539_);
v___x_1562_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__20, &l_Lean_warnIfUsesSorry___closed__20_once, _init_l_Lean_warnIfUsesSorry___closed__20);
return l_Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4(v___x_1562_, v_a_1506_, v_a_1507_);
}
else
{
lean_object* v___x_1565_; 
v___x_1565_ = lean_array_fget(v___x_1539_, v___x_1523_);
lean_dec(v___x_1539_);
v_val_1542_ = v___x_1565_;
goto v___jp_1541_;
}
}
}
else
{
lean_dec(v___x_1536_);
lean_dec(v___x_1535_);
struct lean_results_1 _res = {v___y_1537_, v___y_1538_};
return _res;
}
}
}
else
{
lean_dec(v_decl_1505_);
goto v___jp_1517_;
}
v___jp_1517_:
{
lean_object* v___x_1518_; uint8_t v_tag_1519_; 
v___x_1518_ = lean_box(0);
v_tag_1519_ = 0;
struct lean_results_1 _res = {v___x_1518_, v_tag_1519_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_warnIfUsesSorry___boxed(lean_object* v_decl_1573_, lean_object* v_a_1574_, lean_object* v_a_1575_, lean_object* v_a_1576_){
_start:
{
lean_object* v_res_1577_; 
{
struct lean_results_1 _res = l_Lean_warnIfUsesSorry(v_decl_1573_, v_a_1574_, v_a_1575_);
v_res_1577_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1577_, 0, _res.v0);
}
lean_dec(v_a_1575_);
lean_dec_ref(v_a_1574_);
return v_res_1577_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1_spec__1(lean_object* v_00_u03b2_1578_){
_start:
{
lean_object* v___x_1579_; 
v___x_1579_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__5, &l_Lean_warnIfUsesSorry___closed__5_once, _init_l_Lean_warnIfUsesSorry___closed__5);
return v___x_1579_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1___redArg(){
_start:
{
lean_object* v___x_1581_; 
v___x_1581_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__5, &l_Lean_warnIfUsesSorry___closed__5_once, _init_l_Lean_warnIfUsesSorry___closed__5);
return v___x_1581_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1___redArg___boxed(lean_object* v___dummy_1582_){
_start:
{
lean_object* v_res_1583_; 
v_res_1583_ = l_Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1___redArg();
return v_res_1583_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1(lean_object* v_00_u03b2_1584_){
_start:
{
lean_object* v___x_1585_; 
v___x_1585_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__5, &l_Lean_warnIfUsesSorry___closed__5_once, _init_l_Lean_warnIfUsesSorry___closed__5);
return v___x_1585_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11(lean_object* v_00_u03b2_1586_, lean_object* v_m_1587_, lean_object* v_a_1588_){
_start:
{
lean_object* v___x_1589_; 
v___x_1589_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11___redArg(v_m_1587_, v_a_1588_);
return v___x_1589_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11___boxed(lean_object* v_00_u03b2_1590_, lean_object* v_m_1591_, lean_object* v_a_1592_){
_start:
{
lean_object* v_res_1593_; 
v_res_1593_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11(v_00_u03b2_1590_, v_m_1591_, v_a_1592_);
lean_dec_ref(v_a_1592_);
lean_dec_ref(v_m_1591_);
return v_res_1593_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12(lean_object* v_00_u03b2_1594_, lean_object* v_m_1595_, lean_object* v_a_1596_, lean_object* v_b_1597_){
_start:
{
lean_object* v___x_1598_; 
v___x_1598_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12___redArg(v_m_1595_, v_a_1596_, v_b_1597_);
return v___x_1598_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11_spec__17(lean_object* v_00_u03b2_1599_, lean_object* v_a_1600_, lean_object* v_x_1601_){
_start:
{
lean_object* v___x_1602_; 
v___x_1602_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11_spec__17___redArg(v_a_1600_, v_x_1601_);
return v___x_1602_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11_spec__17___boxed(lean_object* v_00_u03b2_1603_, lean_object* v_a_1604_, lean_object* v_x_1605_){
_start:
{
lean_object* v_res_1606_; 
v_res_1606_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11_spec__17(v_00_u03b2_1603_, v_a_1604_, v_x_1605_);
lean_dec(v_x_1605_);
lean_dec_ref(v_a_1604_);
return v_res_1606_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__19(lean_object* v_00_u03b2_1607_, lean_object* v_a_1608_, lean_object* v_x_1609_){
_start:
{
uint8_t v___x_1610_; 
v___x_1610_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__19___redArg(v_a_1608_, v_x_1609_);
return v___x_1610_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__19___boxed(lean_object* v_00_u03b2_1611_, lean_object* v_a_1612_, lean_object* v_x_1613_){
_start:
{
uint8_t v_res_1614_; lean_object* v_r_1615_; 
v_res_1614_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__19(v_00_u03b2_1611_, v_a_1612_, v_x_1613_);
lean_dec(v_x_1613_);
lean_dec_ref(v_a_1612_);
v_r_1615_ = lean_box(v_res_1614_);
return v_r_1615_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__20(lean_object* v_00_u03b2_1616_, lean_object* v_data_1617_){
_start:
{
lean_object* v___x_1618_; 
v___x_1618_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__20___redArg(v_data_1617_);
return v___x_1618_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__21(lean_object* v_00_u03b2_1619_, lean_object* v_a_1620_, lean_object* v_b_1621_, lean_object* v_x_1622_){
_start:
{
lean_object* v___x_1623_; 
v___x_1623_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__21___redArg(v_a_1620_, v_b_1621_, v_x_1622_);
return v___x_1623_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23_spec__25(lean_object* v_00_u03b1_1624_, lean_object* v_name_1625_, uint8_t v_bi_1626_, lean_object* v_type_1627_, lean_object* v_k_1628_, uint8_t v_kind_1629_, lean_object* v___y_1630_, lean_object* v___y_1631_, lean_object* v___y_1632_, lean_object* v___y_1633_, lean_object* v___y_1634_, lean_object* v___y_1635_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23_spec__25___redArg(v_name_1625_, v_bi_1626_, v_type_1627_, v_k_1628_, v_kind_1629_, v___y_1630_, v___y_1631_, v___y_1632_, v___y_1633_, v___y_1634_, v___y_1635_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23_spec__25___boxed(lean_object* v_00_u03b1_1639_, lean_object* v_name_1640_, lean_object* v_bi_1641_, lean_object* v_type_1642_, lean_object* v_k_1643_, lean_object* v_kind_1644_, lean_object* v___y_1645_, lean_object* v___y_1646_, lean_object* v___y_1647_, lean_object* v___y_1648_, lean_object* v___y_1649_, lean_object* v___y_1650_, lean_object* v___y_1651_){
_start:
{
uint8_t v_bi_boxed_1652_; uint8_t v_kind_boxed_1653_; lean_object* v_res_1654_; 
v_bi_boxed_1652_ = lean_unbox(v_bi_1641_);
v_kind_boxed_1653_ = lean_unbox(v_kind_1644_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23_spec__25(v_00_u03b1_1639_, v_name_1640_, v_bi_boxed_1652_, v_type_1642_, v_k_1643_, v_kind_boxed_1653_, v___y_1645_, v___y_1646_, v___y_1647_, v___y_1648_, v___y_1649_, v___y_1650_);
v_res_1654_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1654_, 0, _res.v0);
}
lean_dec(v___y_1650_);
lean_dec_ref(v___y_1649_);
lean_dec(v___y_1648_);
lean_dec_ref(v___y_1647_);
lean_dec(v___y_1646_);
lean_dec(v___y_1645_);
return v_res_1654_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27_spec__30(lean_object* v_00_u03b1_1655_, lean_object* v_name_1656_, lean_object* v_type_1657_, lean_object* v_val_1658_, lean_object* v_k_1659_, uint8_t v_nondep_1660_, uint8_t v_kind_1661_, lean_object* v___y_1662_, lean_object* v___y_1663_, lean_object* v___y_1664_, lean_object* v___y_1665_, lean_object* v___y_1666_, lean_object* v___y_1667_){
_start:
{
return l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27_spec__30___redArg(v_name_1656_, v_type_1657_, v_val_1658_, v_k_1659_, v_nondep_1660_, v_kind_1661_, v___y_1662_, v___y_1663_, v___y_1664_, v___y_1665_, v___y_1666_, v___y_1667_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27_spec__30___boxed(lean_object* v_00_u03b1_1671_, lean_object* v_name_1672_, lean_object* v_type_1673_, lean_object* v_val_1674_, lean_object* v_k_1675_, lean_object* v_nondep_1676_, lean_object* v_kind_1677_, lean_object* v___y_1678_, lean_object* v___y_1679_, lean_object* v___y_1680_, lean_object* v___y_1681_, lean_object* v___y_1682_, lean_object* v___y_1683_, lean_object* v___y_1684_){
_start:
{
uint8_t v_nondep_boxed_1685_; uint8_t v_kind_boxed_1686_; lean_object* v_res_1687_; 
v_nondep_boxed_1685_ = lean_unbox(v_nondep_1676_);
v_kind_boxed_1686_ = lean_unbox(v_kind_1677_);
{
struct lean_results_1 _res = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27_spec__30(v_00_u03b1_1671_, v_name_1672_, v_type_1673_, v_val_1674_, v_k_1675_, v_nondep_boxed_1685_, v_kind_boxed_1686_, v___y_1678_, v___y_1679_, v___y_1680_, v___y_1681_, v___y_1682_, v___y_1683_);
v_res_1687_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1687_, 0, _res.v0);
}
lean_dec(v___y_1683_);
lean_dec_ref(v___y_1682_);
lean_dec(v___y_1681_);
lean_dec_ref(v___y_1680_);
lean_dec(v___y_1679_);
lean_dec(v___y_1678_);
return v_res_1687_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__20_spec__21(lean_object* v_00_u03b2_1688_, lean_object* v_i_1689_, lean_object* v_source_1690_, lean_object* v_target_1691_){
_start:
{
lean_object* v___x_1692_; 
v___x_1692_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__20_spec__21___redArg(v_i_1689_, v_source_1690_, v_target_1691_);
return v___x_1692_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__20_spec__21_spec__25(lean_object* v_00_u03b2_1693_, lean_object* v_x_1694_, lean_object* v_x_1695_){
_start:
{
lean_object* v___x_1696_; 
v___x_1696_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__20_spec__21_spec__25___redArg(v_x_1694_, v_x_1695_);
return v___x_1696_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_2905870216____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_1710_; lean_object* v___x_1711_; lean_object* v___x_1712_; 
v___x_1710_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_initFn___closed__1_00___x40_Lean_AddDecl_2905870216____hygCtx___hyg_4_));
v___x_1711_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_initFn___closed__3_00___x40_Lean_AddDecl_2905870216____hygCtx___hyg_4_));
v___x_1712_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_initFn___closed__4_00___x40_Lean_AddDecl_2905870216____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4__spec__0(v___x_1710_, v___x_1711_, v___x_1712_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_2905870216____hygCtx___hyg_4____boxed(lean_object* v_a_1715_){
_start:
{
lean_object* v_res_1716_; 
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_2905870216____hygCtx___hyg_4_();
v_res_1716_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1716_, 0, _res.v0);
}
return v_res_1716_;
}
}
LEAN_EXPORT lean_object* l_Lean_nativeComputationAxiomPrefix_x3f(lean_object* v_n_1719_){
_start:
{
lean_object* v___x_1720_; 
v___x_1720_ = l_Lean_Name_eraseMacroScopes(v_n_1719_);
if (lean_obj_tag(v___x_1720_) == 1)
{
lean_object* v_pre_1721_; 
v_pre_1721_ = lean_ctor_get(v___x_1720_, 0);
if (lean_obj_tag(v_pre_1721_) == 1)
{
lean_object* v_pre_1722_; 
v_pre_1722_ = lean_ctor_get(v_pre_1721_, 0);
lean_inc(v_pre_1722_);
if (lean_obj_tag(v_pre_1722_) == 1)
{
lean_object* v_str_1723_; lean_object* v_pre_1724_; lean_object* v_str_1725_; lean_object* v___x_1726_; uint8_t v___x_1727_; 
v_str_1723_ = lean_ctor_get(v___x_1720_, 1);
lean_inc_ref(v_str_1723_);
lean_dec_ref_known(v___x_1720_, 2);
v_pre_1724_ = lean_ctor_get(v_pre_1722_, 0);
lean_inc(v_pre_1724_);
v_str_1725_ = lean_ctor_get(v_pre_1722_, 1);
lean_inc_ref(v_str_1725_);
lean_dec_ref_known(v_pre_1722_, 2);
v___x_1726_ = ((lean_object*)(l_Lean_nativeComputationAxiomPrefix_x3f___closed__0));
v___x_1727_ = lean_string_dec_eq(v_str_1725_, v___x_1726_);
lean_dec_ref(v_str_1725_);
if (v___x_1727_ == 0)
{
lean_object* v___x_1728_; 
lean_dec(v_pre_1724_);
lean_dec_ref(v_str_1723_);
v___x_1728_ = lean_box(0);
return v___x_1728_;
}
else
{
lean_object* v___x_1729_; lean_object* v___x_1730_; uint8_t v___x_1731_; 
v___x_1729_ = lean_string_utf8_byte_size(v_str_1723_);
v___x_1730_ = lean_unsigned_to_nat(2u);
v___x_1731_ = lean_nat_dec_le(v___x_1730_, v___x_1729_);
if (v___x_1731_ == 0)
{
lean_object* v___x_1732_; 
lean_dec(v_pre_1724_);
lean_dec_ref(v_str_1723_);
v___x_1732_ = lean_box(0);
return v___x_1732_;
}
else
{
lean_object* v___x_1733_; lean_object* v___x_1734_; uint8_t v___x_1735_; 
v___x_1733_ = ((lean_object*)(l_Lean_nativeComputationAxiomPrefix_x3f___closed__1));
v___x_1734_ = lean_unsigned_to_nat(0u);
v___x_1735_ = lean_string_memcmp(v_str_1723_, v___x_1733_, v___x_1734_, v___x_1734_, v___x_1730_);
lean_dec_ref(v_str_1723_);
if (v___x_1735_ == 0)
{
lean_object* v___x_1736_; 
lean_dec(v_pre_1724_);
v___x_1736_ = lean_box(0);
return v___x_1736_;
}
else
{
lean_object* v___x_1737_; 
v___x_1737_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1737_, 0, v_pre_1724_);
return v___x_1737_;
}
}
}
}
else
{
lean_object* v___x_1738_; 
lean_dec(v_pre_1722_);
lean_dec_ref_known(v___x_1720_, 2);
v___x_1738_ = lean_box(0);
return v___x_1738_;
}
}
else
{
lean_object* v___x_1739_; 
lean_dec_ref_known(v___x_1720_, 2);
v___x_1739_ = lean_box(0);
return v___x_1739_;
}
}
else
{
lean_object* v___x_1740_; 
lean_dec(v___x_1720_);
v___x_1740_ = lean_box(0);
return v___x_1740_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_nativeComputationAxiomPrefix_x3f___boxed(lean_object* v_n_1741_){
_start:
{
lean_object* v_res_1742_; 
v_res_1742_ = l_Lean_nativeComputationAxiomPrefix_x3f(v_n_1741_);
lean_dec(v_n_1741_);
return v_res_1742_;
}
}
LEAN_EXPORT uint8_t l_Lean_isNativeComputationAxiomName(lean_object* v_n_1743_){
_start:
{
lean_object* v___x_1744_; 
v___x_1744_ = l_Lean_nativeComputationAxiomPrefix_x3f(v_n_1743_);
if (!lean_is_scalar(v___x_1744_))
{
uint8_t v___x_1746_; 
lean_dec_ref_known(v___x_1744_, 1);
v___x_1746_ = 1;
return v___x_1746_;
}
else
{
uint8_t v___x_1745_; 
v___x_1745_ = 0;
return v___x_1745_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isNativeComputationAxiomName___boxed(lean_object* v_n_1747_){
_start:
{
uint8_t v_res_1748_; lean_object* v_r_1749_; 
v_res_1748_ = l_Lean_isNativeComputationAxiomName(v_n_1747_);
lean_dec(v_n_1747_);
v_r_1749_ = lean_box(v_res_1748_);
return v_r_1749_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_AddDecl_0__Lean_initFn___lam__0_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2_(lean_object* v___x_1750_){
_start:
{
uint8_t v_tag_1752_; 
v_tag_1752_ = 0;
struct lean_results_1 _res = {v___x_1750_, v_tag_1752_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_initFn___lam__0_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2____boxed(lean_object* v___x_1753_, lean_object* v___y_1754_){
_start:
{
lean_object* v_res_1755_; 
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_initFn___lam__0_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2_(v___x_1753_);
v_res_1755_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1755_, 0, _res.v0);
}
return v_res_1755_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_1763_; lean_object* v___x_1764_; lean_object* v___x_1765_; lean_object* v___x_1766_; uint8_t v___x_1767_; uint8_t v___x_1768_; 
v___f_1763_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_initFn___closed__0_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2_));
v___x_1764_ = lean_box(0);
v___x_1765_ = lean_box(1);
v___x_1766_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_initFn___closed__2_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2_));
v___x_1767_ = 0;
v___x_1768_ = 1;
return l_Lean_registerEnvExtension___redArg(v___f_1763_, v___x_1764_, v___x_1765_, v___x_1766_, v___x_1767_, v___x_1768_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2____boxed(lean_object* v_a_1771_){
_start:
{
lean_object* v_res_1772_; 
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2_();
v_res_1772_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1772_, 0, _res.v0);
}
return v_res_1772_;
}
}
LEAN_EXPORT lean_object* l_Lean_addNativeComputationRef___lam__0(lean_object* v_axName_1773_, lean_object* v_ref_1774_, lean_object* v_x_1775_){
_start:
{
lean_object* v___x_1776_; 
v___x_1776_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_axName_1773_, v_ref_1774_, v_x_1775_);
return v___x_1776_;
}
}
LEAN_EXPORT lean_object* l_Lean_addNativeComputationRef(lean_object* v_env_1777_, lean_object* v_axName_1778_, lean_object* v_ref_1779_){
_start:
{
lean_object* v___x_1780_; lean_object* v_asyncMode_1781_; uint8_t v_logWrites_1782_; lean_object* v___f_1783_; lean_object* v___x_1784_; uint8_t v___x_1785_; 
v___x_1780_ = l_Lean_nativeComputationRefExt;
v_asyncMode_1781_ = lean_ctor_get(v___x_1780_, 2);
v_logWrites_1782_ = lean_ctor_get_uint8(v___x_1780_, sizeof(void*)*6);
lean_inc(v_axName_1778_);
v___f_1783_ = lean_alloc_closure((void*)(l_Lean_addNativeComputationRef___lam__0), 3, 2);
lean_closure_set(v___f_1783_, 0, v_axName_1778_);
lean_closure_set(v___f_1783_, 1, v_ref_1779_);
v___x_1784_ = lean_box(0);
v___x_1785_ = 1;
if (v_logWrites_1782_ == 0)
{
lean_object* v___x_1786_; 
lean_dec(v_axName_1778_);
v___x_1786_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v___x_1780_, v_env_1777_, v___f_1783_, v_asyncMode_1781_, v___x_1784_, v___x_1785_);
return v___x_1786_;
}
else
{
lean_object* v___x_1787_; lean_object* v___x_1788_; 
v___x_1787_ = l_Lean_Environment_logDeclChange(v_env_1777_, v_axName_1778_);
v___x_1788_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v___x_1780_, v___x_1787_, v___f_1783_, v_asyncMode_1781_, v___x_1784_, v___x_1785_);
return v___x_1788_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_hasNativeComputationAxiom___lam__0(lean_object* v_x_1789_){
_start:
{
if (lean_ptr_tag(v_x_1789_) == 4)
{
lean_object* v_declName_1790_; uint8_t v___x_1791_; 
v_declName_1790_ = lean_ctor_get(v_x_1789_, 0);
v___x_1791_ = l_Lean_isNativeComputationAxiomName(v_declName_1790_);
return v___x_1791_;
}
else
{
uint8_t v___x_1792_; 
v___x_1792_ = 0;
return v___x_1792_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasNativeComputationAxiom___lam__0___boxed(lean_object* v_x_1793_){
_start:
{
uint8_t v_res_1794_; lean_object* v_r_1795_; 
v_res_1794_ = l_Lean_Expr_hasNativeComputationAxiom___lam__0(v_x_1793_);
lean_dec_ref(v_x_1793_);
v_r_1795_ = lean_box(v_res_1794_);
return v_r_1795_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_hasNativeComputationAxiom(lean_object* v_e_1797_){
_start:
{
lean_object* v___f_1798_; lean_object* v___x_1799_; 
v___f_1798_ = ((lean_object*)(l_Lean_Expr_hasNativeComputationAxiom___closed__0));
v___x_1799_ = lean_find_expr(v___f_1798_, v_e_1797_);
if (!lean_is_scalar(v___x_1799_))
{
uint8_t v___x_1801_; 
lean_dec_ref_known(v___x_1799_, 1);
v___x_1801_ = 1;
return v___x_1801_;
}
else
{
uint8_t v___x_1800_; 
v___x_1800_ = 0;
return v___x_1800_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasNativeComputationAxiom___boxed(lean_object* v_e_1802_){
_start:
{
uint8_t v_res_1803_; lean_object* v_r_1804_; 
v_res_1803_ = l_Lean_Expr_hasNativeComputationAxiom(v_e_1802_);
lean_dec_ref(v_e_1802_);
v_r_1804_ = lean_box(v_res_1803_);
return v_r_1804_;
}
}
static lean_object* _init_l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__0(void){
_start:
{
lean_object* v___x_1805_; lean_object* v___x_1806_; 
v___x_1805_ = lean_unsigned_to_nat(64u);
v___x_1806_ = l_Lean_mkPtrSet___redArg(v___x_1805_);
return v___x_1806_;
}
}
static lean_object* _init_l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__1(void){
_start:
{
lean_object* v___x_1807_; lean_object* v___x_1808_; lean_object* v___x_1809_; 
v___x_1807_ = lean_box(0);
v___x_1808_ = lean_unsigned_to_nat(16u);
v___x_1809_ = lean_mk_array(v___x_1808_, v___x_1807_);
return v___x_1809_;
}
}
static lean_object* _init_l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__2(void){
_start:
{
lean_object* v___x_1810_; lean_object* v___x_1811_; lean_object* v___x_1812_; 
v___x_1810_ = lean_obj_once(&l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__1, &l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__1_once, _init_l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__1);
v___x_1811_ = lean_unsigned_to_nat(0u);
v___x_1812_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1812_, 0, v___x_1811_);
lean_ctor_set(v___x_1812_, 1, v___x_1810_);
return v___x_1812_;
}
}
static lean_object* _init_l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3(void){
_start:
{
lean_object* v___x_1813_; lean_object* v___x_1814_; lean_object* v___x_1815_; 
v___x_1813_ = lean_obj_once(&l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__2, &l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__2_once, _init_l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__2);
v___x_1814_ = lean_obj_once(&l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__0, &l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__0_once, _init_l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__0);
v___x_1815_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1815_, 0, v___x_1814_);
lean_ctor_set(v___x_1815_, 1, v___x_1813_);
return v___x_1815_;
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1(lean_object* v___f_1816_, lean_object* v_axs_1817_, lean_object* v_e_1818_){
_start:
{
lean_object* v___x_1819_; lean_object* v___x_1820_; lean_object* v_fst_1821_; 
v___x_1819_ = lean_obj_once(&l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3, &l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3_once, _init_l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3);
v___x_1820_ = l_Lean_Expr_FoldConstsImpl_fold___redArg(v___f_1816_, v_e_1818_, v_axs_1817_, v___x_1819_);
v_fst_1821_ = lean_ctor_get(v___x_1820_, 0);
lean_inc(v_fst_1821_);
lean_dec_ref(v___x_1820_);
return v_fst_1821_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Declaration_getNativeComputationAxioms_spec__0_spec__0(lean_object* v_a_1822_, lean_object* v_as_1823_, size_t v_i_1824_, size_t v_stop_1825_){
_start:
{
uint8_t v___x_1826_; 
v___x_1826_ = lean_usize_dec_eq(v_i_1824_, v_stop_1825_);
if (v___x_1826_ == 0)
{
lean_object* v___x_1827_; uint8_t v___x_1828_; 
v___x_1827_ = lean_array_uget_borrowed(v_as_1823_, v_i_1824_);
v___x_1828_ = lean_name_eq(v_a_1822_, v___x_1827_);
if (v___x_1828_ == 0)
{
size_t v___x_1829_; size_t v___x_1830_; 
v___x_1829_ = ((size_t)1ULL);
v___x_1830_ = lean_usize_add(v_i_1824_, v___x_1829_);
v_i_1824_ = v___x_1830_;
goto _start;
}
else
{
return v___x_1828_;
}
}
else
{
uint8_t v___x_1832_; 
v___x_1832_ = 0;
return v___x_1832_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Declaration_getNativeComputationAxioms_spec__0_spec__0___boxed(lean_object* v_a_1833_, lean_object* v_as_1834_, lean_object* v_i_1835_, lean_object* v_stop_1836_){
_start:
{
size_t v_i_boxed_1837_; size_t v_stop_boxed_1838_; uint8_t v_res_1839_; lean_object* v_r_1840_; 
v_i_boxed_1837_ = lean_unbox_usize(v_i_1835_);
lean_dec(v_i_1835_);
v_stop_boxed_1838_ = lean_unbox_usize(v_stop_1836_);
lean_dec(v_stop_1836_);
v_res_1839_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Declaration_getNativeComputationAxioms_spec__0_spec__0(v_a_1833_, v_as_1834_, v_i_boxed_1837_, v_stop_boxed_1838_);
lean_dec_ref(v_as_1834_);
lean_dec(v_a_1833_);
v_r_1840_ = lean_box(v_res_1839_);
return v_r_1840_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___at___00Lean_Declaration_getNativeComputationAxioms_spec__0(lean_object* v_as_1841_, lean_object* v_a_1842_){
_start:
{
lean_object* v___x_1843_; lean_object* v___x_1844_; uint8_t v___x_1845_; 
v___x_1843_ = lean_unsigned_to_nat(0u);
v___x_1844_ = lean_array_get_size(v_as_1841_);
v___x_1845_ = lean_nat_dec_lt(v___x_1843_, v___x_1844_);
if (v___x_1845_ == 0)
{
return v___x_1845_;
}
else
{
size_t v___x_1846_; size_t v___x_1847_; uint8_t v___x_1848_; 
v___x_1846_ = ((size_t)0ULL);
v___x_1847_ = lean_usize_of_nat(v___x_1844_);
v___x_1848_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Declaration_getNativeComputationAxioms_spec__0_spec__0(v_a_1842_, v_as_1841_, v___x_1846_, v___x_1847_);
return v___x_1848_;
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___at___00Lean_Declaration_getNativeComputationAxioms_spec__0___boxed(lean_object* v_as_1849_, lean_object* v_a_1850_){
_start:
{
uint8_t v_res_1851_; lean_object* v_r_1852_; 
v_res_1851_ = l_Array_contains___at___00Lean_Declaration_getNativeComputationAxioms_spec__0(v_as_1849_, v_a_1850_);
lean_dec(v_a_1850_);
lean_dec_ref(v_as_1849_);
v_r_1852_ = lean_box(v_res_1851_);
return v_r_1852_;
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__0(lean_object* v_c_1853_, lean_object* v_axs_1854_){
_start:
{
uint8_t v___x_1855_; 
v___x_1855_ = l_Lean_isNativeComputationAxiomName(v_c_1853_);
if (v___x_1855_ == 0)
{
lean_dec(v_c_1853_);
return v_axs_1854_;
}
else
{
uint8_t v___x_1856_; 
v___x_1856_ = l_Array_contains___at___00Lean_Declaration_getNativeComputationAxioms_spec__0(v_axs_1854_, v_c_1853_);
if (v___x_1856_ == 0)
{
lean_object* v___x_1857_; 
v___x_1857_ = lean_array_push(v_axs_1854_, v_c_1853_);
return v___x_1857_;
}
else
{
lean_dec(v_c_1853_);
return v_axs_1854_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__7(lean_object* v_x_1859_, lean_object* v_x_1860_){
_start:
{
if (!lean_is_scalar(v_x_1860_))
{
lean_object* v_head_1861_; lean_object* v_toConstantVal_1862_; lean_object* v_tail_1863_; lean_object* v_value_1864_; lean_object* v_type_1865_; lean_object* v___f_1866_; lean_object* v___x_1867_; lean_object* v___x_1868_; 
v_head_1861_ = lean_ctor_get(v_x_1860_, 0);
lean_inc(v_head_1861_);
v_toConstantVal_1862_ = lean_ctor_get(v_head_1861_, 0);
lean_inc_ref(v_toConstantVal_1862_);
v_tail_1863_ = lean_ctor_get(v_x_1860_, 1);
lean_inc(v_tail_1863_);
lean_dec_ref_known(v_x_1860_, 2);
v_value_1864_ = lean_ctor_get(v_head_1861_, 1);
lean_inc_ref(v_value_1864_);
lean_dec(v_head_1861_);
v_type_1865_ = lean_ctor_get(v_toConstantVal_1862_, 2);
lean_inc_ref(v_type_1865_);
lean_dec_ref(v_toConstantVal_1862_);
v___f_1866_ = ((lean_object*)(l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__7___closed__0));
v___x_1867_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1(v___f_1866_, v_x_1859_, v_type_1865_);
v___x_1868_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1(v___f_1866_, v___x_1867_, v_value_1864_);
v_x_1859_ = v___x_1868_;
v_x_1860_ = v_tail_1863_;
goto _start;
}
else
{
return v_x_1859_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__6_spec__9(lean_object* v_x_1870_, lean_object* v_x_1871_){
_start:
{
if (!lean_is_scalar(v_x_1871_))
{
lean_object* v_head_1872_; lean_object* v_tail_1873_; lean_object* v_type_1874_; lean_object* v___f_1875_; lean_object* v___x_1876_; lean_object* v___x_1877_; lean_object* v_fst_1878_; 
v_head_1872_ = lean_ctor_get(v_x_1871_, 0);
lean_inc(v_head_1872_);
v_tail_1873_ = lean_ctor_get(v_x_1871_, 1);
lean_inc(v_tail_1873_);
lean_dec_ref_known(v_x_1871_, 2);
v_type_1874_ = lean_ctor_get(v_head_1872_, 1);
lean_inc_ref(v_type_1874_);
lean_dec(v_head_1872_);
v___f_1875_ = ((lean_object*)(l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__7___closed__0));
v___x_1876_ = lean_obj_once(&l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3, &l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3_once, _init_l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3);
v___x_1877_ = l_Lean_Expr_FoldConstsImpl_fold___redArg(v___f_1875_, v_type_1874_, v_x_1870_, v___x_1876_);
v_fst_1878_ = lean_ctor_get(v___x_1877_, 0);
lean_inc(v_fst_1878_);
lean_dec_ref(v___x_1877_);
v_x_1870_ = v_fst_1878_;
v_x_1871_ = v_tail_1873_;
goto _start;
}
else
{
return v_x_1870_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__6(lean_object* v_x_1880_, lean_object* v_x_1881_){
_start:
{
if (!lean_is_scalar(v_x_1881_))
{
lean_object* v_head_1882_; lean_object* v_tail_1883_; lean_object* v_type_1884_; lean_object* v___f_1885_; lean_object* v___x_1886_; lean_object* v___x_1887_; lean_object* v_fst_1888_; lean_object* v___x_1889_; 
v_head_1882_ = lean_ctor_get(v_x_1881_, 0);
lean_inc(v_head_1882_);
v_tail_1883_ = lean_ctor_get(v_x_1881_, 1);
lean_inc(v_tail_1883_);
lean_dec_ref_known(v_x_1881_, 2);
v_type_1884_ = lean_ctor_get(v_head_1882_, 1);
lean_inc_ref(v_type_1884_);
lean_dec(v_head_1882_);
v___f_1885_ = ((lean_object*)(l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__7___closed__0));
v___x_1886_ = lean_obj_once(&l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3, &l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3_once, _init_l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3);
v___x_1887_ = l_Lean_Expr_FoldConstsImpl_fold___redArg(v___f_1885_, v_type_1884_, v_x_1880_, v___x_1886_);
v_fst_1888_ = lean_ctor_get(v___x_1887_, 0);
lean_inc(v_fst_1888_);
lean_dec_ref(v___x_1887_);
v___x_1889_ = l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__6_spec__9(v_fst_1888_, v_tail_1883_);
return v___x_1889_;
}
else
{
return v_x_1880_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__8_spec__12(lean_object* v_x_1890_, lean_object* v_x_1891_){
_start:
{
if (!lean_is_scalar(v_x_1891_))
{
lean_object* v_head_1892_; lean_object* v_tail_1893_; lean_object* v_type_1894_; lean_object* v_ctors_1895_; lean_object* v___f_1896_; lean_object* v___x_1897_; lean_object* v___x_1898_; lean_object* v_fst_1899_; lean_object* v___x_1900_; 
v_head_1892_ = lean_ctor_get(v_x_1891_, 0);
lean_inc(v_head_1892_);
v_tail_1893_ = lean_ctor_get(v_x_1891_, 1);
lean_inc(v_tail_1893_);
lean_dec_ref_known(v_x_1891_, 2);
v_type_1894_ = lean_ctor_get(v_head_1892_, 1);
lean_inc_ref(v_type_1894_);
v_ctors_1895_ = lean_ctor_get(v_head_1892_, 2);
lean_inc(v_ctors_1895_);
lean_dec(v_head_1892_);
v___f_1896_ = ((lean_object*)(l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__7___closed__0));
v___x_1897_ = lean_obj_once(&l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3, &l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3_once, _init_l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3);
v___x_1898_ = l_Lean_Expr_FoldConstsImpl_fold___redArg(v___f_1896_, v_type_1894_, v_x_1890_, v___x_1897_);
v_fst_1899_ = lean_ctor_get(v___x_1898_, 0);
lean_inc(v_fst_1899_);
lean_dec_ref(v___x_1898_);
v___x_1900_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__6(v_fst_1899_, v_ctors_1895_);
v_x_1890_ = v___x_1900_;
v_x_1891_ = v_tail_1893_;
goto _start;
}
else
{
return v_x_1890_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__8(lean_object* v_x_1902_, lean_object* v_x_1903_){
_start:
{
if (!lean_is_scalar(v_x_1903_))
{
lean_object* v_head_1904_; lean_object* v_tail_1905_; lean_object* v_type_1906_; lean_object* v_ctors_1907_; lean_object* v___f_1908_; lean_object* v___x_1909_; lean_object* v___x_1910_; lean_object* v_fst_1911_; lean_object* v___x_1912_; lean_object* v___x_1913_; 
v_head_1904_ = lean_ctor_get(v_x_1903_, 0);
lean_inc(v_head_1904_);
v_tail_1905_ = lean_ctor_get(v_x_1903_, 1);
lean_inc(v_tail_1905_);
lean_dec_ref_known(v_x_1903_, 2);
v_type_1906_ = lean_ctor_get(v_head_1904_, 1);
lean_inc_ref(v_type_1906_);
v_ctors_1907_ = lean_ctor_get(v_head_1904_, 2);
lean_inc(v_ctors_1907_);
lean_dec(v_head_1904_);
v___f_1908_ = ((lean_object*)(l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__7___closed__0));
v___x_1909_ = lean_obj_once(&l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3, &l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3_once, _init_l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3);
v___x_1910_ = l_Lean_Expr_FoldConstsImpl_fold___redArg(v___f_1908_, v_type_1906_, v_x_1902_, v___x_1909_);
v_fst_1911_ = lean_ctor_get(v___x_1910_, 0);
lean_inc(v_fst_1911_);
lean_dec_ref(v___x_1910_);
v___x_1912_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__6(v_fst_1911_, v_ctors_1907_);
v___x_1913_ = l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__8_spec__12(v___x_1912_, v_tail_1905_);
return v___x_1913_;
}
else
{
return v_x_1902_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2(lean_object* v_d_1914_, lean_object* v_a_1915_){
_start:
{
lean_object* v___f_1916_; 
v___f_1916_ = ((lean_object*)(l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__7___closed__0));
switch(lean_obj_tag(v_d_1914_))
{
case 0:
{
lean_object* v_val_1917_; lean_object* v_toConstantVal_1918_; lean_object* v_type_1919_; lean_object* v___x_1920_; 
v_val_1917_ = lean_ctor_get(v_d_1914_, 0);
lean_inc_ref(v_val_1917_);
lean_dec_ref_known(v_d_1914_, 1);
v_toConstantVal_1918_ = lean_ctor_get(v_val_1917_, 0);
lean_inc_ref(v_toConstantVal_1918_);
lean_dec_ref(v_val_1917_);
v_type_1919_ = lean_ctor_get(v_toConstantVal_1918_, 2);
lean_inc_ref(v_type_1919_);
lean_dec_ref(v_toConstantVal_1918_);
v___x_1920_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1(v___f_1916_, v_a_1915_, v_type_1919_);
return v___x_1920_;
}
case 4:
{
return v_a_1915_;
}
case 5:
{
lean_object* v_defns_1921_; lean_object* v___x_1922_; 
v_defns_1921_ = lean_ctor_get(v_d_1914_, 0);
lean_inc(v_defns_1921_);
lean_dec_ref_known(v_d_1914_, 1);
v___x_1922_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__7(v_a_1915_, v_defns_1921_);
return v___x_1922_;
}
case 6:
{
lean_object* v_types_1923_; lean_object* v___x_1924_; 
v_types_1923_ = lean_ctor_get(v_d_1914_, 2);
lean_inc(v_types_1923_);
lean_dec_ref_known(v_d_1914_, 3);
v___x_1924_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__8(v_a_1915_, v_types_1923_);
return v___x_1924_;
}
default: 
{
lean_object* v_val_1925_; lean_object* v_toConstantVal_1926_; lean_object* v_value_1927_; lean_object* v_type_1928_; lean_object* v___x_1929_; lean_object* v___x_1930_; 
v_val_1925_ = lean_ctor_get(v_d_1914_, 0);
lean_inc_ref(v_val_1925_);
lean_dec(v_d_1914_);
v_toConstantVal_1926_ = lean_ctor_get(v_val_1925_, 0);
lean_inc_ref(v_toConstantVal_1926_);
v_value_1927_ = lean_ctor_get(v_val_1925_, 1);
lean_inc_ref(v_value_1927_);
lean_dec_ref(v_val_1925_);
v_type_1928_ = lean_ctor_get(v_toConstantVal_1926_, 2);
lean_inc_ref(v_type_1928_);
lean_dec_ref(v_toConstantVal_1926_);
v___x_1929_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1(v___f_1916_, v_a_1915_, v_type_1928_);
v___x_1930_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1(v___f_1916_, v___x_1929_, v_value_1927_);
return v___x_1930_;
}
}
}
}
LEAN_EXPORT uint8_t l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1___lam__0(uint8_t v_r_1931_, lean_object* v_e_1932_){
_start:
{
if (v_r_1931_ == 0)
{
uint8_t v___x_1933_; 
v___x_1933_ = l_Lean_Expr_hasNativeComputationAxiom(v_e_1932_);
return v___x_1933_;
}
else
{
return v_r_1931_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1___lam__0___boxed(lean_object* v_r_1934_, lean_object* v_e_1935_){
_start:
{
uint8_t v_r_boxed_1936_; uint8_t v_res_1937_; lean_object* v_r_1938_; 
v_r_boxed_1936_ = lean_unbox(v_r_1934_);
v_res_1937_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1___lam__0(v_r_boxed_1936_, v_e_1935_);
lean_dec_ref(v_e_1935_);
v_r_1938_ = lean_box(v_res_1937_);
return v_r_1938_;
}
}
LEAN_EXPORT uint8_t l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__2_spec__3(uint8_t v_x_1939_, lean_object* v_x_1940_){
_start:
{
if (!lean_is_scalar(v_x_1940_))
{
if (v_x_1939_ == 0)
{
lean_object* v_head_1941_; lean_object* v_tail_1942_; lean_object* v_type_1943_; uint8_t v___x_1944_; 
v_head_1941_ = lean_ctor_get(v_x_1940_, 0);
v_tail_1942_ = lean_ctor_get(v_x_1940_, 1);
v_type_1943_ = lean_ctor_get(v_head_1941_, 1);
v___x_1944_ = l_Lean_Expr_hasNativeComputationAxiom(v_type_1943_);
v_x_1939_ = v___x_1944_;
v_x_1940_ = v_tail_1942_;
goto _start;
}
else
{
lean_object* v_tail_1946_; 
v_tail_1946_ = lean_ctor_get(v_x_1940_, 1);
v_x_1940_ = v_tail_1946_;
goto _start;
}
}
else
{
return v_x_1939_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__2_spec__3___boxed(lean_object* v_x_1948_, lean_object* v_x_1949_){
_start:
{
uint8_t v_x_1751__boxed_1950_; uint8_t v_res_1951_; lean_object* v_r_1952_; 
v_x_1751__boxed_1950_ = lean_unbox(v_x_1948_);
v_res_1951_ = l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__2_spec__3(v_x_1751__boxed_1950_, v_x_1949_);
lean_dec(v_x_1949_);
v_r_1952_ = lean_box(v_res_1951_);
return v_r_1952_;
}
}
LEAN_EXPORT uint8_t l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__2(uint8_t v_x_1953_, lean_object* v_x_1954_){
_start:
{
if (!lean_is_scalar(v_x_1954_))
{
if (v_x_1953_ == 0)
{
lean_object* v_head_1955_; lean_object* v_tail_1956_; lean_object* v_type_1957_; uint8_t v___x_1958_; uint8_t v___x_1959_; 
v_head_1955_ = lean_ctor_get(v_x_1954_, 0);
v_tail_1956_ = lean_ctor_get(v_x_1954_, 1);
v_type_1957_ = lean_ctor_get(v_head_1955_, 1);
v___x_1958_ = l_Lean_Expr_hasNativeComputationAxiom(v_type_1957_);
v___x_1959_ = l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__2_spec__3(v___x_1958_, v_tail_1956_);
return v___x_1959_;
}
else
{
lean_object* v_tail_1960_; uint8_t v___x_1961_; 
v_tail_1960_ = lean_ctor_get(v_x_1954_, 1);
v___x_1961_ = l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__2_spec__3(v_x_1953_, v_tail_1960_);
return v___x_1961_;
}
}
else
{
return v_x_1953_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__2___boxed(lean_object* v_x_1962_, lean_object* v_x_1963_){
_start:
{
uint8_t v_x_1769__boxed_1964_; uint8_t v_res_1965_; lean_object* v_r_1966_; 
v_x_1769__boxed_1964_ = lean_unbox(v_x_1962_);
v_res_1965_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__2(v_x_1769__boxed_1964_, v_x_1963_);
lean_dec(v_x_1963_);
v_r_1966_ = lean_box(v_res_1965_);
return v_r_1966_;
}
}
LEAN_EXPORT uint8_t l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__4_spec__6(uint8_t v_x_1967_, lean_object* v_x_1968_){
_start:
{
if (!lean_is_scalar(v_x_1968_))
{
lean_object* v_head_1969_; lean_object* v_tail_1970_; lean_object* v_type_1971_; lean_object* v_ctors_1972_; uint8_t v___y_1974_; 
v_head_1969_ = lean_ctor_get(v_x_1968_, 0);
v_tail_1970_ = lean_ctor_get(v_x_1968_, 1);
v_type_1971_ = lean_ctor_get(v_head_1969_, 1);
v_ctors_1972_ = lean_ctor_get(v_head_1969_, 2);
if (v_x_1967_ == 0)
{
uint8_t v___x_1977_; 
v___x_1977_ = l_Lean_Expr_hasNativeComputationAxiom(v_type_1971_);
v___y_1974_ = v___x_1977_;
goto v___jp_1973_;
}
else
{
v___y_1974_ = v_x_1967_;
goto v___jp_1973_;
}
v___jp_1973_:
{
uint8_t v___x_1975_; 
v___x_1975_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__2(v___y_1974_, v_ctors_1972_);
v_x_1967_ = v___x_1975_;
v_x_1968_ = v_tail_1970_;
goto _start;
}
}
else
{
return v_x_1967_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__4_spec__6___boxed(lean_object* v_x_1978_, lean_object* v_x_1979_){
_start:
{
uint8_t v_x_1787__boxed_1980_; uint8_t v_res_1981_; lean_object* v_r_1982_; 
v_x_1787__boxed_1980_ = lean_unbox(v_x_1978_);
v_res_1981_ = l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__4_spec__6(v_x_1787__boxed_1980_, v_x_1979_);
lean_dec(v_x_1979_);
v_r_1982_ = lean_box(v_res_1981_);
return v_r_1982_;
}
}
LEAN_EXPORT uint8_t l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__4(uint8_t v_x_1983_, lean_object* v_x_1984_){
_start:
{
if (!lean_is_scalar(v_x_1984_))
{
lean_object* v_head_1985_; lean_object* v_tail_1986_; lean_object* v_type_1987_; lean_object* v_ctors_1988_; uint8_t v___y_1990_; 
v_head_1985_ = lean_ctor_get(v_x_1984_, 0);
v_tail_1986_ = lean_ctor_get(v_x_1984_, 1);
v_type_1987_ = lean_ctor_get(v_head_1985_, 1);
v_ctors_1988_ = lean_ctor_get(v_head_1985_, 2);
if (v_x_1983_ == 0)
{
uint8_t v___x_1993_; 
v___x_1993_ = l_Lean_Expr_hasNativeComputationAxiom(v_type_1987_);
v___y_1990_ = v___x_1993_;
goto v___jp_1989_;
}
else
{
v___y_1990_ = v_x_1983_;
goto v___jp_1989_;
}
v___jp_1989_:
{
uint8_t v___x_1991_; uint8_t v___x_1992_; 
v___x_1991_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__2(v___y_1990_, v_ctors_1988_);
v___x_1992_ = l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__4_spec__6(v___x_1991_, v_tail_1986_);
return v___x_1992_;
}
}
else
{
return v_x_1983_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__4___boxed(lean_object* v_x_1994_, lean_object* v_x_1995_){
_start:
{
uint8_t v_x_1807__boxed_1996_; uint8_t v_res_1997_; lean_object* v_r_1998_; 
v_x_1807__boxed_1996_ = lean_unbox(v_x_1994_);
v_res_1997_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__4(v_x_1807__boxed_1996_, v_x_1995_);
lean_dec(v_x_1995_);
v_r_1998_ = lean_box(v_res_1997_);
return v_r_1998_;
}
}
LEAN_EXPORT uint8_t l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__3(uint8_t v_x_1999_, lean_object* v_x_2000_){
_start:
{
if (!lean_is_scalar(v_x_2000_))
{
lean_object* v_head_2001_; lean_object* v_toConstantVal_2002_; lean_object* v_tail_2003_; lean_object* v_value_2004_; lean_object* v_type_2005_; uint8_t v___x_2006_; uint8_t v___x_2007_; 
v_head_2001_ = lean_ctor_get(v_x_2000_, 0);
v_toConstantVal_2002_ = lean_ctor_get(v_head_2001_, 0);
v_tail_2003_ = lean_ctor_get(v_x_2000_, 1);
v_value_2004_ = lean_ctor_get(v_head_2001_, 1);
v_type_2005_ = lean_ctor_get(v_toConstantVal_2002_, 2);
v___x_2006_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1___lam__0(v_x_1999_, v_type_2005_);
v___x_2007_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1___lam__0(v___x_2006_, v_value_2004_);
v_x_1999_ = v___x_2007_;
v_x_2000_ = v_tail_2003_;
goto _start;
}
else
{
return v_x_1999_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__3___boxed(lean_object* v_x_2009_, lean_object* v_x_2010_){
_start:
{
uint8_t v_x_1827__boxed_2011_; uint8_t v_res_2012_; lean_object* v_r_2013_; 
v_x_1827__boxed_2011_ = lean_unbox(v_x_2009_);
v_res_2012_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__3(v_x_1827__boxed_2011_, v_x_2010_);
lean_dec(v_x_2010_);
v_r_2013_ = lean_box(v_res_2012_);
return v_r_2013_;
}
}
LEAN_EXPORT uint8_t l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1(lean_object* v_d_2014_, uint8_t v_a_2015_){
_start:
{
switch(lean_obj_tag(v_d_2014_))
{
case 0:
{
lean_object* v_val_2016_; lean_object* v_toConstantVal_2017_; lean_object* v_type_2018_; uint8_t v___x_2019_; 
v_val_2016_ = lean_ctor_get(v_d_2014_, 0);
v_toConstantVal_2017_ = lean_ctor_get(v_val_2016_, 0);
v_type_2018_ = lean_ctor_get(v_toConstantVal_2017_, 2);
v___x_2019_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1___lam__0(v_a_2015_, v_type_2018_);
return v___x_2019_;
}
case 4:
{
return v_a_2015_;
}
case 5:
{
lean_object* v_defns_2020_; uint8_t v___x_2021_; 
v_defns_2020_ = lean_ctor_get(v_d_2014_, 0);
v___x_2021_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__3(v_a_2015_, v_defns_2020_);
return v___x_2021_;
}
case 6:
{
lean_object* v_types_2022_; uint8_t v___x_2023_; 
v_types_2022_ = lean_ctor_get(v_d_2014_, 2);
v___x_2023_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__4(v_a_2015_, v_types_2022_);
return v___x_2023_;
}
default: 
{
lean_object* v_val_2024_; lean_object* v_toConstantVal_2025_; lean_object* v_value_2026_; lean_object* v_type_2027_; uint8_t v___x_2028_; uint8_t v___x_2029_; 
v_val_2024_ = lean_ctor_get(v_d_2014_, 0);
v_toConstantVal_2025_ = lean_ctor_get(v_val_2024_, 0);
v_value_2026_ = lean_ctor_get(v_val_2024_, 1);
v_type_2027_ = lean_ctor_get(v_toConstantVal_2025_, 2);
v___x_2028_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1___lam__0(v_a_2015_, v_type_2027_);
v___x_2029_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1___lam__0(v___x_2028_, v_value_2026_);
return v___x_2029_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1___boxed(lean_object* v_d_2030_, lean_object* v_a_2031_){
_start:
{
uint8_t v_a_boxed_2032_; uint8_t v_res_2033_; lean_object* v_r_2034_; 
v_a_boxed_2032_ = lean_unbox(v_a_2031_);
v_res_2033_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1(v_d_2030_, v_a_boxed_2032_);
lean_dec(v_d_2030_);
v_r_2034_ = lean_box(v_res_2033_);
return v_r_2034_;
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_getNativeComputationAxioms(lean_object* v_d_2037_){
_start:
{
uint8_t v___x_2038_; uint8_t v___x_2039_; 
v___x_2038_ = 0;
v___x_2039_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1(v_d_2037_, v___x_2038_);
if (v___x_2039_ == 0)
{
lean_object* v___x_2040_; 
lean_dec(v_d_2037_);
v___x_2040_ = ((lean_object*)(l_Lean_Declaration_getNativeComputationAxioms___closed__0));
return v___x_2040_;
}
else
{
lean_object* v___x_2041_; lean_object* v___x_2042_; 
v___x_2041_ = ((lean_object*)(l_Lean_Declaration_getNativeComputationAxioms___closed__0));
v___x_2042_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2(v_d_2037_, v___x_2041_);
return v___x_2042_;
}
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_checkTrustEvalAsAxioms_spec__2(lean_object* v_x_2043_, lean_object* v_x_2044_){
_start:
{
if (!lean_is_scalar(v_x_2043_))
{
if (!lean_is_scalar(v_x_2044_))
{
lean_object* v_val_2048_; lean_object* v_val_2049_; uint8_t v_decide_2050_; 
v_val_2048_ = lean_ctor_get(v_x_2043_, 0);
v_val_2049_ = lean_ctor_get(v_x_2044_, 0);
v_decide_2050_ = lean_nat_dec_eq(v_val_2048_, v_val_2049_);
return v_decide_2050_;
}
else
{
uint8_t v___x_2047_; 
v___x_2047_ = 0;
return v___x_2047_;
}
}
else
{
if (!lean_is_scalar(v_x_2044_))
{
uint8_t v___x_2046_; 
v___x_2046_ = 0;
return v___x_2046_;
}
else
{
uint8_t v___x_2045_; 
v___x_2045_ = 1;
return v___x_2045_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_checkTrustEvalAsAxioms_spec__2___boxed(lean_object* v_x_2051_, lean_object* v_x_2052_){
_start:
{
uint8_t v_res_2053_; lean_object* v_r_2054_; 
v_res_2053_ = l_instBEqOption_beq___at___00Lean_checkTrustEvalAsAxioms_spec__2(v_x_2051_, v_x_2052_);
lean_dec(v_x_2052_);
lean_dec(v_x_2051_);
v_r_2054_ = lean_box(v_res_2053_);
return v_r_2054_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_checkTrustEvalAsAxioms_spec__6(lean_object* v___x_2055_, lean_object* v_a_2056_, lean_object* v_a_2057_){
_start:
{
if (!lean_is_scalar(v_a_2056_))
{
lean_object* v_head_2059_; lean_object* v_tail_2060_; lean_object* v___x_2062_; uint8_t v_isShared_2063_; uint8_t v_isSharedCheck_2074_; 
v_head_2059_ = lean_ctor_get(v_a_2056_, 0);
v_tail_2060_ = lean_ctor_get(v_a_2056_, 1);
v_isSharedCheck_2074_ = !lean_is_exclusive(v_a_2056_);
if (v_isSharedCheck_2074_ == 0)
{
v___x_2062_ = v_a_2056_;
v_isShared_2063_ = v_isSharedCheck_2074_;
goto v_resetjp_2061_;
}
else
{
lean_inc(v_tail_2060_);
lean_inc(v_head_2059_);
lean_dec(v_a_2056_);
v___x_2062_ = lean_box(0);
v_isShared_2063_ = v_isSharedCheck_2074_;
goto v_resetjp_2061_;
}
v_resetjp_2061_:
{
lean_object* v___x_2064_; uint8_t v___x_2065_; lean_object* v___x_2066_; lean_object* v___x_2067_; lean_object* v___x_2068_; lean_object* v___x_2069_; lean_object* v___x_2071_; 
v___x_2064_ = lean_unsigned_to_nat(0u);
v___x_2065_ = lean_nat_dec_eq(v___x_2055_, v___x_2064_);
v___x_2066_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__17, &l_Lean_warnIfUsesSorry___closed__17_once, _init_l_Lean_warnIfUsesSorry___closed__17);
v___x_2067_ = l_Lean_MessageData_ofConstName(v_head_2059_, v___x_2065_);
v___x_2068_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2068_, 0, v___x_2066_);
lean_ctor_set(v___x_2068_, 1, v___x_2067_);
v___x_2069_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2069_, 0, v___x_2068_);
lean_ctor_set(v___x_2069_, 1, v___x_2066_);
if (v_isShared_2063_ == 0)
{
lean_ctor_set(v___x_2062_, 1, v_a_2057_);
lean_ctor_set(v___x_2062_, 0, v___x_2069_);
v___x_2071_ = v___x_2062_;
goto v_reusejp_2070_;
}
else
{
lean_object* v_reuseFailAlloc_2073_; 
v_reuseFailAlloc_2073_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2073_, 0, v___x_2069_);
lean_ctor_set(v_reuseFailAlloc_2073_, 1, v_a_2057_);
v___x_2071_ = v_reuseFailAlloc_2073_;
goto v_reusejp_2070_;
}
v_reusejp_2070_:
{
v_a_2056_ = v_tail_2060_;
v_a_2057_ = v___x_2071_;
goto _start;
}
}
}
else
{
lean_object* v___x_2058_; 
v___x_2058_ = l_List_reverse___redArg(v_a_2057_);
return v___x_2058_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_checkTrustEvalAsAxioms_spec__6___boxed(lean_object* v___x_2075_, lean_object* v_a_2076_, lean_object* v_a_2077_){
_start:
{
lean_object* v_res_2078_; 
v_res_2078_ = l_List_mapTR_loop___at___00Lean_checkTrustEvalAsAxioms_spec__6(v___x_2075_, v_a_2076_, v_a_2077_);
lean_dec(v___x_2075_);
return v_res_2078_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logErrorAt___at___00Lean_checkTrustEvalAsAxioms_spec__5(lean_object* v_ref_2079_, lean_object* v_msgData_2080_, lean_object* v___y_2081_, lean_object* v___y_2082_){
_start:
{
uint8_t v___x_2084_; uint8_t v___x_2085_; 
v___x_2084_ = 2;
v___x_2085_ = 0;
return l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12(v_ref_2079_, v_msgData_2080_, v___x_2084_, v___x_2085_, v___y_2081_, v___y_2082_);
}
}
LEAN_EXPORT lean_object* l_Lean_logErrorAt___at___00Lean_checkTrustEvalAsAxioms_spec__5___boxed(lean_object* v_ref_2088_, lean_object* v_msgData_2089_, lean_object* v___y_2090_, lean_object* v___y_2091_, lean_object* v___y_2092_){
_start:
{
lean_object* v_res_2093_; 
{
struct lean_results_1 _res = l_Lean_logErrorAt___at___00Lean_checkTrustEvalAsAxioms_spec__5(v_ref_2088_, v_msgData_2089_, v___y_2090_, v___y_2091_);
v_res_2093_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2093_, 0, _res.v0);
}
lean_dec(v___y_2091_);
lean_dec_ref(v___y_2090_);
lean_dec(v_ref_2088_);
return v_res_2093_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__1(void){
_start:
{
lean_object* v___x_2095_; lean_object* v___x_2096_; 
v___x_2095_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__0));
v___x_2096_ = l_Lean_stringToMessageData(v___x_2095_);
return v___x_2096_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__3(void){
_start:
{
lean_object* v___x_2098_; lean_object* v___x_2099_; 
v___x_2098_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__2));
v___x_2099_ = l_Lean_stringToMessageData(v___x_2098_);
return v___x_2099_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__8(void){
_start:
{
lean_object* v___x_2106_; lean_object* v___x_2107_; 
v___x_2106_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__7));
v___x_2107_ = l_Lean_stringToMessageData(v___x_2106_);
return v___x_2107_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__10(void){
_start:
{
lean_object* v___x_2109_; lean_object* v___x_2110_; 
v___x_2109_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__9));
v___x_2110_ = l_Lean_stringToMessageData(v___x_2109_);
return v___x_2110_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7(lean_object* v___x_2111_, lean_object* v_as_2112_, size_t v_sz_2113_, size_t v_i_2114_, lean_object* v_b_2115_, lean_object* v___y_2116_, lean_object* v___y_2117_){
_start:
{
uint8_t v___x_2119_; 
v___x_2119_ = lean_usize_dec_lt(v_i_2114_, v_sz_2113_);
if (v___x_2119_ == 0)
{
uint8_t v_tag_2120_; 
v_tag_2120_ = 0;
struct lean_results_1 _res = {v_b_2115_, v_tag_2120_};
return _res;
}
else
{
lean_object* v_a_2121_; lean_object* v_fst_2122_; lean_object* v_snd_2123_; lean_object* v___x_2125_; uint8_t v_isShared_2126_; uint8_t v_isSharedCheck_2158_; 
v_a_2121_ = lean_array_uget(v_as_2112_, v_i_2114_);
v_fst_2122_ = lean_ctor_get(v_a_2121_, 0);
v_snd_2123_ = lean_ctor_get(v_a_2121_, 1);
v_isSharedCheck_2158_ = !lean_is_exclusive(v_a_2121_);
if (v_isSharedCheck_2158_ == 0)
{
v___x_2125_ = v_a_2121_;
v_isShared_2126_ = v_isSharedCheck_2158_;
goto v_resetjp_2124_;
}
else
{
lean_inc(v_snd_2123_);
lean_inc(v_fst_2122_);
lean_dec(v_a_2121_);
v___x_2125_ = lean_box(0);
v_isShared_2126_ = v_isSharedCheck_2158_;
goto v_resetjp_2124_;
}
v_resetjp_2124_:
{
lean_object* v___x_2127_; lean_object* v___y_2129_; lean_object* v___x_2146_; lean_object* v___x_2147_; lean_object* v___x_2148_; lean_object* v___x_2149_; lean_object* v___x_2150_; lean_object* v___x_2151_; lean_object* v___x_2152_; uint8_t v___x_2153_; 
v___x_2127_ = lean_box(0);
lean_inc(v_snd_2123_);
v___x_2146_ = lean_array_to_list(v_snd_2123_);
v___x_2147_ = lean_box(0);
v___x_2148_ = l_List_mapTR_loop___at___00Lean_checkTrustEvalAsAxioms_spec__6(v___x_2111_, v___x_2146_, v___x_2147_);
v___x_2149_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__6));
v___x_2150_ = l_Lean_MessageData_joinSep(v___x_2148_, v___x_2149_);
v___x_2151_ = lean_array_get_size(v_snd_2123_);
lean_dec(v_snd_2123_);
v___x_2152_ = lean_unsigned_to_nat(1u);
v___x_2153_ = lean_nat_dec_eq(v___x_2151_, v___x_2152_);
if (v___x_2153_ == 0)
{
lean_object* v___x_2154_; lean_object* v___x_2155_; 
v___x_2154_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__8, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__8_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__8);
v___x_2155_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2155_, 0, v___x_2154_);
lean_ctor_set(v___x_2155_, 1, v___x_2150_);
v___y_2129_ = v___x_2155_;
goto v___jp_2128_;
}
else
{
lean_object* v___x_2156_; lean_object* v___x_2157_; 
v___x_2156_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__10, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__10_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__10);
v___x_2157_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2157_, 0, v___x_2156_);
lean_ctor_set(v___x_2157_, 1, v___x_2150_);
v___y_2129_ = v___x_2157_;
goto v___jp_2128_;
}
v___jp_2128_:
{
lean_object* v___x_2130_; lean_object* v___x_2131_; lean_object* v___x_2133_; 
v___x_2130_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__17, &l_Lean_warnIfUsesSorry___closed__17_once, _init_l_Lean_warnIfUsesSorry___closed__17);
lean_inc(v_fst_2122_);
v___x_2131_ = l_Lean_MessageData_ofSyntax(v_fst_2122_);
if (v_isShared_2126_ == 0)
{
lean_ctor_set_tag(v___x_2125_, 8);
lean_ctor_set(v___x_2125_, 1, v___x_2131_);
lean_ctor_set(v___x_2125_, 0, v___x_2130_);
v___x_2133_ = v___x_2125_;
goto v_reusejp_2132_;
}
else
{
lean_object* v_reuseFailAlloc_2145_; 
v_reuseFailAlloc_2145_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2145_, 0, v___x_2130_);
lean_ctor_set(v_reuseFailAlloc_2145_, 1, v___x_2131_);
v___x_2133_ = v_reuseFailAlloc_2145_;
goto v_reusejp_2132_;
}
v_reusejp_2132_:
{
lean_object* v___x_2134_; lean_object* v___x_2135_; lean_object* v___x_2136_; lean_object* v___x_2137_; lean_object* v___x_2138_; lean_object* v___y_2139_; uint8_t v___y_2140_; 
v___x_2134_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__1);
v___x_2135_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2135_, 0, v___x_2133_);
lean_ctor_set(v___x_2135_, 1, v___x_2134_);
v___x_2136_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2136_, 0, v___x_2135_);
lean_ctor_set(v___x_2136_, 1, v___y_2129_);
v___x_2137_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__3);
v___x_2138_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2138_, 0, v___x_2136_);
lean_ctor_set(v___x_2138_, 1, v___x_2137_);
{
struct lean_results_1 _res = l_Lean_logErrorAt___at___00Lean_checkTrustEvalAsAxioms_spec__5(v_fst_2122_, v___x_2138_, v___y_2116_, v___y_2117_);
v___y_2139_ = _res.v0;
v___y_2140_ = _res.v1;
}
lean_dec(v_fst_2122_);
if (v___y_2140_ == 0)
{
size_t v___x_2141_; size_t v___x_2142_; 
lean_dec(v___y_2139_);
v___x_2141_ = ((size_t)1ULL);
v___x_2142_ = lean_usize_add(v_i_2114_, v___x_2141_);
v_i_2114_ = v___x_2142_;
v_b_2115_ = v___x_2127_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_2139_, v___y_2140_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___boxed(lean_object* v___x_2159_, lean_object* v_as_2160_, lean_object* v_sz_2161_, lean_object* v_i_2162_, lean_object* v_b_2163_, lean_object* v___y_2164_, lean_object* v___y_2165_, lean_object* v___y_2166_){
_start:
{
size_t v_sz_boxed_2167_; size_t v_i_boxed_2168_; lean_object* v_res_2169_; 
v_sz_boxed_2167_ = lean_unbox_usize(v_sz_2161_);
lean_dec(v_sz_2161_);
v_i_boxed_2168_ = lean_unbox_usize(v_i_2162_);
lean_dec(v_i_2162_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7(v___x_2159_, v_as_2160_, v_sz_boxed_2167_, v_i_boxed_2168_, v_b_2163_, v___y_2164_, v___y_2165_);
v_res_2169_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2169_, 0, _res.v0);
}
lean_dec(v___y_2165_);
lean_dec_ref(v___y_2164_);
lean_dec_ref(v_as_2160_);
lean_dec(v___x_2159_);
return v_res_2169_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00Lean_checkTrustEvalAsAxioms_spec__3(lean_object* v___x_2170_, lean_object* v___x_2171_, lean_object* v___x_2172_, lean_object* v_as_2173_, lean_object* v_j_2174_){
_start:
{
uint8_t v___y_2180_; lean_object* v___x_2182_; uint8_t v___x_2183_; 
v___x_2182_ = lean_array_get_size(v_as_2173_);
v___x_2183_ = lean_nat_dec_lt(v_j_2174_, v___x_2182_);
if (v___x_2183_ == 0)
{
lean_object* v___x_2184_; 
lean_dec(v_j_2174_);
v___x_2184_ = lean_box(0);
return v___x_2184_;
}
else
{
lean_object* v___x_2185_; lean_object* v_fst_2186_; lean_object* v___x_2187_; uint8_t v___x_2188_; 
v___x_2185_ = lean_array_fget_borrowed(v_as_2173_, v_j_2174_);
v_fst_2186_ = lean_ctor_get(v___x_2185_, 0);
v___x_2187_ = lean_unsigned_to_nat(0u);
v___x_2188_ = lean_nat_dec_eq(v___x_2171_, v___x_2187_);
if (!lean_is_scalar(v___x_2170_))
{
lean_object* v___x_2189_; uint8_t v___x_2190_; 
v___x_2189_ = l_Lean_Syntax_getPos_x3f(v_fst_2186_, v___x_2188_);
v___x_2190_ = l_instBEqOption_beq___at___00Lean_checkTrustEvalAsAxioms_spec__2(v___x_2189_, v___x_2170_);
lean_dec(v___x_2189_);
if (v___x_2190_ == 0)
{
goto v___jp_2175_;
}
else
{
lean_object* v___x_2191_; uint8_t v___x_2192_; 
v___x_2191_ = l_Lean_Syntax_getTailPos_x3f(v_fst_2186_, v___x_2188_);
v___x_2192_ = l_instBEqOption_beq___at___00Lean_checkTrustEvalAsAxioms_spec__2(v___x_2191_, v___x_2172_);
lean_dec(v___x_2191_);
v___y_2180_ = v___x_2192_;
goto v___jp_2179_;
}
}
else
{
v___y_2180_ = v___x_2188_;
goto v___jp_2179_;
}
}
v___jp_2175_:
{
lean_object* v___x_2176_; lean_object* v___x_2177_; 
v___x_2176_ = lean_unsigned_to_nat(1u);
v___x_2177_ = lean_nat_add(v_j_2174_, v___x_2176_);
lean_dec(v_j_2174_);
v_j_2174_ = v___x_2177_;
goto _start;
}
v___jp_2179_:
{
if (v___y_2180_ == 0)
{
goto v___jp_2175_;
}
else
{
lean_object* v___x_2181_; 
v___x_2181_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2181_, 0, v_j_2174_);
return v___x_2181_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00Lean_checkTrustEvalAsAxioms_spec__3___boxed(lean_object* v___x_2193_, lean_object* v___x_2194_, lean_object* v___x_2195_, lean_object* v_as_2196_, lean_object* v_j_2197_){
_start:
{
lean_object* v_res_2198_; 
v_res_2198_ = l_Array_findIdx_x3f_loop___at___00Lean_checkTrustEvalAsAxioms_spec__3(v___x_2193_, v___x_2194_, v___x_2195_, v_as_2196_, v_j_2197_);
lean_dec_ref(v_as_2196_);
lean_dec(v___x_2195_);
lean_dec(v___x_2194_);
lean_dec(v___x_2193_);
return v_res_2198_;
}
}
LEAN_EXPORT uint8_t l_List_any___at___00Lean_checkTrustEvalAsAxioms_spec__1(lean_object* v___x_2199_, lean_object* v_x_2200_){
_start:
{
if (!lean_is_scalar(v_x_2200_))
{
lean_object* v_head_2202_; lean_object* v_tail_2203_; uint8_t v___x_2204_; 
v_head_2202_ = lean_ctor_get(v_x_2200_, 0);
v_tail_2203_ = lean_ctor_get(v_x_2200_, 1);
v___x_2204_ = l_Lean_Name_isPrefixOf(v___x_2199_, v_head_2202_);
if (v___x_2204_ == 0)
{
v_x_2200_ = v_tail_2203_;
goto _start;
}
else
{
return v___x_2204_;
}
}
else
{
uint8_t v___x_2201_; 
v___x_2201_ = 0;
return v___x_2201_;
}
}
}
LEAN_EXPORT lean_object* l_List_any___at___00Lean_checkTrustEvalAsAxioms_spec__1___boxed(lean_object* v___x_2206_, lean_object* v_x_2207_){
_start:
{
uint8_t v_res_2208_; lean_object* v_r_2209_; 
v_res_2208_ = l_List_any___at___00Lean_checkTrustEvalAsAxioms_spec__1(v___x_2206_, v_x_2207_);
lean_dec(v_x_2207_);
lean_dec(v___x_2206_);
v_r_2209_ = lean_box(v_res_2208_);
return v_r_2209_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__4___redArg(lean_object* v___x_2210_, lean_object* v___x_2211_, lean_object* v___x_2212_, lean_object* v_as_2213_, size_t v_sz_2214_, size_t v_i_2215_, lean_object* v_b_2216_){
_start:
{
lean_object* v_a_2219_; uint8_t v___x_2224_; 
v___x_2224_ = lean_usize_dec_lt(v_i_2215_, v_sz_2214_);
if (v___x_2224_ == 0)
{
uint8_t v_tag_2225_; 
v_tag_2225_ = 0;
struct lean_results_1 _res = {v_b_2216_, v_tag_2225_};
return _res;
}
else
{
lean_object* v_a_2226_; lean_object* v___x_2227_; 
v_a_2226_ = lean_array_uget_borrowed(v_as_2213_, v_i_2215_);
v___x_2227_ = l_Lean_nativeComputationAxiomPrefix_x3f(v_a_2226_);
if (lean_obj_tag(v___x_2227_) == 1)
{
lean_object* v_val_2228_; lean_object* v___x_2229_; uint8_t v___x_2230_; 
v_val_2228_ = lean_ctor_get(v___x_2227_, 0);
lean_inc(v_val_2228_);
lean_dec_ref_known(v___x_2227_, 1);
v___x_2229_ = l_Lean_privateToUserName(v_val_2228_);
v___x_2230_ = l_List_any___at___00Lean_checkTrustEvalAsAxioms_spec__1(v___x_2229_, v___x_2210_);
lean_dec(v___x_2229_);
if (v___x_2230_ == 0)
{
v_a_2219_ = v_b_2216_;
goto v___jp_2218_;
}
else
{
lean_object* v___x_2231_; 
v___x_2231_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___x_2211_, v_a_2226_);
if (lean_obj_tag(v___x_2231_) == 1)
{
lean_object* v_val_2232_; lean_object* v___x_2233_; uint8_t v___x_2234_; lean_object* v___x_2235_; lean_object* v___x_2236_; lean_object* v___x_2237_; 
v_val_2232_ = lean_ctor_get(v___x_2231_, 0);
lean_inc(v_val_2232_);
lean_dec_ref_known(v___x_2231_, 1);
v___x_2233_ = lean_unsigned_to_nat(0u);
v___x_2234_ = lean_nat_dec_eq(v___x_2212_, v___x_2233_);
v___x_2235_ = l_Lean_Syntax_getPos_x3f(v_val_2232_, v___x_2234_);
v___x_2236_ = l_Lean_Syntax_getTailPos_x3f(v_val_2232_, v___x_2234_);
v___x_2237_ = l_Array_findIdx_x3f_loop___at___00Lean_checkTrustEvalAsAxioms_spec__3(v___x_2235_, v___x_2212_, v___x_2236_, v_b_2216_, v___x_2233_);
lean_dec(v___x_2236_);
lean_dec(v___x_2235_);
if (lean_obj_tag(v___x_2237_) == 1)
{
lean_object* v_val_2238_; lean_object* v___x_2239_; uint8_t v___x_2240_; 
lean_dec(v_val_2232_);
v_val_2238_ = lean_ctor_get(v___x_2237_, 0);
lean_inc(v_val_2238_);
lean_dec_ref_known(v___x_2237_, 1);
v___x_2239_ = lean_array_get_size(v_b_2216_);
v___x_2240_ = lean_nat_dec_lt(v_val_2238_, v___x_2239_);
if (v___x_2240_ == 0)
{
lean_dec(v_val_2238_);
v_a_2219_ = v_b_2216_;
goto v___jp_2218_;
}
else
{
lean_object* v_v_2241_; lean_object* v_fst_2242_; lean_object* v_snd_2243_; lean_object* v___x_2245_; uint8_t v_isShared_2246_; uint8_t v_isSharedCheck_2254_; 
v_v_2241_ = lean_array_fget(v_b_2216_, v_val_2238_);
v_fst_2242_ = lean_ctor_get(v_v_2241_, 0);
v_snd_2243_ = lean_ctor_get(v_v_2241_, 1);
v_isSharedCheck_2254_ = !lean_is_exclusive(v_v_2241_);
if (v_isSharedCheck_2254_ == 0)
{
v___x_2245_ = v_v_2241_;
v_isShared_2246_ = v_isSharedCheck_2254_;
goto v_resetjp_2244_;
}
else
{
lean_inc(v_snd_2243_);
lean_inc(v_fst_2242_);
lean_dec(v_v_2241_);
v___x_2245_ = lean_box(0);
v_isShared_2246_ = v_isSharedCheck_2254_;
goto v_resetjp_2244_;
}
v_resetjp_2244_:
{
lean_object* v___x_2247_; lean_object* v_xs_x27_2248_; lean_object* v___x_2249_; lean_object* v___x_2251_; 
v___x_2247_ = lean_box(0);
v_xs_x27_2248_ = lean_array_fset(v_b_2216_, v_val_2238_, v___x_2247_);
lean_inc(v_a_2226_);
v___x_2249_ = lean_array_push(v_snd_2243_, v_a_2226_);
if (v_isShared_2246_ == 0)
{
lean_ctor_set(v___x_2245_, 1, v___x_2249_);
v___x_2251_ = v___x_2245_;
goto v_reusejp_2250_;
}
else
{
lean_object* v_reuseFailAlloc_2253_; 
v_reuseFailAlloc_2253_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2253_, 0, v_fst_2242_);
lean_ctor_set(v_reuseFailAlloc_2253_, 1, v___x_2249_);
v___x_2251_ = v_reuseFailAlloc_2253_;
goto v_reusejp_2250_;
}
v_reusejp_2250_:
{
lean_object* v___x_2252_; 
v___x_2252_ = lean_array_fset(v_xs_x27_2248_, v_val_2238_, v___x_2251_);
lean_dec(v_val_2238_);
v_a_2219_ = v___x_2252_;
goto v___jp_2218_;
}
}
}
}
else
{
lean_object* v___x_2255_; lean_object* v___x_2256_; lean_object* v___x_2257_; lean_object* v___x_2258_; lean_object* v___x_2259_; 
lean_dec(v___x_2237_);
v___x_2255_ = lean_unsigned_to_nat(1u);
v___x_2256_ = lean_mk_empty_array_with_capacity(v___x_2255_);
lean_inc(v_a_2226_);
v___x_2257_ = lean_array_push(v___x_2256_, v_a_2226_);
v___x_2258_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2258_, 0, v_val_2232_);
lean_ctor_set(v___x_2258_, 1, v___x_2257_);
v___x_2259_ = lean_array_push(v_b_2216_, v___x_2258_);
v_a_2219_ = v___x_2259_;
goto v___jp_2218_;
}
}
else
{
lean_dec(v___x_2231_);
v_a_2219_ = v_b_2216_;
goto v___jp_2218_;
}
}
}
else
{
lean_dec(v___x_2227_);
v_a_2219_ = v_b_2216_;
goto v___jp_2218_;
}
}
v___jp_2218_:
{
size_t v___x_2220_; size_t v___x_2221_; 
v___x_2220_ = ((size_t)1ULL);
v___x_2221_ = lean_usize_add(v_i_2215_, v___x_2220_);
v_i_2215_ = v___x_2221_;
v_b_2216_ = v_a_2219_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__4___redArg___boxed(lean_object* v___x_2260_, lean_object* v___x_2261_, lean_object* v___x_2262_, lean_object* v_as_2263_, lean_object* v_sz_2264_, lean_object* v_i_2265_, lean_object* v_b_2266_, lean_object* v___y_2267_){
_start:
{
size_t v_sz_boxed_2268_; size_t v_i_boxed_2269_; lean_object* v_res_2270_; 
v_sz_boxed_2268_ = lean_unbox_usize(v_sz_2264_);
lean_dec(v_sz_2264_);
v_i_boxed_2269_ = lean_unbox_usize(v_i_2265_);
lean_dec(v_i_2265_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__4___redArg(v___x_2260_, v___x_2261_, v___x_2262_, v_as_2263_, v_sz_boxed_2268_, v_i_boxed_2269_, v_b_2266_);
v_res_2270_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2270_, 0, _res.v0);
}
lean_dec_ref(v_as_2263_);
lean_dec(v___x_2262_);
lean_dec(v___x_2261_);
lean_dec(v___x_2260_);
return v_res_2270_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_checkTrustEvalAsAxioms_spec__0(lean_object* v_a_2271_, lean_object* v_a_2272_){
_start:
{
if (!lean_is_scalar(v_a_2271_))
{
lean_object* v_head_2274_; lean_object* v_tail_2275_; lean_object* v___x_2277_; uint8_t v_isShared_2278_; uint8_t v_isSharedCheck_2285_; 
v_head_2274_ = lean_ctor_get(v_a_2271_, 0);
v_tail_2275_ = lean_ctor_get(v_a_2271_, 1);
v_isSharedCheck_2285_ = !lean_is_exclusive(v_a_2271_);
if (v_isSharedCheck_2285_ == 0)
{
v___x_2277_ = v_a_2271_;
v_isShared_2278_ = v_isSharedCheck_2285_;
goto v_resetjp_2276_;
}
else
{
lean_inc(v_tail_2275_);
lean_inc(v_head_2274_);
lean_dec(v_a_2271_);
v___x_2277_ = lean_box(0);
v_isShared_2278_ = v_isSharedCheck_2285_;
goto v_resetjp_2276_;
}
v_resetjp_2276_:
{
lean_object* v___x_2279_; lean_object* v___x_2280_; lean_object* v___x_2282_; 
v___x_2279_ = l_Lean_Name_eraseMacroScopes(v_head_2274_);
lean_dec(v_head_2274_);
v___x_2280_ = l_Lean_privateToUserName(v___x_2279_);
if (v_isShared_2278_ == 0)
{
lean_ctor_set(v___x_2277_, 1, v_a_2272_);
lean_ctor_set(v___x_2277_, 0, v___x_2280_);
v___x_2282_ = v___x_2277_;
goto v_reusejp_2281_;
}
else
{
lean_object* v_reuseFailAlloc_2284_; 
v_reuseFailAlloc_2284_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2284_, 0, v___x_2280_);
lean_ctor_set(v_reuseFailAlloc_2284_, 1, v_a_2272_);
v___x_2282_ = v_reuseFailAlloc_2284_;
goto v_reusejp_2281_;
}
v_reusejp_2281_:
{
v_a_2271_ = v_tail_2275_;
v_a_2272_ = v___x_2282_;
goto _start;
}
}
}
else
{
lean_object* v___x_2273_; 
v___x_2273_ = l_List_reverse___redArg(v_a_2272_);
return v___x_2273_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_checkTrustEvalAsAxioms(lean_object* v_decl_2288_, lean_object* v_a_2289_, lean_object* v_a_2290_){
_start:
{
lean_object* v___x_2292_; lean_object* v___x_2293_; uint8_t v___x_2294_; 
v___x_2292_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_2289_);
v___x_2293_ = l_Lean_trustEvalAsAxioms;
v___x_2294_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v___x_2292_, v___x_2293_);
lean_dec_ref(v___x_2292_);
if (v___x_2294_ == 0)
{
lean_object* v___x_2295_; lean_object* v___x_2296_; lean_object* v___x_2297_; uint8_t v___x_2298_; 
lean_inc(v_decl_2288_);
v___x_2295_ = l_Lean_Declaration_getNativeComputationAxioms(v_decl_2288_);
v___x_2296_ = lean_array_get_size(v___x_2295_);
v___x_2297_ = lean_unsigned_to_nat(0u);
v___x_2298_ = lean_nat_dec_eq(v___x_2296_, v___x_2297_);
if (v___x_2298_ == 0)
{
lean_object* v___x_2299_; lean_object* v___x_2300_; lean_object* v_env_2301_; lean_object* v___x_2302_; lean_object* v_asyncMode_2303_; lean_object* v___x_2304_; lean_object* v___x_2305_; lean_object* v___x_2306_; lean_object* v___x_2307_; lean_object* v___x_2308_; lean_object* v___x_2309_; size_t v_sz_2310_; size_t v___x_2311_; lean_object* v___y_2312_; uint8_t v___y_2313_; 
v___x_2299_ = lean_box(1);
v___x_2300_ = lean_st_ref_get(v_a_2290_);
v_env_2301_ = lean_ctor_get(v___x_2300_, 0);
lean_inc_ref(v_env_2301_);
lean_dec(v___x_2300_);
v___x_2302_ = l_Lean_nativeComputationRefExt;
v_asyncMode_2303_ = lean_ctor_get(v___x_2302_, 2);
v___x_2304_ = lean_box(0);
v___x_2305_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_2299_, v___x_2302_, v_env_2301_, v_asyncMode_2303_, v___x_2304_, v___x_2298_);
lean_dec_ref(v_env_2301_);
v___x_2306_ = l_Lean_Declaration_getNames(v_decl_2288_);
v___x_2307_ = lean_box(0);
v___x_2308_ = l_List_mapTR_loop___at___00Lean_checkTrustEvalAsAxioms_spec__0(v___x_2306_, v___x_2307_);
v___x_2309_ = ((lean_object*)(l_Lean_checkTrustEvalAsAxioms___closed__0));
v_sz_2310_ = lean_array_size(v___x_2295_);
v___x_2311_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__4___redArg(v___x_2308_, v___x_2305_, v___x_2296_, v___x_2295_, v_sz_2310_, v___x_2311_, v___x_2309_);
v___y_2312_ = _res.v0;
v___y_2313_ = _res.v1;
}
lean_dec_ref(v___x_2295_);
lean_dec(v___x_2305_);
lean_dec(v___x_2308_);
if (v___y_2313_ == 0)
{
lean_object* v___x_2314_; size_t v_sz_2315_; lean_object* v___y_2316_; uint8_t v___y_2317_; 
v___x_2314_ = lean_box(0);
v_sz_2315_ = lean_array_size(v___y_2312_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7(v___x_2296_, v___y_2312_, v_sz_2315_, v___x_2311_, v___x_2314_, v_a_2289_, v_a_2290_);
v___y_2316_ = _res.v0;
v___y_2317_ = _res.v1;
}
lean_dec(v___y_2312_);
if (v___y_2317_ == 0)
{
uint8_t v_tag_2318_; 
lean_dec(v___y_2316_);
v_tag_2318_ = 0;
struct lean_results_1 _res = {v___x_2314_, v_tag_2318_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_2316_, v___y_2317_};
return _res;
}
}
else
{
uint8_t v_tag_2319_; 
v_tag_2319_ = 1;
struct lean_results_1 _res = {v___y_2312_, v_tag_2319_};
return _res;
}
}
else
{
lean_object* v___x_2320_; uint8_t v_tag_2321_; 
lean_dec_ref(v___x_2295_);
lean_dec(v_decl_2288_);
v___x_2320_ = lean_box(0);
v_tag_2321_ = 0;
struct lean_results_1 _res = {v___x_2320_, v_tag_2321_};
return _res;
}
}
else
{
lean_object* v___x_2322_; uint8_t v_tag_2323_; 
lean_dec(v_decl_2288_);
v___x_2322_ = lean_box(0);
v_tag_2323_ = 0;
struct lean_results_1 _res = {v___x_2322_, v_tag_2323_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_checkTrustEvalAsAxioms___boxed(lean_object* v_decl_2324_, lean_object* v_a_2325_, lean_object* v_a_2326_, lean_object* v_a_2327_){
_start:
{
lean_object* v_res_2328_; 
{
struct lean_results_1 _res = l_Lean_checkTrustEvalAsAxioms(v_decl_2324_, v_a_2325_, v_a_2326_);
v_res_2328_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2328_, 0, _res.v0);
}
lean_dec(v_a_2326_);
lean_dec_ref(v_a_2325_);
return v_res_2328_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__4(lean_object* v___x_2329_, lean_object* v___x_2330_, lean_object* v___x_2331_, lean_object* v_as_2332_, size_t v_sz_2333_, size_t v_i_2334_, lean_object* v_b_2335_, lean_object* v___y_2336_, lean_object* v___y_2337_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__4___redArg(v___x_2329_, v___x_2330_, v___x_2331_, v_as_2332_, v_sz_2333_, v_i_2334_, v_b_2335_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__4___boxed(lean_object* v___x_2341_, lean_object* v___x_2342_, lean_object* v___x_2343_, lean_object* v_as_2344_, lean_object* v_sz_2345_, lean_object* v_i_2346_, lean_object* v_b_2347_, lean_object* v___y_2348_, lean_object* v___y_2349_, lean_object* v___y_2350_){
_start:
{
size_t v_sz_boxed_2351_; size_t v_i_boxed_2352_; lean_object* v_res_2353_; 
v_sz_boxed_2351_ = lean_unbox_usize(v_sz_2345_);
lean_dec(v_sz_2345_);
v_i_boxed_2352_ = lean_unbox_usize(v_i_2346_);
lean_dec(v_i_2346_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__4(v___x_2341_, v___x_2342_, v___x_2343_, v_as_2344_, v_sz_boxed_2351_, v_i_boxed_2352_, v_b_2347_, v___y_2348_, v___y_2349_);
v_res_2353_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2353_, 0, _res.v0);
}
lean_dec(v___y_2349_);
lean_dec_ref(v___y_2348_);
lean_dec_ref(v_as_2344_);
lean_dec(v___x_2343_);
lean_dec(v___x_2342_);
lean_dec(v___x_2341_);
return v_res_2353_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_2403_; uint8_t v___x_2404_; lean_object* v___x_2405_; 
v___x_2403_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_initFn___closed__1_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2_));
v___x_2404_ = 0;
v___x_2405_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_initFn___closed__20_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2_));
return l_Lean_registerTraceClass(v___x_2403_, v___x_2404_, v___x_2405_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2____boxed(lean_object* v_a_2408_){
_start:
{
lean_object* v_res_2409_; 
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2_();
v_res_2409_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2409_, 0, _res.v0);
}
return v_res_2409_;
}
}
LEAN_EXPORT lean_object* l_Lean_recordOriginalConstKind(lean_object* v_env_2410_, lean_object* v_declName_2411_, uint8_t v_kind_2412_){
_start:
{
lean_object* v___x_2413_; uint8_t v___x_2414_; lean_object* v___x_2415_; lean_object* v___x_2416_; 
v___x_2413_ = l___private_Lean_OriginalConstKind_0__Lean_privateConstKindsExt;
v___x_2414_ = 0;
v___x_2415_ = lean_box(v_kind_2412_);
v___x_2416_ = l_Lean_MapDeclarationExtension_insert___redArg(v___x_2413_, v_env_2410_, v_declName_2411_, v___x_2415_, v___x_2414_);
return v___x_2416_;
}
}
LEAN_EXPORT lean_object* l_Lean_recordOriginalConstKind___boxed(lean_object* v_env_2417_, lean_object* v_declName_2418_, lean_object* v_kind_2419_){
_start:
{
uint8_t v_kind_boxed_2420_; lean_object* v_res_2421_; 
v_kind_boxed_2420_ = lean_unbox(v_kind_2419_);
v_res_2421_ = l_Lean_recordOriginalConstKind(v_env_2417_, v_declName_2418_, v_kind_boxed_2420_);
return v_res_2421_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(lean_object* v_env_2422_, lean_object* v___y_2423_){
_start:
{
lean_object* v___x_2425_; lean_object* v_nextMacroScope_2426_; lean_object* v_ngen_2427_; lean_object* v_auxDeclNGen_2428_; lean_object* v_traceState_2429_; lean_object* v_recordedDeps_2430_; lean_object* v_messages_2431_; lean_object* v_infoState_2432_; lean_object* v_snapshotTasks_2433_; lean_object* v___x_2435_; uint8_t v_isShared_2436_; uint8_t v_isSharedCheck_2444_; 
v___x_2425_ = lean_st_ref_take(v___y_2423_);
v_nextMacroScope_2426_ = lean_ctor_get(v___x_2425_, 1);
v_ngen_2427_ = lean_ctor_get(v___x_2425_, 2);
v_auxDeclNGen_2428_ = lean_ctor_get(v___x_2425_, 3);
v_traceState_2429_ = lean_ctor_get(v___x_2425_, 4);
v_recordedDeps_2430_ = lean_ctor_get(v___x_2425_, 6);
v_messages_2431_ = lean_ctor_get(v___x_2425_, 7);
v_infoState_2432_ = lean_ctor_get(v___x_2425_, 8);
v_snapshotTasks_2433_ = lean_ctor_get(v___x_2425_, 9);
v_isSharedCheck_2444_ = !lean_is_exclusive(v___x_2425_);
if (v_isSharedCheck_2444_ == 0)
{
lean_object* v_unused_2445_; lean_object* v_unused_2446_; 
v_unused_2445_ = lean_ctor_get(v___x_2425_, 5);
lean_dec(v_unused_2445_);
v_unused_2446_ = lean_ctor_get(v___x_2425_, 0);
lean_dec(v_unused_2446_);
v___x_2435_ = v___x_2425_;
v_isShared_2436_ = v_isSharedCheck_2444_;
goto v_resetjp_2434_;
}
else
{
lean_inc(v_snapshotTasks_2433_);
lean_inc(v_infoState_2432_);
lean_inc(v_messages_2431_);
lean_inc(v_recordedDeps_2430_);
lean_inc(v_traceState_2429_);
lean_inc(v_auxDeclNGen_2428_);
lean_inc(v_ngen_2427_);
lean_inc(v_nextMacroScope_2426_);
lean_dec(v___x_2425_);
v___x_2435_ = lean_box(0);
v_isShared_2436_ = v_isSharedCheck_2444_;
goto v_resetjp_2434_;
}
v_resetjp_2434_:
{
lean_object* v___x_2437_; lean_object* v___x_2438_; lean_object* v___x_2440_; 
v___x_2437_ = lean_box(0);
v___x_2438_ = lean_obj_once(&l_Lean_snapshotEnvLinterOptions___closed__2, &l_Lean_snapshotEnvLinterOptions___closed__2_once, _init_l_Lean_snapshotEnvLinterOptions___closed__2);
if (v_isShared_2436_ == 0)
{
lean_ctor_set(v___x_2435_, 5, v___x_2438_);
lean_ctor_set(v___x_2435_, 0, v_env_2422_);
v___x_2440_ = v___x_2435_;
goto v_reusejp_2439_;
}
else
{
lean_object* v_reuseFailAlloc_2443_; 
v_reuseFailAlloc_2443_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2443_, 0, v_env_2422_);
lean_ctor_set(v_reuseFailAlloc_2443_, 1, v_nextMacroScope_2426_);
lean_ctor_set(v_reuseFailAlloc_2443_, 2, v_ngen_2427_);
lean_ctor_set(v_reuseFailAlloc_2443_, 3, v_auxDeclNGen_2428_);
lean_ctor_set(v_reuseFailAlloc_2443_, 4, v_traceState_2429_);
lean_ctor_set(v_reuseFailAlloc_2443_, 5, v___x_2438_);
lean_ctor_set(v_reuseFailAlloc_2443_, 6, v_recordedDeps_2430_);
lean_ctor_set(v_reuseFailAlloc_2443_, 7, v_messages_2431_);
lean_ctor_set(v_reuseFailAlloc_2443_, 8, v_infoState_2432_);
lean_ctor_set(v_reuseFailAlloc_2443_, 9, v_snapshotTasks_2433_);
v___x_2440_ = v_reuseFailAlloc_2443_;
goto v_reusejp_2439_;
}
v_reusejp_2439_:
{
lean_object* v___x_2441_; uint8_t v_tag_2442_; 
v___x_2441_ = lean_st_ref_put(v___y_2423_, v___x_2440_);
v_tag_2442_ = 0;
struct lean_results_1 _res = {v___x_2437_, v_tag_2442_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg___boxed(lean_object* v_env_2447_, lean_object* v___y_2448_, lean_object* v___y_2449_){
_start:
{
lean_object* v_res_2450_; 
{
struct lean_results_1 _res = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v_env_2447_, v___y_2448_);
v_res_2450_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2450_, 0, _res.v0);
}
lean_dec(v___y_2448_);
return v_res_2450_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1(lean_object* v_env_2451_, lean_object* v___y_2452_, lean_object* v___y_2453_){
_start:
{
return l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v_env_2451_, v___y_2453_);
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___boxed(lean_object* v_env_2457_, lean_object* v___y_2458_, lean_object* v___y_2459_, lean_object* v___y_2460_){
_start:
{
lean_object* v_res_2461_; 
{
struct lean_results_1 _res = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1(v_env_2457_, v___y_2458_, v___y_2459_);
v_res_2461_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2461_, 0, _res.v0);
}
lean_dec(v___y_2459_);
lean_dec_ref(v___y_2458_);
return v_res_2461_;
}
}
static lean_object* _init_l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_2462_; lean_object* v___x_2463_; lean_object* v___x_2464_; 
v___x_2462_ = lean_box(0);
v___x_2463_ = l_Lean_interruptExceptionId;
v___x_2464_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2464_, 0, v___x_2463_);
lean_ctor_set(v___x_2464_, 1, v___x_2462_);
return v___x_2464_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3___redArg(){
_start:
{
lean_object* v___x_2466_; uint8_t v_tag_2467_; 
v___x_2466_ = lean_obj_once(&l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3___redArg___closed__0, &l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3___redArg___closed__0_once, _init_l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3___redArg___closed__0);
v_tag_2467_ = 1;
struct lean_results_1 _res = {v___x_2466_, v_tag_2467_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3___redArg___boxed(lean_object* v___y_2468_){
_start:
{
lean_object* v_res_2469_; 
{
struct lean_results_1 _res = l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3___redArg();
v_res_2469_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2469_, 0, _res.v0);
}
return v_res_2469_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__2___redArg(lean_object* v_msg_2470_, lean_object* v___y_2471_, lean_object* v___y_2472_){
_start:
{
lean_object* v_ref_2474_; lean_object* v___y_2475_; uint8_t v___y_2476_; lean_object* v___x_2477_; uint8_t v_tag_2478_; 
v_ref_2474_ = lean_ctor_get(v___y_2471_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15(v_msg_2470_, v___y_2471_, v___y_2472_);
v___y_2475_ = _res.v0;
v___y_2476_ = _res.v1;
}
lean_inc(v_ref_2474_);
v___x_2477_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2477_, 0, v_ref_2474_);
lean_ctor_set(v___x_2477_, 1, v___y_2475_);
v_tag_2478_ = 1;
struct lean_results_1 _res = {v___x_2477_, v_tag_2478_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_msg_2479_, lean_object* v___y_2480_, lean_object* v___y_2481_, lean_object* v___y_2482_){
_start:
{
lean_object* v_res_2483_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__2___redArg(v_msg_2479_, v___y_2480_, v___y_2481_);
v_res_2483_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2483_, 0, _res.v0);
}
lean_dec(v___y_2481_);
lean_dec_ref(v___y_2480_);
return v_res_2483_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0___redArg(lean_object* v_ex_2484_, lean_object* v___y_2485_, lean_object* v___y_2486_){
_start:
{
lean_object* v___y_2489_; lean_object* v___y_2490_; 
if (lean_obj_tag(v_ex_2484_) == 16)
{
lean_object* v___y_2495_; uint8_t v___y_2496_; uint8_t v_tag_2497_; 
{
struct lean_results_1 _res = l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3___redArg();
v___y_2495_ = _res.v0;
v___y_2496_ = _res.v1;
}
v_tag_2497_ = 1;
struct lean_results_1 _res = {v___y_2495_, v_tag_2497_};
return _res;
}
else
{
v___y_2489_ = v___y_2485_;
v___y_2490_ = v___y_2486_;
goto v___jp_2488_;
}
v___jp_2488_:
{
lean_object* v___x_2491_; lean_object* v___x_2492_; 
v___x_2491_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_2489_);
v___x_2492_ = l_Lean_Kernel_Exception_toMessageData(v_ex_2484_, v___x_2491_);
return l_Lean_throwError___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__2___redArg(v___x_2492_, v___y_2489_, v___y_2490_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0___redArg___boxed(lean_object* v_ex_2498_, lean_object* v___y_2499_, lean_object* v___y_2500_, lean_object* v___y_2501_){
_start:
{
lean_object* v_res_2502_; 
{
struct lean_results_1 _res = l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0___redArg(v_ex_2498_, v___y_2499_, v___y_2500_);
v_res_2502_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2502_, 0, _res.v0);
}
lean_dec(v___y_2500_);
lean_dec_ref(v___y_2499_);
return v_res_2502_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___redArg(lean_object* v_x_2503_, lean_object* v___y_2504_, lean_object* v___y_2505_){
_start:
{
if (lean_ptr_tag(v_x_2503_) == 0)
{
lean_object* v_a_2507_; 
v_a_2507_ = lean_ctor_get(v_x_2503_, 0);
lean_inc(v_a_2507_);
lean_dec_ref_known(v_x_2503_, 1);
return l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0___redArg(v_a_2507_, v___y_2504_, v___y_2505_);
}
else
{
lean_object* v_a_2510_; uint8_t v_tag_2511_; 
v_a_2510_ = lean_ctor_get(v_x_2503_, 0);
lean_inc(v_a_2510_);
lean_dec_ref_known(v_x_2503_, 1);
v_tag_2511_ = 0;
struct lean_results_1 _res = {v_a_2510_, v_tag_2511_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___redArg___boxed(lean_object* v_x_2512_, lean_object* v___y_2513_, lean_object* v___y_2514_, lean_object* v___y_2515_){
_start:
{
lean_object* v_res_2516_; 
{
struct lean_results_1 _res = l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___redArg(v_x_2512_, v___y_2513_, v___y_2514_);
v_res_2516_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2516_, 0, _res.v0);
}
lean_dec(v___y_2514_);
lean_dec_ref(v___y_2513_);
return v_res_2516_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__3(void){
_start:
{
lean_object* v___x_2523_; lean_object* v___x_2524_; 
v___x_2523_ = lean_unsigned_to_nat(1u);
v___x_2524_ = l_Lean_Level_ofNat(v___x_2523_);
return v___x_2524_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__4(void){
_start:
{
lean_object* v___x_2525_; lean_object* v___x_2526_; lean_object* v___x_2527_; 
v___x_2525_ = lean_box(0);
v___x_2526_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__3, &l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__3_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__3);
v___x_2527_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2527_, 0, v___x_2526_);
lean_ctor_set(v___x_2527_, 1, v___x_2525_);
return v___x_2527_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__5(void){
_start:
{
lean_object* v___x_2528_; lean_object* v___x_2529_; lean_object* v___x_2530_; 
v___x_2528_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__4, &l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__4_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__4);
v___x_2529_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__2));
v___x_2530_ = l_Lean_mkConst(v___x_2529_, v___x_2528_);
return v___x_2530_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__6(void){
_start:
{
lean_object* v___x_2531_; lean_object* v___x_2532_; 
v___x_2531_ = lean_unsigned_to_nat(0u);
v___x_2532_ = l_Lean_Level_ofNat(v___x_2531_);
return v___x_2532_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__7(void){
_start:
{
lean_object* v___x_2533_; lean_object* v___x_2534_; 
v___x_2533_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__6, &l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__6_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__6);
v___x_2534_ = l_Lean_mkSort(v___x_2533_);
return v___x_2534_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__11(void){
_start:
{
lean_object* v___x_2540_; lean_object* v___x_2541_; lean_object* v___x_2542_; 
v___x_2540_ = lean_box(0);
v___x_2541_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__10));
v___x_2542_ = l_Lean_mkConst(v___x_2541_, v___x_2540_);
return v___x_2542_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__12(void){
_start:
{
lean_object* v___x_2543_; lean_object* v___x_2544_; lean_object* v___x_2545_; lean_object* v___x_2546_; 
v___x_2543_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__11, &l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__11_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__11);
v___x_2544_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__7, &l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__7_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__7);
v___x_2545_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__5, &l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__5_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__5);
v___x_2546_ = l_Lean_mkAppB(v___x_2545_, v___x_2544_, v___x_2543_);
return v___x_2546_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg(lean_object* v_as_x27_2552_, lean_object* v_b_2553_, lean_object* v___y_2554_, lean_object* v___y_2555_){
_start:
{
if (!lean_is_scalar(v_as_x27_2552_))
{
lean_object* v_head_2558_; lean_object* v_tail_2559_; lean_object* v___x_2560_; lean_object* v_a_2562_; lean_object* v___x_2569_; lean_object* v___x_2570_; lean_object* v___x_2571_; uint8_t v___x_2572_; lean_object* v___x_2573_; lean_object* v___x_2574_; lean_object* v___x_2575_; lean_object* v_toCold_2576_; lean_object* v_env_2577_; lean_object* v_cancelTk_x3f_2578_; lean_object* v___x_2579_; lean_object* v___x_2580_; lean_object* v___y_2581_; uint8_t v___y_2582_; 
lean_dec_ref(v_b_2553_);
v_head_2558_ = lean_ctor_get(v_as_x27_2552_, 0);
v_tail_2559_ = lean_ctor_get(v_as_x27_2552_, 1);
v___x_2560_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__0));
v___x_2569_ = lean_box(0);
v___x_2570_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__12, &l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__12_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__12);
lean_inc(v_head_2558_);
v___x_2571_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2571_, 0, v_head_2558_);
lean_ctor_set(v___x_2571_, 1, v___x_2569_);
lean_ctor_set(v___x_2571_, 2, v___x_2570_);
v___x_2572_ = 0;
v___x_2573_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2573_, 0, v___x_2571_);
lean_ctor_set_uint8(v___x_2573_, sizeof(void*)*1, v___x_2572_);
v___x_2574_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2574_, 0, v___x_2573_);
v___x_2575_ = lean_st_ref_get(v___y_2555_);
v_toCold_2576_ = lean_ctor_get(v___y_2554_, 0);
v_env_2577_ = lean_ctor_get(v___x_2575_, 0);
lean_inc_ref(v_env_2577_);
lean_dec(v___x_2575_);
v_cancelTk_x3f_2578_ = lean_ctor_get(v_toCold_2576_, 10);
v___x_2579_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_2554_);
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_Environment_addDeclAux(v_env_2577_, v___x_2579_, v___x_2574_, v_cancelTk_x3f_2578_);
v___x_2580_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2580_, 0, _res.v0);
}
lean_dec_ref_known(v___x_2574_, 1);
lean_dec_ref(v___x_2579_);
{
struct lean_results_1 _res = l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___redArg(v___x_2580_, v___y_2554_, v___y_2555_);
v___y_2581_ = _res.v0;
v___y_2582_ = _res.v1;
}
if (v___y_2582_ == 0)
{
lean_object* v___y_2583_; uint8_t v___y_2584_; lean_object* v___x_2585_; uint8_t v_tag_2586_; 
{
struct lean_results_1 _res = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_2581_, v___y_2555_);
v___y_2583_ = _res.v0;
v___y_2584_ = _res.v1;
}
lean_dec(v___y_2583_);
v___x_2585_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__14));
v_tag_2586_ = 0;
struct lean_results_1 _res = {v___x_2585_, v_tag_2586_};
return _res;
}
else
{
v_a_2562_ = v___y_2581_;
goto v___jp_2561_;
}
v___jp_2561_:
{
uint8_t v___x_2563_; 
v___x_2563_ = l_Lean_Exception_isInterrupt(v_a_2562_);
if (v___x_2563_ == 0)
{
uint8_t v___x_2564_; 
lean_inc_ref(v_a_2562_);
v___x_2564_ = l_Lean_Exception_isRuntime(v_a_2562_);
if (v___x_2564_ == 0)
{
lean_dec_ref(v_a_2562_);
v_as_x27_2552_ = v_tail_2559_;
v_b_2553_ = v___x_2560_;
goto _start;
}
else
{
uint8_t v_tag_2567_; 
v_tag_2567_ = 1;
struct lean_results_1 _res = {v_a_2562_, v_tag_2567_};
return _res;
}
}
else
{
uint8_t v_tag_2568_; 
v_tag_2568_ = 1;
struct lean_results_1 _res = {v_a_2562_, v_tag_2568_};
return _res;
}
}
}
else
{
uint8_t v_tag_2557_; 
v_tag_2557_ = 0;
struct lean_results_1 _res = {v_b_2553_, v_tag_2557_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___boxed(lean_object* v_as_x27_2587_, lean_object* v_b_2588_, lean_object* v___y_2589_, lean_object* v___y_2590_, lean_object* v___y_2591_){
_start:
{
lean_object* v_res_2592_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg(v_as_x27_2587_, v_b_2588_, v___y_2589_, v___y_2590_);
v_res_2592_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2592_, 0, _res.v0);
}
lean_dec(v___y_2590_);
lean_dec_ref(v___y_2589_);
lean_dec(v_as_x27_2587_);
return v_res_2592_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom(lean_object* v_decl_2593_, lean_object* v_a_2594_, lean_object* v_a_2595_){
_start:
{
lean_object* v___y_2598_; lean_object* v___y_2599_; lean_object* v_a_2611_; lean_object* v_a_2617_; 
switch(lean_obj_tag(v_decl_2593_))
{
case 1:
{
lean_object* v_val_2622_; lean_object* v_toConstantVal_2623_; uint8_t v___x_2624_; lean_object* v___x_2625_; lean_object* v_fallbackDecl_2626_; lean_object* v___x_2627_; lean_object* v_toCold_2628_; lean_object* v_env_2629_; lean_object* v_cancelTk_x3f_2630_; lean_object* v___x_2631_; lean_object* v___x_2632_; lean_object* v___y_2633_; uint8_t v___y_2634_; 
v_val_2622_ = lean_ctor_get(v_decl_2593_, 0);
v_toConstantVal_2623_ = lean_ctor_get(v_val_2622_, 0);
v___x_2624_ = 0;
lean_inc_ref(v_toConstantVal_2623_);
v___x_2625_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2625_, 0, v_toConstantVal_2623_);
lean_ctor_set_uint8(v___x_2625_, sizeof(void*)*1, v___x_2624_);
v_fallbackDecl_2626_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_fallbackDecl_2626_, 0, v___x_2625_);
v___x_2627_ = lean_st_ref_get(v_a_2595_);
v_toCold_2628_ = lean_ctor_get(v_a_2594_, 0);
v_env_2629_ = lean_ctor_get(v___x_2627_, 0);
lean_inc_ref(v_env_2629_);
lean_dec(v___x_2627_);
v_cancelTk_x3f_2630_ = lean_ctor_get(v_toCold_2628_, 10);
v___x_2631_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_2594_);
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_Environment_addDeclAux(v_env_2629_, v___x_2631_, v_fallbackDecl_2626_, v_cancelTk_x3f_2630_);
v___x_2632_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2632_, 0, _res.v0);
}
lean_dec_ref_known(v_fallbackDecl_2626_, 1);
lean_dec_ref(v___x_2631_);
{
struct lean_results_1 _res = l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___redArg(v___x_2632_, v_a_2594_, v_a_2595_);
v___y_2633_ = _res.v0;
v___y_2634_ = _res.v1;
}
if (v___y_2634_ == 0)
{
lean_object* v___y_2635_; uint8_t v___y_2636_; lean_object* v___x_2637_; uint8_t v_tag_2638_; 
lean_dec_ref_known(v_decl_2593_, 1);
{
struct lean_results_1 _res = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_2633_, v_a_2595_);
v___y_2635_ = _res.v0;
v___y_2636_ = _res.v1;
}
lean_dec(v___y_2635_);
v___x_2637_ = lean_box(0);
v_tag_2638_ = 0;
struct lean_results_1 _res = {v___x_2637_, v_tag_2638_};
return _res;
}
else
{
v_a_2611_ = v___y_2633_;
goto v___jp_2610_;
}
}
case 2:
{
lean_object* v_val_2639_; lean_object* v_toConstantVal_2640_; uint8_t v___x_2641_; lean_object* v___x_2642_; lean_object* v_fallbackDecl_2643_; lean_object* v___x_2644_; lean_object* v_toCold_2645_; lean_object* v_env_2646_; lean_object* v_cancelTk_x3f_2647_; lean_object* v___x_2648_; lean_object* v___x_2649_; lean_object* v___y_2650_; uint8_t v___y_2651_; 
v_val_2639_ = lean_ctor_get(v_decl_2593_, 0);
v_toConstantVal_2640_ = lean_ctor_get(v_val_2639_, 0);
v___x_2641_ = 0;
lean_inc_ref(v_toConstantVal_2640_);
v___x_2642_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2642_, 0, v_toConstantVal_2640_);
lean_ctor_set_uint8(v___x_2642_, sizeof(void*)*1, v___x_2641_);
v_fallbackDecl_2643_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_fallbackDecl_2643_, 0, v___x_2642_);
v___x_2644_ = lean_st_ref_get(v_a_2595_);
v_toCold_2645_ = lean_ctor_get(v_a_2594_, 0);
v_env_2646_ = lean_ctor_get(v___x_2644_, 0);
lean_inc_ref(v_env_2646_);
lean_dec(v___x_2644_);
v_cancelTk_x3f_2647_ = lean_ctor_get(v_toCold_2645_, 10);
v___x_2648_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_2594_);
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_Environment_addDeclAux(v_env_2646_, v___x_2648_, v_fallbackDecl_2643_, v_cancelTk_x3f_2647_);
v___x_2649_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2649_, 0, _res.v0);
}
lean_dec_ref_known(v_fallbackDecl_2643_, 1);
lean_dec_ref(v___x_2648_);
{
struct lean_results_1 _res = l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___redArg(v___x_2649_, v_a_2594_, v_a_2595_);
v___y_2650_ = _res.v0;
v___y_2651_ = _res.v1;
}
if (v___y_2651_ == 0)
{
lean_object* v___y_2652_; uint8_t v___y_2653_; lean_object* v___x_2654_; uint8_t v_tag_2655_; 
lean_dec_ref_known(v_decl_2593_, 1);
{
struct lean_results_1 _res = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_2650_, v_a_2595_);
v___y_2652_ = _res.v0;
v___y_2653_ = _res.v1;
}
lean_dec(v___y_2652_);
v___x_2654_ = lean_box(0);
v_tag_2655_ = 0;
struct lean_results_1 _res = {v___x_2654_, v_tag_2655_};
return _res;
}
else
{
v_a_2617_ = v___y_2650_;
goto v___jp_2616_;
}
}
default: 
{
v___y_2598_ = v_a_2594_;
v___y_2599_ = v_a_2595_;
goto v___jp_2597_;
}
}
v___jp_2597_:
{
lean_object* v___x_2600_; lean_object* v___x_2601_; lean_object* v___x_2602_; lean_object* v___y_2603_; uint8_t v___y_2604_; 
v___x_2600_ = l_Lean_Declaration_getNames(v_decl_2593_);
v___x_2601_ = lean_box(0);
v___x_2602_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__0));
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg(v___x_2600_, v___x_2602_, v___y_2598_, v___y_2599_);
v___y_2603_ = _res.v0;
v___y_2604_ = _res.v1;
}
lean_dec(v___x_2600_);
if (v___y_2604_ == 0)
{
lean_object* v_fst_2605_; 
v_fst_2605_ = lean_ctor_get(v___y_2603_, 0);
lean_inc(v_fst_2605_);
lean_dec(v___y_2603_);
if (!lean_is_scalar(v_fst_2605_))
{
lean_object* v_val_2607_; uint8_t v_tag_2608_; 
v_val_2607_ = lean_ctor_get(v_fst_2605_, 0);
lean_inc(v_val_2607_);
lean_dec_ref_known(v_fst_2605_, 1);
v_tag_2608_ = 0;
struct lean_results_1 _res = {v_val_2607_, v_tag_2608_};
return _res;
}
else
{
uint8_t v_tag_2606_; 
v_tag_2606_ = 0;
struct lean_results_1 _res = {v___x_2601_, v_tag_2606_};
return _res;
}
}
else
{
uint8_t v_tag_2609_; 
v_tag_2609_ = 1;
struct lean_results_1 _res = {v___y_2603_, v_tag_2609_};
return _res;
}
}
v___jp_2610_:
{
uint8_t v___x_2612_; 
v___x_2612_ = l_Lean_Exception_isInterrupt(v_a_2611_);
if (v___x_2612_ == 0)
{
uint8_t v___x_2613_; 
lean_inc_ref(v_a_2611_);
v___x_2613_ = l_Lean_Exception_isRuntime(v_a_2611_);
if (v___x_2613_ == 0)
{
lean_dec_ref(v_a_2611_);
v___y_2598_ = v_a_2594_;
v___y_2599_ = v_a_2595_;
goto v___jp_2597_;
}
else
{
uint8_t v_tag_2614_; 
lean_dec(v_decl_2593_);
v_tag_2614_ = 1;
struct lean_results_1 _res = {v_a_2611_, v_tag_2614_};
return _res;
}
}
else
{
uint8_t v_tag_2615_; 
lean_dec(v_decl_2593_);
v_tag_2615_ = 1;
struct lean_results_1 _res = {v_a_2611_, v_tag_2615_};
return _res;
}
}
v___jp_2616_:
{
uint8_t v___x_2618_; 
v___x_2618_ = l_Lean_Exception_isInterrupt(v_a_2617_);
if (v___x_2618_ == 0)
{
uint8_t v___x_2619_; 
lean_inc_ref(v_a_2617_);
v___x_2619_ = l_Lean_Exception_isRuntime(v_a_2617_);
if (v___x_2619_ == 0)
{
lean_dec_ref(v_a_2617_);
v___y_2598_ = v_a_2594_;
v___y_2599_ = v_a_2595_;
goto v___jp_2597_;
}
else
{
uint8_t v_tag_2620_; 
lean_dec(v_decl_2593_);
v_tag_2620_ = 1;
struct lean_results_1 _res = {v_a_2617_, v_tag_2620_};
return _res;
}
}
else
{
uint8_t v_tag_2621_; 
lean_dec(v_decl_2593_);
v_tag_2621_ = 1;
struct lean_results_1 _res = {v_a_2617_, v_tag_2621_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom___boxed(lean_object* v_decl_2656_, lean_object* v_a_2657_, lean_object* v_a_2658_, lean_object* v_a_2659_){
_start:
{
lean_object* v_res_2660_; 
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom(v_decl_2656_, v_a_2657_, v_a_2658_);
v_res_2660_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2660_, 0, _res.v0);
}
lean_dec(v_a_2658_);
lean_dec_ref(v_a_2657_);
return v_res_2660_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0(lean_object* v_00_u03b1_2661_, lean_object* v_x_2662_, lean_object* v___y_2663_, lean_object* v___y_2664_){
_start:
{
return l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___redArg(v_x_2662_, v___y_2663_, v___y_2664_);
}
}
LEAN_EXPORT lean_object* l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___boxed(lean_object* v_00_u03b1_2668_, lean_object* v_x_2669_, lean_object* v___y_2670_, lean_object* v___y_2671_, lean_object* v___y_2672_){
_start:
{
lean_object* v_res_2673_; 
{
struct lean_results_1 _res = l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0(v_00_u03b1_2668_, v_x_2669_, v___y_2670_, v___y_2671_);
v_res_2673_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2673_, 0, _res.v0);
}
lean_dec(v___y_2671_);
lean_dec_ref(v___y_2670_);
return v_res_2673_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2(lean_object* v_as_2674_, lean_object* v_as_x27_2675_, lean_object* v_b_2676_, lean_object* v_a_2677_, lean_object* v___y_2678_, lean_object* v___y_2679_){
_start:
{
return l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg(v_as_x27_2675_, v_b_2676_, v___y_2678_, v___y_2679_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___boxed(lean_object* v_as_2683_, lean_object* v_as_x27_2684_, lean_object* v_b_2685_, lean_object* v_a_2686_, lean_object* v___y_2687_, lean_object* v___y_2688_, lean_object* v___y_2689_){
_start:
{
lean_object* v_res_2690_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2(v_as_2683_, v_as_x27_2684_, v_b_2685_, v_a_2686_, v___y_2687_, v___y_2688_);
v_res_2690_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2690_, 0, _res.v0);
}
lean_dec(v___y_2688_);
lean_dec_ref(v___y_2687_);
lean_dec(v_as_x27_2684_);
lean_dec(v_as_2683_);
return v_res_2690_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3(lean_object* v_00_u03b1_2691_, lean_object* v___y_2692_, lean_object* v___y_2693_){
_start:
{
return l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3___boxed(lean_object* v_00_u03b1_2697_, lean_object* v___y_2698_, lean_object* v___y_2699_, lean_object* v___y_2700_){
_start:
{
lean_object* v_res_2701_; 
{
struct lean_results_1 _res = l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3(v_00_u03b1_2697_, v___y_2698_, v___y_2699_);
v_res_2701_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2701_, 0, _res.v0);
}
lean_dec(v___y_2699_);
lean_dec_ref(v___y_2698_);
return v_res_2701_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0(lean_object* v_00_u03b1_2702_, lean_object* v_ex_2703_, lean_object* v___y_2704_, lean_object* v___y_2705_){
_start:
{
return l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0___redArg(v_ex_2703_, v___y_2704_, v___y_2705_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0___boxed(lean_object* v_00_u03b1_2709_, lean_object* v_ex_2710_, lean_object* v___y_2711_, lean_object* v___y_2712_, lean_object* v___y_2713_){
_start:
{
lean_object* v_res_2714_; 
{
struct lean_results_1 _res = l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0(v_00_u03b1_2709_, v_ex_2710_, v___y_2711_, v___y_2712_);
v_res_2714_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2714_, 0, _res.v0);
}
lean_dec(v___y_2712_);
lean_dec_ref(v___y_2711_);
return v_res_2714_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__2(lean_object* v_00_u03b1_2715_, lean_object* v_msg_2716_, lean_object* v___y_2717_, lean_object* v___y_2718_){
_start:
{
return l_Lean_throwError___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__2___redArg(v_msg_2716_, v___y_2717_, v___y_2718_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b1_2722_, lean_object* v_msg_2723_, lean_object* v___y_2724_, lean_object* v___y_2725_, lean_object* v___y_2726_){
_start:
{
lean_object* v_res_2727_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__2(v_00_u03b1_2722_, v_msg_2723_, v___y_2724_, v___y_2725_);
v_res_2727_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2727_, 0, _res.v0);
}
lean_dec(v___y_2725_);
lean_dec_ref(v___y_2724_);
return v_res_2727_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_2728_; lean_object* v___x_2729_; lean_object* v___x_2730_; 
v___x_2728_ = lean_unsigned_to_nat(32u);
v___x_2729_ = lean_mk_empty_array_with_capacity(v___x_2728_);
v___x_2730_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2730_, 0, v___x_2729_);
return v___x_2730_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg___closed__1(void){
_start:
{
size_t v___x_2731_; lean_object* v___x_2732_; lean_object* v___x_2733_; lean_object* v___x_2734_; lean_object* v___x_2735_; lean_object* v___x_2736_; 
v___x_2731_ = ((size_t)5ULL);
v___x_2732_ = lean_unsigned_to_nat(0u);
v___x_2733_ = lean_unsigned_to_nat(32u);
v___x_2734_ = lean_mk_empty_array_with_capacity(v___x_2733_);
v___x_2735_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg___closed__0);
v___x_2736_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2736_, 0, v___x_2735_);
lean_ctor_set(v___x_2736_, 1, v___x_2734_);
lean_ctor_set(v___x_2736_, 2, v___x_2732_);
lean_ctor_set(v___x_2736_, 3, v___x_2732_);
lean_ctor_set_usize(v___x_2736_, 4, v___x_2731_);
return v___x_2736_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg(lean_object* v___y_2737_){
_start:
{
lean_object* v___x_2739_; lean_object* v_traceState_2740_; lean_object* v_traces_2741_; lean_object* v___x_2742_; lean_object* v_traceState_2743_; lean_object* v_env_2744_; lean_object* v_nextMacroScope_2745_; lean_object* v_ngen_2746_; lean_object* v_auxDeclNGen_2747_; lean_object* v_cache_2748_; lean_object* v_recordedDeps_2749_; lean_object* v_messages_2750_; lean_object* v_infoState_2751_; lean_object* v_snapshotTasks_2752_; lean_object* v___x_2754_; uint8_t v_isShared_2755_; uint8_t v_isSharedCheck_2771_; 
v___x_2739_ = lean_st_ref_get(v___y_2737_);
v_traceState_2740_ = lean_ctor_get(v___x_2739_, 4);
lean_inc_ref(v_traceState_2740_);
lean_dec(v___x_2739_);
v_traces_2741_ = lean_ctor_get(v_traceState_2740_, 0);
lean_inc_ref(v_traces_2741_);
lean_dec_ref(v_traceState_2740_);
v___x_2742_ = lean_st_ref_take(v___y_2737_);
v_traceState_2743_ = lean_ctor_get(v___x_2742_, 4);
v_env_2744_ = lean_ctor_get(v___x_2742_, 0);
v_nextMacroScope_2745_ = lean_ctor_get(v___x_2742_, 1);
v_ngen_2746_ = lean_ctor_get(v___x_2742_, 2);
v_auxDeclNGen_2747_ = lean_ctor_get(v___x_2742_, 3);
v_cache_2748_ = lean_ctor_get(v___x_2742_, 5);
v_recordedDeps_2749_ = lean_ctor_get(v___x_2742_, 6);
v_messages_2750_ = lean_ctor_get(v___x_2742_, 7);
v_infoState_2751_ = lean_ctor_get(v___x_2742_, 8);
v_snapshotTasks_2752_ = lean_ctor_get(v___x_2742_, 9);
v_isSharedCheck_2771_ = !lean_is_exclusive(v___x_2742_);
if (v_isSharedCheck_2771_ == 0)
{
v___x_2754_ = v___x_2742_;
v_isShared_2755_ = v_isSharedCheck_2771_;
goto v_resetjp_2753_;
}
else
{
lean_inc(v_snapshotTasks_2752_);
lean_inc(v_infoState_2751_);
lean_inc(v_messages_2750_);
lean_inc(v_recordedDeps_2749_);
lean_inc(v_cache_2748_);
lean_inc(v_traceState_2743_);
lean_inc(v_auxDeclNGen_2747_);
lean_inc(v_ngen_2746_);
lean_inc(v_nextMacroScope_2745_);
lean_inc(v_env_2744_);
lean_dec(v___x_2742_);
v___x_2754_ = lean_box(0);
v_isShared_2755_ = v_isSharedCheck_2771_;
goto v_resetjp_2753_;
}
v_resetjp_2753_:
{
uint64_t v_tid_2756_; lean_object* v___x_2758_; uint8_t v_isShared_2759_; uint8_t v_isSharedCheck_2769_; 
v_tid_2756_ = lean_ctor_get_uint64(v_traceState_2743_, sizeof(void*)*1);
v_isSharedCheck_2769_ = !lean_is_exclusive(v_traceState_2743_);
if (v_isSharedCheck_2769_ == 0)
{
lean_object* v_unused_2770_; 
v_unused_2770_ = lean_ctor_get(v_traceState_2743_, 0);
lean_dec(v_unused_2770_);
v___x_2758_ = v_traceState_2743_;
v_isShared_2759_ = v_isSharedCheck_2769_;
goto v_resetjp_2757_;
}
else
{
lean_dec(v_traceState_2743_);
v___x_2758_ = lean_box(0);
v_isShared_2759_ = v_isSharedCheck_2769_;
goto v_resetjp_2757_;
}
v_resetjp_2757_:
{
lean_object* v___x_2760_; lean_object* v___x_2762_; 
v___x_2760_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg___closed__1);
if (v_isShared_2759_ == 0)
{
lean_ctor_set(v___x_2758_, 0, v___x_2760_);
v___x_2762_ = v___x_2758_;
goto v_reusejp_2761_;
}
else
{
lean_object* v_reuseFailAlloc_2768_; 
v_reuseFailAlloc_2768_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2768_, 0, v___x_2760_);
lean_ctor_set_uint64(v_reuseFailAlloc_2768_, sizeof(void*)*1, v_tid_2756_);
v___x_2762_ = v_reuseFailAlloc_2768_;
goto v_reusejp_2761_;
}
v_reusejp_2761_:
{
lean_object* v___x_2764_; 
if (v_isShared_2755_ == 0)
{
lean_ctor_set(v___x_2754_, 4, v___x_2762_);
v___x_2764_ = v___x_2754_;
goto v_reusejp_2763_;
}
else
{
lean_object* v_reuseFailAlloc_2767_; 
v_reuseFailAlloc_2767_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2767_, 0, v_env_2744_);
lean_ctor_set(v_reuseFailAlloc_2767_, 1, v_nextMacroScope_2745_);
lean_ctor_set(v_reuseFailAlloc_2767_, 2, v_ngen_2746_);
lean_ctor_set(v_reuseFailAlloc_2767_, 3, v_auxDeclNGen_2747_);
lean_ctor_set(v_reuseFailAlloc_2767_, 4, v___x_2762_);
lean_ctor_set(v_reuseFailAlloc_2767_, 5, v_cache_2748_);
lean_ctor_set(v_reuseFailAlloc_2767_, 6, v_recordedDeps_2749_);
lean_ctor_set(v_reuseFailAlloc_2767_, 7, v_messages_2750_);
lean_ctor_set(v_reuseFailAlloc_2767_, 8, v_infoState_2751_);
lean_ctor_set(v_reuseFailAlloc_2767_, 9, v_snapshotTasks_2752_);
v___x_2764_ = v_reuseFailAlloc_2767_;
goto v_reusejp_2763_;
}
v_reusejp_2763_:
{
lean_object* v___x_2765_; uint8_t v_tag_2766_; 
v___x_2765_ = lean_st_ref_put(v___y_2737_, v___x_2764_);
v_tag_2766_ = 0;
struct lean_results_1 _res = {v_traces_2741_, v_tag_2766_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg___boxed(lean_object* v___y_2772_, lean_object* v___y_2773_){
_start:
{
lean_object* v_res_2774_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg(v___y_2772_);
v_res_2774_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2774_, 0, _res.v0);
}
lean_dec(v___y_2772_);
return v_res_2774_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1(lean_object* v___y_2775_, lean_object* v___y_2776_){
_start:
{
return l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg(v___y_2776_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___boxed(lean_object* v___y_2780_, lean_object* v___y_2781_, lean_object* v___y_2782_){
_start:
{
lean_object* v_res_2783_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1(v___y_2780_, v___y_2781_);
v_res_2783_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2783_, 0, _res.v0);
}
lean_dec(v___y_2781_);
lean_dec_ref(v___y_2780_);
return v_res_2783_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_profileitM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__3___redArg(lean_object* v_category_2784_, lean_object* v_opts_2785_, lean_object* v_act_2786_, lean_object* v_decl_2787_, lean_object* v___y_2788_, lean_object* v___y_2789_){
_start:
{
lean_object* v___x_2791_; 
lean_inc(v___y_2789_);
lean_inc_ref(v___y_2788_);
v___x_2791_ = lean_apply_2(v_act_2786_, v___y_2788_, v___y_2789_);
return l_Lean_profileitIOUnsafe___redArg(v_category_2784_, v_opts_2785_, v___x_2791_, v_decl_2787_);
}
}
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__3___redArg___boxed(lean_object* v_category_2794_, lean_object* v_opts_2795_, lean_object* v_act_2796_, lean_object* v_decl_2797_, lean_object* v___y_2798_, lean_object* v___y_2799_, lean_object* v___y_2800_){
_start:
{
lean_object* v_res_2801_; 
{
struct lean_results_1 _res = l_Lean_profileitM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__3___redArg(v_category_2794_, v_opts_2795_, v_act_2796_, v_decl_2797_, v___y_2798_, v___y_2799_);
v_res_2801_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2801_, 0, _res.v0);
}
lean_dec(v___y_2799_);
lean_dec_ref(v___y_2798_);
lean_dec_ref(v_opts_2795_);
lean_dec_ref(v_category_2794_);
return v_res_2801_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_profileitM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__3(lean_object* v_00_u03b1_2802_, lean_object* v_category_2803_, lean_object* v_opts_2804_, lean_object* v_act_2805_, lean_object* v_decl_2806_, lean_object* v___y_2807_, lean_object* v___y_2808_){
_start:
{
return l_Lean_profileitM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__3___redArg(v_category_2803_, v_opts_2804_, v_act_2805_, v_decl_2806_, v___y_2807_, v___y_2808_);
}
}
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__3___boxed(lean_object* v_00_u03b1_2812_, lean_object* v_category_2813_, lean_object* v_opts_2814_, lean_object* v_act_2815_, lean_object* v_decl_2816_, lean_object* v___y_2817_, lean_object* v___y_2818_, lean_object* v___y_2819_){
_start:
{
lean_object* v_res_2820_; 
{
struct lean_results_1 _res = l_Lean_profileitM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__3(v_00_u03b1_2812_, v_category_2813_, v_opts_2814_, v_act_2815_, v_decl_2816_, v___y_2817_, v___y_2818_);
v_res_2820_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2820_, 0, _res.v0);
}
lean_dec(v___y_2818_);
lean_dec_ref(v___y_2817_);
lean_dec_ref(v_opts_2814_);
lean_dec_ref(v_category_2813_);
return v_res_2820_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__0(lean_object* v_a_2821_, lean_object* v_a_2822_){
_start:
{
if (!lean_is_scalar(v_a_2821_))
{
lean_object* v_head_2824_; lean_object* v_tail_2825_; lean_object* v___x_2827_; uint8_t v_isShared_2828_; uint8_t v_isSharedCheck_2834_; 
v_head_2824_ = lean_ctor_get(v_a_2821_, 0);
v_tail_2825_ = lean_ctor_get(v_a_2821_, 1);
v_isSharedCheck_2834_ = !lean_is_exclusive(v_a_2821_);
if (v_isSharedCheck_2834_ == 0)
{
v___x_2827_ = v_a_2821_;
v_isShared_2828_ = v_isSharedCheck_2834_;
goto v_resetjp_2826_;
}
else
{
lean_inc(v_tail_2825_);
lean_inc(v_head_2824_);
lean_dec(v_a_2821_);
v___x_2827_ = lean_box(0);
v_isShared_2828_ = v_isSharedCheck_2834_;
goto v_resetjp_2826_;
}
v_resetjp_2826_:
{
lean_object* v___x_2829_; lean_object* v___x_2831_; 
v___x_2829_ = l_Lean_MessageData_ofName(v_head_2824_);
if (v_isShared_2828_ == 0)
{
lean_ctor_set(v___x_2827_, 1, v_a_2822_);
lean_ctor_set(v___x_2827_, 0, v___x_2829_);
v___x_2831_ = v___x_2827_;
goto v_reusejp_2830_;
}
else
{
lean_object* v_reuseFailAlloc_2833_; 
v_reuseFailAlloc_2833_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2833_, 0, v___x_2829_);
lean_ctor_set(v_reuseFailAlloc_2833_, 1, v_a_2822_);
v___x_2831_ = v_reuseFailAlloc_2833_;
goto v_reusejp_2830_;
}
v_reusejp_2830_:
{
v_a_2821_ = v_tail_2825_;
v_a_2822_ = v___x_2831_;
goto _start;
}
}
}
else
{
lean_object* v___x_2823_; 
v___x_2823_ = l_List_reverse___redArg(v_a_2822_);
return v___x_2823_;
}
}
}
static lean_object* _init_l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__0___closed__1(void){
_start:
{
lean_object* v___x_2836_; lean_object* v___x_2837_; 
v___x_2836_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__0___closed__0));
v___x_2837_ = l_Lean_stringToMessageData(v___x_2836_);
return v___x_2837_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__0(lean_object* v_decl_2838_, lean_object* v_x_2839_, lean_object* v___y_2840_, lean_object* v___y_2841_){
_start:
{
lean_object* v___x_2843_; lean_object* v___x_2844_; lean_object* v___x_2845_; lean_object* v___x_2846_; lean_object* v___x_2847_; lean_object* v___x_2848_; uint8_t v_tag_2849_; 
v___x_2843_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__0___closed__1, &l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__0___closed__1_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__0___closed__1);
v___x_2844_ = l_Lean_Declaration_getTopLevelNames(v_decl_2838_);
v___x_2845_ = lean_box(0);
v___x_2846_ = l_List_mapTR_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__0(v___x_2844_, v___x_2845_);
v___x_2847_ = l_Lean_MessageData_ofList(v___x_2846_);
v___x_2848_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2848_, 0, v___x_2843_);
lean_ctor_set(v___x_2848_, 1, v___x_2847_);
v_tag_2849_ = 0;
struct lean_results_1 _res = {v___x_2848_, v_tag_2849_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__0___boxed(lean_object* v_decl_2850_, lean_object* v_x_2851_, lean_object* v___y_2852_, lean_object* v___y_2853_, lean_object* v___y_2854_){
_start:
{
lean_object* v_res_2855_; 
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__0(v_decl_2850_, v_x_2851_, v___y_2852_, v___y_2853_);
v_res_2855_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2855_, 0, _res.v0);
}
lean_dec(v___y_2853_);
lean_dec_ref(v___y_2852_);
lean_dec_ref(v_x_2851_);
return v_res_2855_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__2_spec__4(size_t v_sz_2856_, size_t v_i_2857_, lean_object* v_bs_2858_){
_start:
{
uint8_t v___x_2859_; 
v___x_2859_ = lean_usize_dec_lt(v_i_2857_, v_sz_2856_);
if (v___x_2859_ == 0)
{
return v_bs_2858_;
}
else
{
lean_object* v_v_2860_; lean_object* v_msg_2861_; lean_object* v___x_2862_; lean_object* v_bs_x27_2863_; size_t v___x_2864_; size_t v___x_2865_; lean_object* v___x_2866_; 
v_v_2860_ = lean_array_uget_borrowed(v_bs_2858_, v_i_2857_);
v_msg_2861_ = lean_ctor_get(v_v_2860_, 1);
lean_inc_ref(v_msg_2861_);
v___x_2862_ = lean_unsigned_to_nat(0u);
v_bs_x27_2863_ = lean_array_uset(v_bs_2858_, v_i_2857_, v___x_2862_);
v___x_2864_ = ((size_t)1ULL);
v___x_2865_ = lean_usize_add(v_i_2857_, v___x_2864_);
v___x_2866_ = lean_array_uset(v_bs_x27_2863_, v_i_2857_, v_msg_2861_);
v_i_2857_ = v___x_2865_;
v_bs_2858_ = v___x_2866_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__2_spec__4___boxed(lean_object* v_sz_2868_, lean_object* v_i_2869_, lean_object* v_bs_2870_){
_start:
{
size_t v_sz_boxed_2871_; size_t v_i_boxed_2872_; lean_object* v_res_2873_; 
v_sz_boxed_2871_ = lean_unbox_usize(v_sz_2868_);
lean_dec(v_sz_2868_);
v_i_boxed_2872_ = lean_unbox_usize(v_i_2869_);
lean_dec(v_i_2869_);
v_res_2873_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__2_spec__4(v_sz_boxed_2871_, v_i_boxed_2872_, v_bs_2870_);
return v_res_2873_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__2(lean_object* v_oldTraces_2874_, lean_object* v_data_2875_, lean_object* v_ref_2876_, lean_object* v_msg_2877_, lean_object* v___y_2878_, lean_object* v___y_2879_){
_start:
{
lean_object* v_toCold_2881_; lean_object* v_currRecDepth_2882_; lean_object* v_ref_2883_; uint16_t v_optionFlags_2884_; uint8_t v_suppressElabErrors_2885_; uint8_t v_checkDeprecated_2886_; uint8_t v_isRecordingDeps_2887_; lean_object* v_ref_2888_; lean_object* v___x_2889_; lean_object* v___x_2890_; lean_object* v_traceState_2891_; lean_object* v_traces_2892_; lean_object* v___x_2893_; size_t v_sz_2894_; size_t v___x_2895_; lean_object* v___x_2896_; lean_object* v_msg_2897_; lean_object* v___y_2898_; uint8_t v___y_2899_; lean_object* v___x_2900_; lean_object* v_traceState_2901_; lean_object* v_env_2902_; lean_object* v_nextMacroScope_2903_; lean_object* v_ngen_2904_; lean_object* v_auxDeclNGen_2905_; lean_object* v_cache_2906_; lean_object* v_recordedDeps_2907_; lean_object* v_messages_2908_; lean_object* v_infoState_2909_; lean_object* v_snapshotTasks_2910_; lean_object* v___x_2912_; uint8_t v_isShared_2913_; uint8_t v_isSharedCheck_2931_; 
v_toCold_2881_ = lean_ctor_get(v___y_2878_, 0);
v_currRecDepth_2882_ = lean_ctor_get(v___y_2878_, 1);
v_ref_2883_ = lean_ctor_get(v___y_2878_, 2);
v_optionFlags_2884_ = lean_ctor_get_uint16(v___y_2878_, sizeof(void*)*3);
v_suppressElabErrors_2885_ = lean_ctor_get_uint8(v___y_2878_, sizeof(void*)*3 + 2);
v_checkDeprecated_2886_ = lean_ctor_get_uint8(v___y_2878_, sizeof(void*)*3 + 3);
v_isRecordingDeps_2887_ = lean_ctor_get_uint8(v___y_2878_, sizeof(void*)*3 + 4);
v_ref_2888_ = l_Lean_replaceRef(v_ref_2876_, v_ref_2883_);
lean_inc(v_currRecDepth_2882_);
lean_inc_ref(v_toCold_2881_);
v___x_2889_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_2889_, 0, v_toCold_2881_);
lean_ctor_set(v___x_2889_, 1, v_currRecDepth_2882_);
lean_ctor_set(v___x_2889_, 2, v_ref_2888_);
lean_ctor_set_uint16(v___x_2889_, sizeof(void*)*3, v_optionFlags_2884_);
lean_ctor_set_uint8(v___x_2889_, sizeof(void*)*3 + 2, v_suppressElabErrors_2885_);
lean_ctor_set_uint8(v___x_2889_, sizeof(void*)*3 + 3, v_checkDeprecated_2886_);
lean_ctor_set_uint8(v___x_2889_, sizeof(void*)*3 + 4, v_isRecordingDeps_2887_);
v___x_2890_ = lean_st_ref_get(v___y_2879_);
v_traceState_2891_ = lean_ctor_get(v___x_2890_, 4);
lean_inc_ref(v_traceState_2891_);
lean_dec(v___x_2890_);
v_traces_2892_ = lean_ctor_get(v_traceState_2891_, 0);
lean_inc_ref(v_traces_2892_);
lean_dec_ref(v_traceState_2891_);
v___x_2893_ = l_Lean_PersistentArray_toArray___redArg(v_traces_2892_);
lean_dec_ref(v_traces_2892_);
v_sz_2894_ = lean_array_size(v___x_2893_);
v___x_2895_ = ((size_t)0ULL);
v___x_2896_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__2_spec__4(v_sz_2894_, v___x_2895_, v___x_2893_);
v_msg_2897_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_msg_2897_, 0, v_data_2875_);
lean_ctor_set(v_msg_2897_, 1, v_msg_2877_);
lean_ctor_set(v_msg_2897_, 2, v___x_2896_);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15(v_msg_2897_, v___x_2889_, v___y_2879_);
v___y_2898_ = _res.v0;
v___y_2899_ = _res.v1;
}
lean_dec_ref_known(v___x_2889_, 3);
v___x_2900_ = lean_st_ref_take(v___y_2879_);
v_traceState_2901_ = lean_ctor_get(v___x_2900_, 4);
v_env_2902_ = lean_ctor_get(v___x_2900_, 0);
v_nextMacroScope_2903_ = lean_ctor_get(v___x_2900_, 1);
v_ngen_2904_ = lean_ctor_get(v___x_2900_, 2);
v_auxDeclNGen_2905_ = lean_ctor_get(v___x_2900_, 3);
v_cache_2906_ = lean_ctor_get(v___x_2900_, 5);
v_recordedDeps_2907_ = lean_ctor_get(v___x_2900_, 6);
v_messages_2908_ = lean_ctor_get(v___x_2900_, 7);
v_infoState_2909_ = lean_ctor_get(v___x_2900_, 8);
v_snapshotTasks_2910_ = lean_ctor_get(v___x_2900_, 9);
v_isSharedCheck_2931_ = !lean_is_exclusive(v___x_2900_);
if (v_isSharedCheck_2931_ == 0)
{
v___x_2912_ = v___x_2900_;
v_isShared_2913_ = v_isSharedCheck_2931_;
goto v_resetjp_2911_;
}
else
{
lean_inc(v_snapshotTasks_2910_);
lean_inc(v_infoState_2909_);
lean_inc(v_messages_2908_);
lean_inc(v_recordedDeps_2907_);
lean_inc(v_cache_2906_);
lean_inc(v_traceState_2901_);
lean_inc(v_auxDeclNGen_2905_);
lean_inc(v_ngen_2904_);
lean_inc(v_nextMacroScope_2903_);
lean_inc(v_env_2902_);
lean_dec(v___x_2900_);
v___x_2912_ = lean_box(0);
v_isShared_2913_ = v_isSharedCheck_2931_;
goto v_resetjp_2911_;
}
v_resetjp_2911_:
{
uint64_t v_tid_2914_; lean_object* v___x_2916_; uint8_t v_isShared_2917_; uint8_t v_isSharedCheck_2929_; 
v_tid_2914_ = lean_ctor_get_uint64(v_traceState_2901_, sizeof(void*)*1);
v_isSharedCheck_2929_ = !lean_is_exclusive(v_traceState_2901_);
if (v_isSharedCheck_2929_ == 0)
{
lean_object* v_unused_2930_; 
v_unused_2930_ = lean_ctor_get(v_traceState_2901_, 0);
lean_dec(v_unused_2930_);
v___x_2916_ = v_traceState_2901_;
v_isShared_2917_ = v_isSharedCheck_2929_;
goto v_resetjp_2915_;
}
else
{
lean_dec(v_traceState_2901_);
v___x_2916_ = lean_box(0);
v_isShared_2917_ = v_isSharedCheck_2929_;
goto v_resetjp_2915_;
}
v_resetjp_2915_:
{
lean_object* v___x_2918_; lean_object* v___x_2919_; lean_object* v___x_2920_; lean_object* v___x_2922_; 
v___x_2918_ = lean_box(0);
v___x_2919_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2919_, 0, v_ref_2876_);
lean_ctor_set(v___x_2919_, 1, v___y_2898_);
v___x_2920_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_2874_, v___x_2919_);
if (v_isShared_2917_ == 0)
{
lean_ctor_set(v___x_2916_, 0, v___x_2920_);
v___x_2922_ = v___x_2916_;
goto v_reusejp_2921_;
}
else
{
lean_object* v_reuseFailAlloc_2928_; 
v_reuseFailAlloc_2928_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2928_, 0, v___x_2920_);
lean_ctor_set_uint64(v_reuseFailAlloc_2928_, sizeof(void*)*1, v_tid_2914_);
v___x_2922_ = v_reuseFailAlloc_2928_;
goto v_reusejp_2921_;
}
v_reusejp_2921_:
{
lean_object* v___x_2924_; 
if (v_isShared_2913_ == 0)
{
lean_ctor_set(v___x_2912_, 4, v___x_2922_);
v___x_2924_ = v___x_2912_;
goto v_reusejp_2923_;
}
else
{
lean_object* v_reuseFailAlloc_2927_; 
v_reuseFailAlloc_2927_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2927_, 0, v_env_2902_);
lean_ctor_set(v_reuseFailAlloc_2927_, 1, v_nextMacroScope_2903_);
lean_ctor_set(v_reuseFailAlloc_2927_, 2, v_ngen_2904_);
lean_ctor_set(v_reuseFailAlloc_2927_, 3, v_auxDeclNGen_2905_);
lean_ctor_set(v_reuseFailAlloc_2927_, 4, v___x_2922_);
lean_ctor_set(v_reuseFailAlloc_2927_, 5, v_cache_2906_);
lean_ctor_set(v_reuseFailAlloc_2927_, 6, v_recordedDeps_2907_);
lean_ctor_set(v_reuseFailAlloc_2927_, 7, v_messages_2908_);
lean_ctor_set(v_reuseFailAlloc_2927_, 8, v_infoState_2909_);
lean_ctor_set(v_reuseFailAlloc_2927_, 9, v_snapshotTasks_2910_);
v___x_2924_ = v_reuseFailAlloc_2927_;
goto v_reusejp_2923_;
}
v_reusejp_2923_:
{
lean_object* v___x_2925_; uint8_t v_tag_2926_; 
v___x_2925_ = lean_st_ref_put(v___y_2879_, v___x_2924_);
v_tag_2926_ = 0;
struct lean_results_1 _res = {v___x_2918_, v_tag_2926_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__2___boxed(lean_object* v_oldTraces_2932_, lean_object* v_data_2933_, lean_object* v_ref_2934_, lean_object* v_msg_2935_, lean_object* v___y_2936_, lean_object* v___y_2937_, lean_object* v___y_2938_){
_start:
{
lean_object* v_res_2939_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__2(v_oldTraces_2932_, v_data_2933_, v_ref_2934_, v_msg_2935_, v___y_2936_, v___y_2937_);
v_res_2939_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2939_, 0, _res.v0);
}
lean_dec(v___y_2937_);
lean_dec_ref(v___y_2936_);
return v_res_2939_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__3___redArg(lean_object* v_x_2940_){
_start:
{
if (lean_ptr_tag(v_x_2940_) == 0)
{
lean_object* v_a_2942_; uint8_t v_tag_2943_; 
v_a_2942_ = lean_ctor_get(v_x_2940_, 0);
v_tag_2943_ = 1;
lean_inc(v_a_2942_);
struct lean_results_1 _res = {v_a_2942_, v_tag_2943_};
return _res;
}
else
{
lean_object* v_a_2944_; uint8_t v_tag_2945_; 
v_a_2944_ = lean_ctor_get(v_x_2940_, 0);
v_tag_2945_ = 0;
lean_inc(v_a_2944_);
struct lean_results_1 _res = {v_a_2944_, v_tag_2945_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__3___redArg___boxed(lean_object* v_x_2946_, lean_object* v___y_2947_){
_start:
{
lean_object* v_res_2948_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__3___redArg(v_x_2946_);
v_res_2948_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2948_, 0, _res.v0);
}
lean_dec_ref(v_x_2946_);
return v_res_2948_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__4(lean_object* v_e_2949_){
_start:
{
if (lean_ptr_tag(v_e_2949_) == 0)
{
uint8_t v___x_2950_; 
v___x_2950_ = 2;
return v___x_2950_;
}
else
{
uint8_t v___x_2951_; 
v___x_2951_ = 0;
return v___x_2951_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__4___boxed(lean_object* v_e_2952_){
_start:
{
uint8_t v_res_2953_; lean_object* v_r_2954_; 
v_res_2953_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__4(v_e_2952_);
lean_dec_ref(v_e_2952_);
v_r_2954_ = lean_box(v_res_2953_);
return v_r_2954_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__1(void){
_start:
{
lean_object* v___x_2956_; lean_object* v___x_2957_; 
v___x_2956_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__0));
v___x_2957_ = l_Lean_stringToMessageData(v___x_2956_);
return v___x_2957_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2(lean_object* v_cls_2958_, uint8_t v_collapsed_2959_, lean_object* v_tag_2960_, lean_object* v_opts_2961_, uint8_t v_clsEnabled_2962_, lean_object* v_oldTraces_2963_, lean_object* v_msg_2964_, lean_object* v_resStartStop_2965_, lean_object* v___y_2966_, lean_object* v___y_2967_){
_start:
{
lean_object* v_fst_2969_; lean_object* v_snd_2970_; lean_object* v___y_2972_; lean_object* v___y_2973_; lean_object* v_data_2974_; lean_object* v_fst_2979_; lean_object* v_snd_2980_; lean_object* v___x_2981_; uint8_t v___x_2982_; lean_object* v___y_2984_; lean_object* v_a_2985_; uint8_t v___y_3000_; double v___y_3033_; 
v_fst_2969_ = lean_ctor_get(v_resStartStop_2965_, 0);
lean_inc(v_fst_2969_);
v_snd_2970_ = lean_ctor_get(v_resStartStop_2965_, 1);
lean_inc(v_snd_2970_);
lean_dec_ref(v_resStartStop_2965_);
v_fst_2979_ = lean_ctor_get(v_snd_2970_, 0);
lean_inc(v_fst_2979_);
v_snd_2980_ = lean_ctor_get(v_snd_2970_, 1);
lean_inc(v_snd_2980_);
lean_dec(v_snd_2970_);
v___x_2981_ = l_Lean_trace_profiler;
v___x_2982_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v_opts_2961_, v___x_2981_);
if (v___x_2982_ == 0)
{
v___y_3000_ = v___x_2982_;
goto v___jp_2999_;
}
else
{
lean_object* v___x_3038_; uint8_t v___x_3039_; 
v___x_3038_ = l_Lean_trace_profiler_useHeartbeats;
v___x_3039_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v_opts_2961_, v___x_3038_);
if (v___x_3039_ == 0)
{
lean_object* v___x_3040_; lean_object* v___x_3041_; double v___x_3042_; double v___x_3043_; double v___x_3044_; 
v___x_3040_ = l_Lean_trace_profiler_threshold;
v___x_3041_ = l_Lean_Option_get___at___00__private_Lean_AddDecl_0__Lean_kernelMaxRecDepth_spec__0(v_opts_2961_, v___x_3040_);
v___x_3042_ = lean_float_of_nat(v___x_3041_);
lean_dec(v___x_3041_);
v___x_3043_ = lean_float_of_bits(4652007308841189376ULL);
v___x_3044_ = lean_float_div(v___x_3042_, v___x_3043_);
v___y_3033_ = v___x_3044_;
goto v___jp_3032_;
}
else
{
lean_object* v___x_3045_; lean_object* v___x_3046_; double v___x_3047_; 
v___x_3045_ = l_Lean_trace_profiler_threshold;
v___x_3046_ = l_Lean_Option_get___at___00__private_Lean_AddDecl_0__Lean_kernelMaxRecDepth_spec__0(v_opts_2961_, v___x_3045_);
v___x_3047_ = lean_float_of_nat(v___x_3046_);
lean_dec(v___x_3046_);
v___y_3033_ = v___x_3047_;
goto v___jp_3032_;
}
}
v___jp_2971_:
{
lean_object* v___y_2975_; uint8_t v___y_2976_; 
lean_inc(v___y_2973_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__2(v_oldTraces_2963_, v_data_2974_, v___y_2973_, v___y_2972_, v___y_2966_, v___y_2967_);
v___y_2975_ = _res.v0;
v___y_2976_ = _res.v1;
}
if (v___y_2976_ == 0)
{
lean_object* v___y_2977_; uint8_t v___y_2978_; 
lean_dec(v___y_2975_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__3___redArg(v_fst_2969_);
v___y_2977_ = _res.v0;
v___y_2978_ = _res.v1;
}
lean_dec(v_fst_2969_);
struct lean_results_1 _res = {v___y_2977_, v___y_2978_};
return _res;
}
else
{
lean_dec(v_fst_2969_);
struct lean_results_1 _res = {v___y_2975_, v___y_2976_};
return _res;
}
}
v___jp_2983_:
{
uint8_t v_result_2986_; lean_object* v___x_2987_; lean_object* v___x_2988_; double v___x_2989_; lean_object* v_data_2990_; 
v_result_2986_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__4(v_fst_2969_);
v___x_2987_ = lean_box(v_result_2986_);
v___x_2988_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2988_, 0, v___x_2987_);
v___x_2989_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_2960_);
lean_inc_ref(v___x_2988_);
lean_inc(v_cls_2958_);
v_data_2990_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_2990_, 0, v_cls_2958_);
lean_ctor_set(v_data_2990_, 1, v___x_2988_);
lean_ctor_set(v_data_2990_, 2, v_tag_2960_);
lean_ctor_set_float(v_data_2990_, sizeof(void*)*3, v___x_2989_);
lean_ctor_set_float(v_data_2990_, sizeof(void*)*3 + 8, v___x_2989_);
lean_ctor_set_uint8(v_data_2990_, sizeof(void*)*3 + 16, v_collapsed_2959_);
if (v___x_2982_ == 0)
{
lean_dec_ref_known(v___x_2988_, 1);
lean_dec(v_snd_2980_);
lean_dec(v_fst_2979_);
lean_dec_ref(v_tag_2960_);
lean_dec(v_cls_2958_);
v___y_2972_ = v_a_2985_;
v___y_2973_ = v___y_2984_;
v_data_2974_ = v_data_2990_;
goto v___jp_2971_;
}
else
{
lean_object* v_data_2991_; double v___x_2992_; double v___x_2993_; 
lean_dec_ref_known(v_data_2990_, 3);
v_data_2991_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_2991_, 0, v_cls_2958_);
lean_ctor_set(v_data_2991_, 1, v___x_2988_);
lean_ctor_set(v_data_2991_, 2, v_tag_2960_);
v___x_2992_ = lean_unbox_float(v_fst_2979_);
lean_dec(v_fst_2979_);
lean_ctor_set_float(v_data_2991_, sizeof(void*)*3, v___x_2992_);
v___x_2993_ = lean_unbox_float(v_snd_2980_);
lean_dec(v_snd_2980_);
lean_ctor_set_float(v_data_2991_, sizeof(void*)*3 + 8, v___x_2993_);
lean_ctor_set_uint8(v_data_2991_, sizeof(void*)*3 + 16, v_collapsed_2959_);
v___y_2972_ = v_a_2985_;
v___y_2973_ = v___y_2984_;
v_data_2974_ = v_data_2991_;
goto v___jp_2971_;
}
}
v___jp_2994_:
{
lean_object* v_ref_2995_; lean_object* v___x_2996_; 
v_ref_2995_ = lean_ctor_get(v___y_2966_, 2);
lean_inc(v___y_2967_);
lean_inc_ref(v___y_2966_);
lean_inc(v_fst_2969_);
v___x_2996_ = lean_apply_4(v_msg_2964_, v_fst_2969_, v___y_2966_, v___y_2967_, lean_box(0));
if (lean_ptr_tag(v___x_2996_) == 0)
{
lean_object* v_a_2997_; 
v_a_2997_ = lean_ctor_get(v___x_2996_, 0);
lean_inc(v_a_2997_);
lean_dec_ref_known(v___x_2996_, 1);
v___y_2984_ = v_ref_2995_;
v_a_2985_ = v_a_2997_;
goto v___jp_2983_;
}
else
{
lean_object* v___x_2998_; 
lean_dec_ref_known(v___x_2996_, 1);
v___x_2998_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__1);
v___y_2984_ = v_ref_2995_;
v_a_2985_ = v___x_2998_;
goto v___jp_2983_;
}
}
v___jp_2999_:
{
if (v_clsEnabled_2962_ == 0)
{
if (v___y_3000_ == 0)
{
lean_object* v___x_3001_; lean_object* v_traceState_3002_; lean_object* v_env_3003_; lean_object* v_nextMacroScope_3004_; lean_object* v_ngen_3005_; lean_object* v_auxDeclNGen_3006_; lean_object* v_cache_3007_; lean_object* v_recordedDeps_3008_; lean_object* v_messages_3009_; lean_object* v_infoState_3010_; lean_object* v_snapshotTasks_3011_; lean_object* v___x_3013_; uint8_t v_isShared_3014_; uint8_t v_isSharedCheck_3031_; 
lean_dec(v_snd_2980_);
lean_dec(v_fst_2979_);
lean_dec_ref(v_msg_2964_);
lean_dec_ref(v_tag_2960_);
lean_dec(v_cls_2958_);
v___x_3001_ = lean_st_ref_take(v___y_2967_);
v_traceState_3002_ = lean_ctor_get(v___x_3001_, 4);
v_env_3003_ = lean_ctor_get(v___x_3001_, 0);
v_nextMacroScope_3004_ = lean_ctor_get(v___x_3001_, 1);
v_ngen_3005_ = lean_ctor_get(v___x_3001_, 2);
v_auxDeclNGen_3006_ = lean_ctor_get(v___x_3001_, 3);
v_cache_3007_ = lean_ctor_get(v___x_3001_, 5);
v_recordedDeps_3008_ = lean_ctor_get(v___x_3001_, 6);
v_messages_3009_ = lean_ctor_get(v___x_3001_, 7);
v_infoState_3010_ = lean_ctor_get(v___x_3001_, 8);
v_snapshotTasks_3011_ = lean_ctor_get(v___x_3001_, 9);
v_isSharedCheck_3031_ = !lean_is_exclusive(v___x_3001_);
if (v_isSharedCheck_3031_ == 0)
{
v___x_3013_ = v___x_3001_;
v_isShared_3014_ = v_isSharedCheck_3031_;
goto v_resetjp_3012_;
}
else
{
lean_inc(v_snapshotTasks_3011_);
lean_inc(v_infoState_3010_);
lean_inc(v_messages_3009_);
lean_inc(v_recordedDeps_3008_);
lean_inc(v_cache_3007_);
lean_inc(v_traceState_3002_);
lean_inc(v_auxDeclNGen_3006_);
lean_inc(v_ngen_3005_);
lean_inc(v_nextMacroScope_3004_);
lean_inc(v_env_3003_);
lean_dec(v___x_3001_);
v___x_3013_ = lean_box(0);
v_isShared_3014_ = v_isSharedCheck_3031_;
goto v_resetjp_3012_;
}
v_resetjp_3012_:
{
uint64_t v_tid_3015_; lean_object* v_traces_3016_; lean_object* v___x_3018_; uint8_t v_isShared_3019_; uint8_t v_isSharedCheck_3030_; 
v_tid_3015_ = lean_ctor_get_uint64(v_traceState_3002_, sizeof(void*)*1);
v_traces_3016_ = lean_ctor_get(v_traceState_3002_, 0);
v_isSharedCheck_3030_ = !lean_is_exclusive(v_traceState_3002_);
if (v_isSharedCheck_3030_ == 0)
{
v___x_3018_ = v_traceState_3002_;
v_isShared_3019_ = v_isSharedCheck_3030_;
goto v_resetjp_3017_;
}
else
{
lean_inc(v_traces_3016_);
lean_dec(v_traceState_3002_);
v___x_3018_ = lean_box(0);
v_isShared_3019_ = v_isSharedCheck_3030_;
goto v_resetjp_3017_;
}
v_resetjp_3017_:
{
lean_object* v___x_3020_; lean_object* v___x_3022_; 
v___x_3020_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_2963_, v_traces_3016_);
lean_dec_ref(v_traces_3016_);
if (v_isShared_3019_ == 0)
{
lean_ctor_set(v___x_3018_, 0, v___x_3020_);
v___x_3022_ = v___x_3018_;
goto v_reusejp_3021_;
}
else
{
lean_object* v_reuseFailAlloc_3029_; 
v_reuseFailAlloc_3029_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_3029_, 0, v___x_3020_);
lean_ctor_set_uint64(v_reuseFailAlloc_3029_, sizeof(void*)*1, v_tid_3015_);
v___x_3022_ = v_reuseFailAlloc_3029_;
goto v_reusejp_3021_;
}
v_reusejp_3021_:
{
lean_object* v___x_3024_; 
if (v_isShared_3014_ == 0)
{
lean_ctor_set(v___x_3013_, 4, v___x_3022_);
v___x_3024_ = v___x_3013_;
goto v_reusejp_3023_;
}
else
{
lean_object* v_reuseFailAlloc_3028_; 
v_reuseFailAlloc_3028_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3028_, 0, v_env_3003_);
lean_ctor_set(v_reuseFailAlloc_3028_, 1, v_nextMacroScope_3004_);
lean_ctor_set(v_reuseFailAlloc_3028_, 2, v_ngen_3005_);
lean_ctor_set(v_reuseFailAlloc_3028_, 3, v_auxDeclNGen_3006_);
lean_ctor_set(v_reuseFailAlloc_3028_, 4, v___x_3022_);
lean_ctor_set(v_reuseFailAlloc_3028_, 5, v_cache_3007_);
lean_ctor_set(v_reuseFailAlloc_3028_, 6, v_recordedDeps_3008_);
lean_ctor_set(v_reuseFailAlloc_3028_, 7, v_messages_3009_);
lean_ctor_set(v_reuseFailAlloc_3028_, 8, v_infoState_3010_);
lean_ctor_set(v_reuseFailAlloc_3028_, 9, v_snapshotTasks_3011_);
v___x_3024_ = v_reuseFailAlloc_3028_;
goto v_reusejp_3023_;
}
v_reusejp_3023_:
{
lean_object* v___x_3025_; lean_object* v___y_3026_; uint8_t v___y_3027_; 
v___x_3025_ = lean_st_ref_put(v___y_2967_, v___x_3024_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__3___redArg(v_fst_2969_);
v___y_3026_ = _res.v0;
v___y_3027_ = _res.v1;
}
lean_dec(v_fst_2969_);
struct lean_results_1 _res = {v___y_3026_, v___y_3027_};
return _res;
}
}
}
}
}
else
{
goto v___jp_2994_;
}
}
else
{
goto v___jp_2994_;
}
}
v___jp_3032_:
{
double v___x_3034_; double v___x_3035_; double v___x_3036_; uint8_t v___x_3037_; 
v___x_3034_ = lean_unbox_float(v_snd_2980_);
v___x_3035_ = lean_unbox_float(v_fst_2979_);
v___x_3036_ = lean_float_sub(v___x_3034_, v___x_3035_);
v___x_3037_ = lean_float_decLt(v___y_3033_, v___x_3036_);
v___y_3000_ = v___x_3037_;
goto v___jp_2999_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___boxed(lean_object* v_cls_3048_, lean_object* v_collapsed_3049_, lean_object* v_tag_3050_, lean_object* v_opts_3051_, lean_object* v_clsEnabled_3052_, lean_object* v_oldTraces_3053_, lean_object* v_msg_3054_, lean_object* v_resStartStop_3055_, lean_object* v___y_3056_, lean_object* v___y_3057_, lean_object* v___y_3058_){
_start:
{
uint8_t v_collapsed_boxed_3059_; uint8_t v_clsEnabled_boxed_3060_; lean_object* v_res_3061_; 
v_collapsed_boxed_3059_ = lean_unbox(v_collapsed_3049_);
v_clsEnabled_boxed_3060_ = lean_unbox(v_clsEnabled_3052_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2(v_cls_3048_, v_collapsed_boxed_3059_, v_tag_3050_, v_opts_3051_, v_clsEnabled_boxed_3060_, v_oldTraces_3053_, v_msg_3054_, v_resStartStop_3055_, v___y_3056_, v___y_3057_);
v_res_3061_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3061_, 0, _res.v0);
}
lean_dec(v___y_3057_);
lean_dec_ref(v___y_3056_);
lean_dec_ref(v_opts_3051_);
return v_res_3061_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1(lean_object* v_decl_3064_, lean_object* v___x_3065_, uint8_t v___x_3066_, lean_object* v___x_3067_, lean_object* v___f_3068_, lean_object* v___y_3069_, lean_object* v___y_3070_){
_start:
{
lean_object* v___y_3073_; lean_object* v_a_3074_; lean_object* v___y_3081_; lean_object* v_a_3082_; lean_object* v_toCold_3088_; lean_object* v_options_3089_; uint8_t v_hasTrace_3090_; 
v_toCold_3088_ = lean_ctor_get(v___y_3069_, 0);
v_options_3089_ = lean_ctor_get(v_toCold_3088_, 2);
v_hasTrace_3090_ = lean_ctor_get_uint8(v_options_3089_, sizeof(void*)*1);
if (v_hasTrace_3090_ == 0)
{
lean_object* v_cancelTk_x3f_3091_; lean_object* v___y_3092_; uint8_t v___y_3093_; 
lean_dec_ref(v___f_3068_);
lean_dec_ref(v___x_3067_);
lean_dec(v___x_3065_);
v_cancelTk_x3f_3091_ = lean_ctor_get(v_toCold_3088_, 10);
lean_inc(v_decl_3064_);
{
struct lean_results_1 _res = l_Lean_warnIfUsesSorry(v_decl_3064_, v___y_3069_, v___y_3070_);
v___y_3092_ = _res.v0;
v___y_3093_ = _res.v1;
}
if (v___y_3093_ == 0)
{
lean_object* v___y_3094_; uint8_t v___y_3095_; 
lean_dec(v___y_3092_);
lean_inc(v_decl_3064_);
{
struct lean_results_1 _res = l_Lean_checkTrustEvalAsAxioms(v_decl_3064_, v___y_3069_, v___y_3070_);
v___y_3094_ = _res.v0;
v___y_3095_ = _res.v1;
}
if (v___y_3095_ == 0)
{
lean_object* v___x_3096_; lean_object* v_env_3097_; lean_object* v___x_3098_; lean_object* v___x_3099_; lean_object* v___y_3100_; uint8_t v___y_3101_; 
lean_dec(v___y_3094_);
v___x_3096_ = lean_st_ref_get(v___y_3070_);
v_env_3097_ = lean_ctor_get(v___x_3096_, 0);
lean_inc_ref(v_env_3097_);
lean_dec(v___x_3096_);
v___x_3098_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_3069_);
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_Environment_addDeclAux(v_env_3097_, v___x_3098_, v_decl_3064_, v_cancelTk_x3f_3091_);
v___x_3099_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3099_, 0, _res.v0);
}
lean_dec_ref(v___x_3098_);
{
struct lean_results_1 _res = l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___redArg(v___x_3099_, v___y_3069_, v___y_3070_);
v___y_3100_ = _res.v0;
v___y_3101_ = _res.v1;
}
if (v___y_3101_ == 0)
{
lean_dec(v_decl_3064_);
return l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_3100_, v___y_3070_);
}
else
{
lean_object* v___x_3104_; 
lean_inc(v___y_3100_);
v___x_3104_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3104_, 0, v___y_3100_);
v___y_3081_ = v___x_3104_;
v_a_3082_ = v___y_3100_;
goto v___jp_3080_;
}
}
else
{
lean_dec(v_decl_3064_);
struct lean_results_1 _res = {v___y_3094_, v___y_3095_};
return _res;
}
}
else
{
lean_dec(v_decl_3064_);
struct lean_results_1 _res = {v___y_3092_, v___y_3093_};
return _res;
}
}
else
{
lean_object* v_cancelTk_x3f_3105_; lean_object* v_inheritedTraceOptions_3106_; lean_object* v___x_3107_; lean_object* v___x_3108_; uint8_t v___x_3109_; lean_object* v___y_3111_; lean_object* v___y_3112_; lean_object* v_a_3113_; lean_object* v___y_3127_; lean_object* v___y_3128_; lean_object* v_a_3129_; lean_object* v___y_3132_; lean_object* v___y_3133_; lean_object* v_a_3134_; lean_object* v___y_3140_; lean_object* v___y_3141_; lean_object* v_a_3142_; lean_object* v___y_3153_; lean_object* v___y_3154_; lean_object* v_a_3155_; lean_object* v___y_3158_; lean_object* v___y_3159_; lean_object* v_a_3160_; 
v_cancelTk_x3f_3105_ = lean_ctor_get(v_toCold_3088_, 10);
v_inheritedTraceOptions_3106_ = lean_ctor_get(v_toCold_3088_, 11);
v___x_3107_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0));
lean_inc(v___x_3065_);
v___x_3108_ = l_Lean_Name_append(v___x_3107_, v___x_3065_);
v___x_3109_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3106_, v_options_3089_, v___x_3108_);
lean_dec(v___x_3108_);
if (v___x_3109_ == 0)
{
lean_object* v___x_3198_; uint8_t v___x_3199_; 
v___x_3198_ = l_Lean_trace_profiler;
v___x_3199_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v_options_3089_, v___x_3198_);
if (v___x_3199_ == 0)
{
lean_object* v___y_3200_; uint8_t v___y_3201_; 
lean_dec_ref(v___f_3068_);
lean_dec_ref(v___x_3067_);
lean_dec(v___x_3065_);
lean_inc(v_decl_3064_);
{
struct lean_results_1 _res = l_Lean_warnIfUsesSorry(v_decl_3064_, v___y_3069_, v___y_3070_);
v___y_3200_ = _res.v0;
v___y_3201_ = _res.v1;
}
if (v___y_3201_ == 0)
{
lean_object* v___y_3202_; uint8_t v___y_3203_; 
lean_dec(v___y_3200_);
lean_inc(v_decl_3064_);
{
struct lean_results_1 _res = l_Lean_checkTrustEvalAsAxioms(v_decl_3064_, v___y_3069_, v___y_3070_);
v___y_3202_ = _res.v0;
v___y_3203_ = _res.v1;
}
if (v___y_3203_ == 0)
{
lean_object* v___x_3204_; lean_object* v_env_3205_; lean_object* v___x_3206_; lean_object* v___x_3207_; lean_object* v___y_3208_; uint8_t v___y_3209_; 
lean_dec(v___y_3202_);
v___x_3204_ = lean_st_ref_get(v___y_3070_);
v_env_3205_ = lean_ctor_get(v___x_3204_, 0);
lean_inc_ref(v_env_3205_);
lean_dec(v___x_3204_);
v___x_3206_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_3069_);
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_Environment_addDeclAux(v_env_3205_, v___x_3206_, v_decl_3064_, v_cancelTk_x3f_3105_);
v___x_3207_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3207_, 0, _res.v0);
}
lean_dec_ref(v___x_3206_);
{
struct lean_results_1 _res = l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___redArg(v___x_3207_, v___y_3069_, v___y_3070_);
v___y_3208_ = _res.v0;
v___y_3209_ = _res.v1;
}
if (v___y_3209_ == 0)
{
lean_dec(v_decl_3064_);
return l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_3208_, v___y_3070_);
}
else
{
lean_object* v___x_3212_; 
lean_inc(v___y_3208_);
v___x_3212_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3212_, 0, v___y_3208_);
v___y_3073_ = v___x_3212_;
v_a_3074_ = v___y_3208_;
goto v___jp_3072_;
}
}
else
{
lean_dec(v_decl_3064_);
struct lean_results_1 _res = {v___y_3202_, v___y_3203_};
return _res;
}
}
else
{
lean_dec(v_decl_3064_);
struct lean_results_1 _res = {v___y_3200_, v___y_3201_};
return _res;
}
}
else
{
goto v___jp_3165_;
}
}
else
{
goto v___jp_3165_;
}
v___jp_3110_:
{
lean_object* v___x_3114_; double v___x_3115_; double v___x_3116_; double v___x_3117_; double v___x_3118_; double v___x_3119_; lean_object* v___x_3120_; lean_object* v___x_3121_; lean_object* v___x_3122_; lean_object* v___x_3123_; 
v___x_3114_ = lean_io_mono_nanos_now();
v___x_3115_ = lean_float_of_nat(v___y_3112_);
lean_dec(v___y_3112_);
v___x_3116_ = lean_float_of_bits(4741671816366391296ULL);
v___x_3117_ = lean_float_div(v___x_3115_, v___x_3116_);
v___x_3118_ = lean_float_of_nat(v___x_3114_);
lean_dec(v___x_3114_);
v___x_3119_ = lean_float_div(v___x_3118_, v___x_3116_);
v___x_3120_ = lean_box_float(v___x_3117_);
v___x_3121_ = lean_box_float(v___x_3119_);
v___x_3122_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3122_, 0, v___x_3120_);
lean_ctor_set(v___x_3122_, 1, v___x_3121_);
v___x_3123_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3123_, 0, v_a_3113_);
lean_ctor_set(v___x_3123_, 1, v___x_3122_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2(v___x_3065_, v___x_3066_, v___x_3067_, v_options_3089_, v___x_3109_, v___y_3111_, v___f_3068_, v___x_3123_, v___y_3069_, v___y_3070_);
}
v___jp_3126_:
{
lean_object* v___x_3130_; 
v___x_3130_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3130_, 0, v_a_3129_);
v___y_3111_ = v___y_3127_;
v___y_3112_ = v___y_3128_;
v_a_3113_ = v___x_3130_;
goto v___jp_3110_;
}
v___jp_3131_:
{
uint8_t v___x_3135_; 
v___x_3135_ = l_Lean_Exception_isInterrupt(v_a_3134_);
if (v___x_3135_ == 0)
{
uint8_t v___x_3136_; 
lean_inc_ref(v_a_3134_);
v___x_3136_ = l_Lean_Exception_isRuntime(v_a_3134_);
if (v___x_3136_ == 0)
{
lean_object* v___y_3137_; uint8_t v___y_3138_; 
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom(v_decl_3064_, v___y_3069_, v___y_3070_);
v___y_3137_ = _res.v0;
v___y_3138_ = _res.v1;
}
if (v___y_3138_ == 0)
{
lean_dec(v___y_3137_);
v___y_3127_ = v___y_3132_;
v___y_3128_ = v___y_3133_;
v_a_3129_ = v_a_3134_;
goto v___jp_3126_;
}
else
{
lean_dec_ref(v_a_3134_);
v___y_3127_ = v___y_3132_;
v___y_3128_ = v___y_3133_;
v_a_3129_ = v___y_3137_;
goto v___jp_3126_;
}
}
else
{
lean_dec(v_decl_3064_);
v___y_3127_ = v___y_3132_;
v___y_3128_ = v___y_3133_;
v_a_3129_ = v_a_3134_;
goto v___jp_3126_;
}
}
else
{
lean_dec(v_decl_3064_);
v___y_3127_ = v___y_3132_;
v___y_3128_ = v___y_3133_;
v_a_3129_ = v_a_3134_;
goto v___jp_3126_;
}
}
v___jp_3139_:
{
lean_object* v___x_3143_; double v___x_3144_; double v___x_3145_; lean_object* v___x_3146_; lean_object* v___x_3147_; lean_object* v___x_3148_; lean_object* v___x_3149_; 
v___x_3143_ = lean_io_get_num_heartbeats();
v___x_3144_ = lean_float_of_nat(v___y_3141_);
lean_dec(v___y_3141_);
v___x_3145_ = lean_float_of_nat(v___x_3143_);
lean_dec(v___x_3143_);
v___x_3146_ = lean_box_float(v___x_3144_);
v___x_3147_ = lean_box_float(v___x_3145_);
v___x_3148_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3148_, 0, v___x_3146_);
lean_ctor_set(v___x_3148_, 1, v___x_3147_);
v___x_3149_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3149_, 0, v_a_3142_);
lean_ctor_set(v___x_3149_, 1, v___x_3148_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2(v___x_3065_, v___x_3066_, v___x_3067_, v_options_3089_, v___x_3109_, v___y_3140_, v___f_3068_, v___x_3149_, v___y_3069_, v___y_3070_);
}
v___jp_3152_:
{
lean_object* v___x_3156_; 
v___x_3156_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3156_, 0, v_a_3155_);
v___y_3140_ = v___y_3153_;
v___y_3141_ = v___y_3154_;
v_a_3142_ = v___x_3156_;
goto v___jp_3139_;
}
v___jp_3157_:
{
uint8_t v___x_3161_; 
v___x_3161_ = l_Lean_Exception_isInterrupt(v_a_3160_);
if (v___x_3161_ == 0)
{
uint8_t v___x_3162_; 
lean_inc_ref(v_a_3160_);
v___x_3162_ = l_Lean_Exception_isRuntime(v_a_3160_);
if (v___x_3162_ == 0)
{
lean_object* v___y_3163_; uint8_t v___y_3164_; 
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom(v_decl_3064_, v___y_3069_, v___y_3070_);
v___y_3163_ = _res.v0;
v___y_3164_ = _res.v1;
}
if (v___y_3164_ == 0)
{
lean_dec(v___y_3163_);
v___y_3153_ = v___y_3158_;
v___y_3154_ = v___y_3159_;
v_a_3155_ = v_a_3160_;
goto v___jp_3152_;
}
else
{
lean_dec_ref(v_a_3160_);
v___y_3153_ = v___y_3158_;
v___y_3154_ = v___y_3159_;
v_a_3155_ = v___y_3163_;
goto v___jp_3152_;
}
}
else
{
lean_dec(v_decl_3064_);
v___y_3153_ = v___y_3158_;
v___y_3154_ = v___y_3159_;
v_a_3155_ = v_a_3160_;
goto v___jp_3152_;
}
}
else
{
lean_dec(v_decl_3064_);
v___y_3153_ = v___y_3158_;
v___y_3154_ = v___y_3159_;
v_a_3155_ = v_a_3160_;
goto v___jp_3152_;
}
}
v___jp_3165_:
{
lean_object* v___y_3166_; uint8_t v___y_3167_; lean_object* v___x_3168_; uint8_t v___x_3169_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg(v___y_3070_);
v___y_3166_ = _res.v0;
v___y_3167_ = _res.v1;
}
v___x_3168_ = l_Lean_trace_profiler_useHeartbeats;
v___x_3169_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v_options_3089_, v___x_3168_);
if (v___x_3169_ == 0)
{
lean_object* v___x_3170_; lean_object* v___y_3171_; uint8_t v___y_3172_; 
v___x_3170_ = lean_io_mono_nanos_now();
lean_inc(v_decl_3064_);
{
struct lean_results_1 _res = l_Lean_warnIfUsesSorry(v_decl_3064_, v___y_3069_, v___y_3070_);
v___y_3171_ = _res.v0;
v___y_3172_ = _res.v1;
}
if (v___y_3172_ == 0)
{
lean_object* v___y_3173_; uint8_t v___y_3174_; 
lean_dec(v___y_3171_);
lean_inc(v_decl_3064_);
{
struct lean_results_1 _res = l_Lean_checkTrustEvalAsAxioms(v_decl_3064_, v___y_3069_, v___y_3070_);
v___y_3173_ = _res.v0;
v___y_3174_ = _res.v1;
}
if (v___y_3174_ == 0)
{
lean_object* v___x_3175_; lean_object* v_env_3176_; lean_object* v___x_3177_; lean_object* v___x_3178_; lean_object* v___y_3179_; uint8_t v___y_3180_; 
lean_dec(v___y_3173_);
v___x_3175_ = lean_st_ref_get(v___y_3070_);
v_env_3176_ = lean_ctor_get(v___x_3175_, 0);
lean_inc_ref(v_env_3176_);
lean_dec(v___x_3175_);
v___x_3177_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_3069_);
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_Environment_addDeclAux(v_env_3176_, v___x_3177_, v_decl_3064_, v_cancelTk_x3f_3105_);
v___x_3178_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3178_, 0, _res.v0);
}
lean_dec_ref(v___x_3177_);
{
struct lean_results_1 _res = l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___redArg(v___x_3178_, v___y_3069_, v___y_3070_);
v___y_3179_ = _res.v0;
v___y_3180_ = _res.v1;
}
if (v___y_3180_ == 0)
{
lean_object* v___y_3181_; uint8_t v___y_3182_; lean_object* v___x_3183_; 
lean_dec(v_decl_3064_);
{
struct lean_results_1 _res = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_3179_, v___y_3070_);
v___y_3181_ = _res.v0;
v___y_3182_ = _res.v1;
}
v___x_3183_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3183_, 0, v___y_3181_);
v___y_3111_ = v___y_3166_;
v___y_3112_ = v___x_3170_;
v_a_3113_ = v___x_3183_;
goto v___jp_3110_;
}
else
{
v___y_3132_ = v___y_3166_;
v___y_3133_ = v___x_3170_;
v_a_3134_ = v___y_3179_;
goto v___jp_3131_;
}
}
else
{
lean_dec(v_decl_3064_);
v___y_3127_ = v___y_3166_;
v___y_3128_ = v___x_3170_;
v_a_3129_ = v___y_3173_;
goto v___jp_3126_;
}
}
else
{
lean_dec(v_decl_3064_);
v___y_3127_ = v___y_3166_;
v___y_3128_ = v___x_3170_;
v_a_3129_ = v___y_3171_;
goto v___jp_3126_;
}
}
else
{
lean_object* v___x_3184_; lean_object* v___y_3185_; uint8_t v___y_3186_; 
v___x_3184_ = lean_io_get_num_heartbeats();
lean_inc(v_decl_3064_);
{
struct lean_results_1 _res = l_Lean_warnIfUsesSorry(v_decl_3064_, v___y_3069_, v___y_3070_);
v___y_3185_ = _res.v0;
v___y_3186_ = _res.v1;
}
if (v___y_3186_ == 0)
{
lean_object* v___y_3187_; uint8_t v___y_3188_; 
lean_dec(v___y_3185_);
lean_inc(v_decl_3064_);
{
struct lean_results_1 _res = l_Lean_checkTrustEvalAsAxioms(v_decl_3064_, v___y_3069_, v___y_3070_);
v___y_3187_ = _res.v0;
v___y_3188_ = _res.v1;
}
if (v___y_3188_ == 0)
{
lean_object* v___x_3189_; lean_object* v_env_3190_; lean_object* v___x_3191_; lean_object* v___x_3192_; lean_object* v___y_3193_; uint8_t v___y_3194_; 
lean_dec(v___y_3187_);
v___x_3189_ = lean_st_ref_get(v___y_3070_);
v_env_3190_ = lean_ctor_get(v___x_3189_, 0);
lean_inc_ref(v_env_3190_);
lean_dec(v___x_3189_);
v___x_3191_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_3069_);
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_Environment_addDeclAux(v_env_3190_, v___x_3191_, v_decl_3064_, v_cancelTk_x3f_3105_);
v___x_3192_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3192_, 0, _res.v0);
}
lean_dec_ref(v___x_3191_);
{
struct lean_results_1 _res = l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___redArg(v___x_3192_, v___y_3069_, v___y_3070_);
v___y_3193_ = _res.v0;
v___y_3194_ = _res.v1;
}
if (v___y_3194_ == 0)
{
lean_object* v___y_3195_; uint8_t v___y_3196_; lean_object* v___x_3197_; 
lean_dec(v_decl_3064_);
{
struct lean_results_1 _res = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_3193_, v___y_3070_);
v___y_3195_ = _res.v0;
v___y_3196_ = _res.v1;
}
v___x_3197_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3197_, 0, v___y_3195_);
v___y_3140_ = v___y_3166_;
v___y_3141_ = v___x_3184_;
v_a_3142_ = v___x_3197_;
goto v___jp_3139_;
}
else
{
v___y_3158_ = v___y_3166_;
v___y_3159_ = v___x_3184_;
v_a_3160_ = v___y_3193_;
goto v___jp_3157_;
}
}
else
{
lean_dec(v_decl_3064_);
v___y_3153_ = v___y_3166_;
v___y_3154_ = v___x_3184_;
v_a_3155_ = v___y_3187_;
goto v___jp_3152_;
}
}
else
{
lean_dec(v_decl_3064_);
v___y_3153_ = v___y_3166_;
v___y_3154_ = v___x_3184_;
v_a_3155_ = v___y_3185_;
goto v___jp_3152_;
}
}
}
}
v___jp_3072_:
{
uint8_t v___x_3075_; 
v___x_3075_ = l_Lean_Exception_isInterrupt(v_a_3074_);
if (v___x_3075_ == 0)
{
uint8_t v___x_3076_; 
lean_inc_ref(v_a_3074_);
v___x_3076_ = l_Lean_Exception_isRuntime(v_a_3074_);
if (v___x_3076_ == 0)
{
lean_object* v___y_3077_; uint8_t v___y_3078_; 
lean_dec_ref(v___y_3073_);
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom(v_decl_3064_, v___y_3069_, v___y_3070_);
v___y_3077_ = _res.v0;
v___y_3078_ = _res.v1;
}
if (v___y_3078_ == 0)
{
uint8_t v_tag_3079_; 
lean_dec(v___y_3077_);
v_tag_3079_ = 1;
struct lean_results_1 _res = {v_a_3074_, v_tag_3079_};
return _res;
}
else
{
lean_dec_ref(v_a_3074_);
struct lean_results_1 _res = {v___y_3077_, v___y_3078_};
return _res;
}
}
else
{
lean_dec_ref(v_a_3074_);
lean_dec(v_decl_3064_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_3073_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_3073_);
lean_dec_ref(v___y_3073_);
return _res;
}
}
else
{
lean_dec_ref(v_a_3074_);
lean_dec(v_decl_3064_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_3073_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_3073_);
lean_dec_ref(v___y_3073_);
return _res;
}
}
v___jp_3080_:
{
uint8_t v___x_3083_; 
v___x_3083_ = l_Lean_Exception_isInterrupt(v_a_3082_);
if (v___x_3083_ == 0)
{
uint8_t v___x_3084_; 
lean_inc_ref(v_a_3082_);
v___x_3084_ = l_Lean_Exception_isRuntime(v_a_3082_);
if (v___x_3084_ == 0)
{
lean_object* v___y_3085_; uint8_t v___y_3086_; 
lean_dec_ref(v___y_3081_);
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom(v_decl_3064_, v___y_3069_, v___y_3070_);
v___y_3085_ = _res.v0;
v___y_3086_ = _res.v1;
}
if (v___y_3086_ == 0)
{
uint8_t v_tag_3087_; 
lean_dec(v___y_3085_);
v_tag_3087_ = 1;
struct lean_results_1 _res = {v_a_3082_, v_tag_3087_};
return _res;
}
else
{
lean_dec_ref(v_a_3082_);
struct lean_results_1 _res = {v___y_3085_, v___y_3086_};
return _res;
}
}
else
{
lean_dec_ref(v_a_3082_);
lean_dec(v_decl_3064_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_3081_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_3081_);
lean_dec_ref(v___y_3081_);
return _res;
}
}
else
{
lean_dec_ref(v_a_3082_);
lean_dec(v_decl_3064_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_3081_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_3081_);
lean_dec_ref(v___y_3081_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___boxed(lean_object* v_decl_3213_, lean_object* v___x_3214_, lean_object* v___x_3215_, lean_object* v___x_3216_, lean_object* v___f_3217_, lean_object* v___y_3218_, lean_object* v___y_3219_, lean_object* v___y_3220_){
_start:
{
uint8_t v___x_7350__boxed_3221_; lean_object* v_res_3222_; 
v___x_7350__boxed_3221_ = lean_unbox(v___x_3215_);
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1(v_decl_3213_, v___x_3214_, v___x_7350__boxed_3221_, v___x_3216_, v___f_3217_, v___y_3218_, v___y_3219_);
v_res_3222_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3222_, 0, _res.v0);
}
lean_dec(v___y_3219_);
lean_dec_ref(v___y_3218_);
return v_res_3222_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(lean_object* v_decl_3227_, lean_object* v_a_3228_, lean_object* v_a_3229_){
_start:
{
lean_object* v___f_3231_; lean_object* v___x_3232_; lean_object* v___x_3233_; lean_object* v___x_3234_; uint8_t v___x_3235_; lean_object* v___x_3236_; lean_object* v___x_3237_; lean_object* v___f_3238_; lean_object* v___x_3239_; lean_object* v___y_3240_; uint8_t v___y_3241_; 
lean_inc(v_decl_3227_);
v___f_3231_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__0___boxed), 5, 1);
lean_closure_set(v___f_3231_, 0, v_decl_3227_);
v___x_3232_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_3228_);
v___x_3233_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___closed__0));
v___x_3234_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___closed__2));
v___x_3235_ = 1;
v___x_3236_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___closed__0));
v___x_3237_ = lean_box(v___x_3235_);
v___f_3238_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___boxed), 8, 5);
lean_closure_set(v___f_3238_, 0, v_decl_3227_);
lean_closure_set(v___f_3238_, 1, v___x_3234_);
lean_closure_set(v___f_3238_, 2, v___x_3237_);
lean_closure_set(v___f_3238_, 3, v___x_3236_);
lean_closure_set(v___f_3238_, 4, v___f_3231_);
v___x_3239_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_profileitM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__3___redArg(v___x_3233_, v___x_3232_, v___f_3238_, v___x_3239_, v_a_3228_, v_a_3229_);
v___y_3240_ = _res.v0;
v___y_3241_ = _res.v1;
}
lean_dec_ref(v___x_3232_);
struct lean_results_1 _res = {v___y_3240_, v___y_3241_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___boxed(lean_object* v_decl_3242_, lean_object* v_a_3243_, lean_object* v_a_3244_, lean_object* v_a_3245_){
_start:
{
lean_object* v_res_3246_; 
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_3242_, v_a_3243_, v_a_3244_);
v_res_3246_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3246_, 0, _res.v0);
}
lean_dec(v_a_3244_);
lean_dec_ref(v_a_3243_);
return v_res_3246_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__3(lean_object* v_00_u03b1_3247_, lean_object* v_x_3248_, lean_object* v___y_3249_, lean_object* v___y_3250_){
_start:
{
return l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__3___redArg(v_x_3248_);
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__3___boxed(lean_object* v_00_u03b1_3254_, lean_object* v_x_3255_, lean_object* v___y_3256_, lean_object* v___y_3257_, lean_object* v___y_3258_){
_start:
{
lean_object* v_res_3259_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__3(v_00_u03b1_3254_, v_x_3255_, v___y_3256_, v___y_3257_);
v_res_3259_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3259_, 0, _res.v0);
}
lean_dec(v___y_3257_);
lean_dec_ref(v___y_3256_);
lean_dec_ref(v_x_3255_);
return v_res_3259_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__0(lean_object* v___y_3260_, lean_object* v_a_3261_, lean_object* v_ref_3262_, lean_object* v_a_x3f_3263_){
_start:
{
lean_object* v___x_3265_; lean_object* v_env_3266_; lean_object* v___y_3267_; uint8_t v___y_3268_; 
v___x_3265_ = lean_st_ref_get(v___y_3260_);
v_env_3266_ = lean_ctor_get(v___x_3265_, 0);
lean_inc_ref(v_env_3266_);
lean_dec(v___x_3265_);
{
struct lean_results_1 _res = l_Lean_Environment_AddConstAsyncResult_commitCheckEnv(v_a_3261_, v_env_3266_);
v___y_3267_ = _res.v0;
v___y_3268_ = _res.v1;
}
if (v___y_3268_ == 0)
{
uint8_t v_tag_3269_; 
lean_dec(v_ref_3262_);
v_tag_3269_ = 0;
struct lean_results_1 _res = {v___y_3267_, v_tag_3269_};
return _res;
}
else
{
lean_object* v___x_3270_; lean_object* v___x_3271_; lean_object* v___x_3272_; lean_object* v___x_3273_; uint8_t v_tag_3274_; 
v___x_3270_ = lean_io_error_to_string(v___y_3267_);
v___x_3271_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3271_, 0, v___x_3270_);
v___x_3272_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3272_, 0, v___x_3271_);
v___x_3273_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3273_, 0, v_ref_3262_);
lean_ctor_set(v___x_3273_, 1, v___x_3272_);
v_tag_3274_ = 1;
struct lean_results_1 _res = {v___x_3273_, v_tag_3274_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__0___boxed(lean_object* v___y_3275_, lean_object* v_a_3276_, lean_object* v_ref_3277_, lean_object* v_a_x3f_3278_, lean_object* v___y_3279_){
_start:
{
lean_object* v_res_3280_; 
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__0(v___y_3275_, v_a_3276_, v_ref_3277_, v_a_x3f_3278_);
v_res_3280_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3280_, 0, _res.v0);
}
lean_dec(v_a_x3f_3278_);
lean_dec(v___y_3275_);
return v_res_3280_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__1(lean_object* v___y_3281_, lean_object* v___y_3282_, lean_object* v_a_3283_, lean_object* v_a_x3f_3284_){
_start:
{
lean_object* v___x_3286_; lean_object* v_env_3287_; lean_object* v_ref_3288_; lean_object* v___y_3289_; uint8_t v___y_3290_; 
v___x_3286_ = lean_st_ref_get(v___y_3281_);
v_env_3287_ = lean_ctor_get(v___x_3286_, 0);
lean_inc_ref(v_env_3287_);
lean_dec(v___x_3286_);
v_ref_3288_ = lean_ctor_get(v___y_3282_, 2);
{
struct lean_results_1 _res = l_Lean_Environment_AddConstAsyncResult_commitCheckEnv(v_a_3283_, v_env_3287_);
v___y_3289_ = _res.v0;
v___y_3290_ = _res.v1;
}
if (v___y_3290_ == 0)
{
uint8_t v_tag_3291_; 
v_tag_3291_ = 0;
struct lean_results_1 _res = {v___y_3289_, v_tag_3291_};
return _res;
}
else
{
lean_object* v___x_3292_; lean_object* v___x_3293_; lean_object* v___x_3294_; lean_object* v___x_3295_; uint8_t v_tag_3296_; 
v___x_3292_ = lean_io_error_to_string(v___y_3289_);
v___x_3293_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3293_, 0, v___x_3292_);
v___x_3294_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3294_, 0, v___x_3293_);
lean_inc(v_ref_3288_);
v___x_3295_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3295_, 0, v_ref_3288_);
lean_ctor_set(v___x_3295_, 1, v___x_3294_);
v_tag_3296_ = 1;
struct lean_results_1 _res = {v___x_3295_, v_tag_3296_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__1___boxed(lean_object* v___y_3297_, lean_object* v___y_3298_, lean_object* v_a_3299_, lean_object* v_a_x3f_3300_, lean_object* v___y_3301_){
_start:
{
lean_object* v_res_3302_; 
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__1(v___y_3297_, v___y_3298_, v_a_3299_, v_a_x3f_3300_);
v_res_3302_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3302_, 0, _res.v0);
}
lean_dec(v_a_x3f_3300_);
lean_dec_ref(v___y_3298_);
lean_dec(v___y_3297_);
return v_res_3302_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__2(lean_object* v_a_3303_, lean_object* v_asyncEnv_3304_, lean_object* v_decl_3305_, lean_object* v_x_3306_, lean_object* v___y_3307_, lean_object* v___y_3308_){
_start:
{
lean_object* v___y_3310_; uint8_t v___y_3311_; lean_object* v___y_3312_; uint8_t v___y_3313_; 
{
struct lean_results_1 _res = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v_asyncEnv_3304_, v___y_3308_);
v___y_3310_ = _res.v0;
v___y_3311_ = _res.v1;
}
lean_dec(v___y_3310_);
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_3305_, v___y_3307_, v___y_3308_);
v___y_3312_ = _res.v0;
v___y_3313_ = _res.v1;
}
if (v___y_3313_ == 0)
{
lean_object* v___x_3314_; lean_object* v___y_3315_; uint8_t v___y_3316_; 
lean_inc(v___y_3312_);
v___x_3314_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3314_, 0, v___y_3312_);
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__1(v___y_3308_, v___y_3307_, v_a_3303_, v___x_3314_);
v___y_3315_ = _res.v0;
v___y_3316_ = _res.v1;
}
lean_dec_ref_known(v___x_3314_, 1);
if (v___y_3316_ == 0)
{
uint8_t v_tag_3317_; 
lean_dec(v___y_3315_);
v_tag_3317_ = 0;
struct lean_results_1 _res = {v___y_3312_, v_tag_3317_};
return _res;
}
else
{
lean_dec(v___y_3312_);
struct lean_results_1 _res = {v___y_3315_, v___y_3316_};
return _res;
}
}
else
{
lean_object* v___x_3318_; lean_object* v___y_3319_; uint8_t v___y_3320_; 
v___x_3318_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__1(v___y_3308_, v___y_3307_, v_a_3303_, v___x_3318_);
v___y_3319_ = _res.v0;
v___y_3320_ = _res.v1;
}
if (v___y_3320_ == 0)
{
uint8_t v_tag_3321_; 
lean_dec(v___y_3319_);
v_tag_3321_ = 1;
struct lean_results_1 _res = {v___y_3312_, v_tag_3321_};
return _res;
}
else
{
lean_dec(v___y_3312_);
struct lean_results_1 _res = {v___y_3319_, v___y_3320_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__2___boxed(lean_object* v_a_3322_, lean_object* v_asyncEnv_3323_, lean_object* v_decl_3324_, lean_object* v_x_3325_, lean_object* v___y_3326_, lean_object* v___y_3327_, lean_object* v___y_3328_){
_start:
{
lean_object* v_res_3329_; 
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__2(v_a_3322_, v_asyncEnv_3323_, v_decl_3324_, v_x_3325_, v___y_3326_, v___y_3327_);
v_res_3329_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3329_, 0, _res.v0);
}
lean_dec(v___y_3327_);
lean_dec_ref(v___y_3326_);
lean_dec_ref(v_x_3325_);
return v_res_3329_;
}
}
static lean_object* _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__3___closed__1(void){
_start:
{
lean_object* v___x_3331_; lean_object* v___x_3332_; 
v___x_3331_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__3___closed__0));
v___x_3332_ = l_Lean_stringToMessageData(v___x_3331_);
return v___x_3332_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__3(lean_object* v_decl_3333_, lean_object* v_x_3334_, lean_object* v___y_3335_, lean_object* v___y_3336_){
_start:
{
lean_object* v___x_3338_; lean_object* v___x_3339_; lean_object* v___x_3340_; lean_object* v___x_3341_; lean_object* v___x_3342_; lean_object* v___x_3343_; uint8_t v_tag_3344_; 
v___x_3338_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__3___closed__1, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__3___closed__1_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__3___closed__1);
v___x_3339_ = l_Lean_Declaration_getNames(v_decl_3333_);
v___x_3340_ = lean_box(0);
v___x_3341_ = l_List_mapTR_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__0(v___x_3339_, v___x_3340_);
v___x_3342_ = l_Lean_MessageData_ofList(v___x_3341_);
v___x_3343_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3343_, 0, v___x_3338_);
lean_ctor_set(v___x_3343_, 1, v___x_3342_);
v_tag_3344_ = 0;
struct lean_results_1 _res = {v___x_3343_, v_tag_3344_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__3___boxed(lean_object* v_decl_3345_, lean_object* v_x_3346_, lean_object* v___y_3347_, lean_object* v___y_3348_, lean_object* v___y_3349_){
_start:
{
lean_object* v_res_3350_; 
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__3(v_decl_3345_, v_x_3346_, v___y_3347_, v___y_3348_);
v_res_3350_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3350_, 0, _res.v0);
}
lean_dec(v___y_3348_);
lean_dec_ref(v___y_3347_);
lean_dec_ref(v_x_3346_);
return v_res_3350_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(lean_object* v_cls_3353_, lean_object* v_msg_3354_, lean_object* v___y_3355_, lean_object* v___y_3356_){
_start:
{
lean_object* v_ref_3358_; lean_object* v___y_3359_; uint8_t v___y_3360_; lean_object* v___x_3361_; lean_object* v_traceState_3362_; lean_object* v_env_3363_; lean_object* v_nextMacroScope_3364_; lean_object* v_ngen_3365_; lean_object* v_auxDeclNGen_3366_; lean_object* v_cache_3367_; lean_object* v_recordedDeps_3368_; lean_object* v_messages_3369_; lean_object* v_infoState_3370_; lean_object* v_snapshotTasks_3371_; lean_object* v___x_3373_; uint8_t v_isShared_3374_; uint8_t v_isSharedCheck_3399_; 
v_ref_3358_ = lean_ctor_get(v___y_3355_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15(v_msg_3354_, v___y_3355_, v___y_3356_);
v___y_3359_ = _res.v0;
v___y_3360_ = _res.v1;
}
v___x_3361_ = lean_st_ref_take(v___y_3356_);
v_traceState_3362_ = lean_ctor_get(v___x_3361_, 4);
v_env_3363_ = lean_ctor_get(v___x_3361_, 0);
v_nextMacroScope_3364_ = lean_ctor_get(v___x_3361_, 1);
v_ngen_3365_ = lean_ctor_get(v___x_3361_, 2);
v_auxDeclNGen_3366_ = lean_ctor_get(v___x_3361_, 3);
v_cache_3367_ = lean_ctor_get(v___x_3361_, 5);
v_recordedDeps_3368_ = lean_ctor_get(v___x_3361_, 6);
v_messages_3369_ = lean_ctor_get(v___x_3361_, 7);
v_infoState_3370_ = lean_ctor_get(v___x_3361_, 8);
v_snapshotTasks_3371_ = lean_ctor_get(v___x_3361_, 9);
v_isSharedCheck_3399_ = !lean_is_exclusive(v___x_3361_);
if (v_isSharedCheck_3399_ == 0)
{
v___x_3373_ = v___x_3361_;
v_isShared_3374_ = v_isSharedCheck_3399_;
goto v_resetjp_3372_;
}
else
{
lean_inc(v_snapshotTasks_3371_);
lean_inc(v_infoState_3370_);
lean_inc(v_messages_3369_);
lean_inc(v_recordedDeps_3368_);
lean_inc(v_cache_3367_);
lean_inc(v_traceState_3362_);
lean_inc(v_auxDeclNGen_3366_);
lean_inc(v_ngen_3365_);
lean_inc(v_nextMacroScope_3364_);
lean_inc(v_env_3363_);
lean_dec(v___x_3361_);
v___x_3373_ = lean_box(0);
v_isShared_3374_ = v_isSharedCheck_3399_;
goto v_resetjp_3372_;
}
v_resetjp_3372_:
{
uint64_t v_tid_3375_; lean_object* v_traces_3376_; lean_object* v___x_3378_; uint8_t v_isShared_3379_; uint8_t v_isSharedCheck_3398_; 
v_tid_3375_ = lean_ctor_get_uint64(v_traceState_3362_, sizeof(void*)*1);
v_traces_3376_ = lean_ctor_get(v_traceState_3362_, 0);
v_isSharedCheck_3398_ = !lean_is_exclusive(v_traceState_3362_);
if (v_isSharedCheck_3398_ == 0)
{
v___x_3378_ = v_traceState_3362_;
v_isShared_3379_ = v_isSharedCheck_3398_;
goto v_resetjp_3377_;
}
else
{
lean_inc(v_traces_3376_);
lean_dec(v_traceState_3362_);
v___x_3378_ = lean_box(0);
v_isShared_3379_ = v_isSharedCheck_3398_;
goto v_resetjp_3377_;
}
v_resetjp_3377_:
{
lean_object* v___x_3380_; lean_object* v___x_3381_; double v___x_3382_; uint8_t v___x_3383_; lean_object* v___x_3384_; lean_object* v___x_3385_; lean_object* v___x_3386_; lean_object* v___x_3387_; lean_object* v___x_3388_; lean_object* v___x_3389_; lean_object* v___x_3391_; 
v___x_3380_ = lean_box(0);
v___x_3381_ = lean_box(0);
v___x_3382_ = lean_float_of_bits(0ULL);
v___x_3383_ = 0;
v___x_3384_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___closed__0));
v___x_3385_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_3385_, 0, v_cls_3353_);
lean_ctor_set(v___x_3385_, 1, v___x_3381_);
lean_ctor_set(v___x_3385_, 2, v___x_3384_);
lean_ctor_set_float(v___x_3385_, sizeof(void*)*3, v___x_3382_);
lean_ctor_set_float(v___x_3385_, sizeof(void*)*3 + 8, v___x_3382_);
lean_ctor_set_uint8(v___x_3385_, sizeof(void*)*3 + 16, v___x_3383_);
v___x_3386_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0___closed__0));
v___x_3387_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_3387_, 0, v___x_3385_);
lean_ctor_set(v___x_3387_, 1, v___y_3359_);
lean_ctor_set(v___x_3387_, 2, v___x_3386_);
lean_inc(v_ref_3358_);
v___x_3388_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3388_, 0, v_ref_3358_);
lean_ctor_set(v___x_3388_, 1, v___x_3387_);
v___x_3389_ = l_Lean_PersistentArray_push___redArg(v_traces_3376_, v___x_3388_);
if (v_isShared_3379_ == 0)
{
lean_ctor_set(v___x_3378_, 0, v___x_3389_);
v___x_3391_ = v___x_3378_;
goto v_reusejp_3390_;
}
else
{
lean_object* v_reuseFailAlloc_3397_; 
v_reuseFailAlloc_3397_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_3397_, 0, v___x_3389_);
lean_ctor_set_uint64(v_reuseFailAlloc_3397_, sizeof(void*)*1, v_tid_3375_);
v___x_3391_ = v_reuseFailAlloc_3397_;
goto v_reusejp_3390_;
}
v_reusejp_3390_:
{
lean_object* v___x_3393_; 
if (v_isShared_3374_ == 0)
{
lean_ctor_set(v___x_3373_, 4, v___x_3391_);
v___x_3393_ = v___x_3373_;
goto v_reusejp_3392_;
}
else
{
lean_object* v_reuseFailAlloc_3396_; 
v_reuseFailAlloc_3396_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3396_, 0, v_env_3363_);
lean_ctor_set(v_reuseFailAlloc_3396_, 1, v_nextMacroScope_3364_);
lean_ctor_set(v_reuseFailAlloc_3396_, 2, v_ngen_3365_);
lean_ctor_set(v_reuseFailAlloc_3396_, 3, v_auxDeclNGen_3366_);
lean_ctor_set(v_reuseFailAlloc_3396_, 4, v___x_3391_);
lean_ctor_set(v_reuseFailAlloc_3396_, 5, v_cache_3367_);
lean_ctor_set(v_reuseFailAlloc_3396_, 6, v_recordedDeps_3368_);
lean_ctor_set(v_reuseFailAlloc_3396_, 7, v_messages_3369_);
lean_ctor_set(v_reuseFailAlloc_3396_, 8, v_infoState_3370_);
lean_ctor_set(v_reuseFailAlloc_3396_, 9, v_snapshotTasks_3371_);
v___x_3393_ = v_reuseFailAlloc_3396_;
goto v_reusejp_3392_;
}
v_reusejp_3392_:
{
lean_object* v___x_3394_; uint8_t v_tag_3395_; 
v___x_3394_ = lean_st_ref_put(v___y_3356_, v___x_3393_);
v_tag_3395_ = 0;
struct lean_results_1 _res = {v___x_3380_, v_tag_3395_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0___boxed(lean_object* v_cls_3400_, lean_object* v_msg_3401_, lean_object* v___y_3402_, lean_object* v___y_3403_, lean_object* v___y_3404_){
_start:
{
lean_object* v_res_3405_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_3400_, v_msg_3401_, v___y_3402_, v___y_3403_);
v_res_3405_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3405_, 0, _res.v0);
}
lean_dec(v___y_3403_);
lean_dec_ref(v___y_3402_);
return v_res_3405_;
}
}
static lean_object* _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4___closed__1(void){
_start:
{
lean_object* v___x_3407_; lean_object* v___x_3408_; 
v___x_3407_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4___closed__0));
v___x_3408_ = l_Lean_stringToMessageData(v___x_3407_);
return v___x_3408_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4(lean_object* v_decl_3409_, lean_object* v_cls_3410_, lean_object* v_x_3411_, lean_object* v___y_3412_, lean_object* v___y_3413_){
_start:
{
lean_object* v_toCold_3415_; lean_object* v_options_3416_; uint8_t v_hasTrace_3417_; 
v_toCold_3415_ = lean_ctor_get(v___y_3412_, 0);
v_options_3416_ = lean_ctor_get(v_toCold_3415_, 2);
v_hasTrace_3417_ = lean_ctor_get_uint8(v_options_3416_, sizeof(void*)*1);
if (v_hasTrace_3417_ == 0)
{
lean_dec(v_cls_3410_);
return l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_3409_, v___y_3412_, v___y_3413_);
}
else
{
lean_object* v_inheritedTraceOptions_3420_; lean_object* v___x_3421_; lean_object* v___x_3422_; uint8_t v___x_3423_; 
v_inheritedTraceOptions_3420_ = lean_ctor_get(v_toCold_3415_, 11);
v___x_3421_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0));
lean_inc(v_cls_3410_);
v___x_3422_ = l_Lean_Name_append(v___x_3421_, v_cls_3410_);
v___x_3423_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3420_, v_options_3416_, v___x_3422_);
lean_dec(v___x_3422_);
if (v___x_3423_ == 0)
{
lean_dec(v_cls_3410_);
return l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_3409_, v___y_3412_, v___y_3413_);
}
else
{
lean_object* v___x_3426_; lean_object* v___y_3427_; uint8_t v___y_3428_; 
v___x_3426_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4___closed__1, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4___closed__1_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4___closed__1);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_3410_, v___x_3426_, v___y_3412_, v___y_3413_);
v___y_3427_ = _res.v0;
v___y_3428_ = _res.v1;
}
if (v___y_3428_ == 0)
{
lean_dec(v___y_3427_);
return l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_3409_, v___y_3412_, v___y_3413_);
}
else
{
lean_dec(v_decl_3409_);
struct lean_results_1 _res = {v___y_3427_, v___y_3428_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4___boxed(lean_object* v_decl_3431_, lean_object* v_cls_3432_, lean_object* v_x_3433_, lean_object* v___y_3434_, lean_object* v___y_3435_, lean_object* v___y_3436_){
_start:
{
lean_object* v_res_3437_; 
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4(v_decl_3431_, v_cls_3432_, v_x_3433_, v___y_3434_, v___y_3435_);
v_res_3437_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3437_, 0, _res.v0);
}
lean_dec(v___y_3435_);
lean_dec_ref(v___y_3434_);
lean_dec(v_x_3433_);
return v_res_3437_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3___redArg(lean_object* v_opt_3438_, lean_object* v___y_3439_){
_start:
{
lean_object* v___x_3441_; uint8_t v___x_3442_; uint8_t v_tag_3443_; lean_object* v___x_3444_; 
v___x_3441_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_3439_);
v___x_3442_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v___x_3441_, v_opt_3438_);
lean_dec_ref(v___x_3441_);
v_tag_3443_ = 0;
v___x_3444_ = lean_box(v___x_3442_);
struct lean_results_1 _res = {v___x_3444_, v_tag_3443_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3___redArg___boxed(lean_object* v_opt_3445_, lean_object* v___y_3446_, lean_object* v___y_3447_){
_start:
{
lean_object* v_res_3448_; 
{
struct lean_results_1 _res = l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3___redArg(v_opt_3445_, v___y_3446_);
v_res_3448_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3448_, 0, _res.v0);
}
lean_dec_ref(v___y_3446_);
lean_dec_ref(v_opt_3445_);
return v_res_3448_;
}
}
LEAN_EXPORT uint8_t l_List_all___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__2(lean_object* v_x_3449_){
_start:
{
if (!lean_is_scalar(v_x_3449_))
{
lean_object* v_head_3451_; lean_object* v_tail_3452_; uint8_t v___x_3453_; 
v_head_3451_ = lean_ctor_get(v_x_3449_, 0);
v_tail_3452_ = lean_ctor_get(v_x_3449_, 1);
v___x_3453_ = l_Lean_isPrivateName(v_head_3451_);
if (v___x_3453_ == 0)
{
return v___x_3453_;
}
else
{
v_x_3449_ = v_tail_3452_;
goto _start;
}
}
else
{
uint8_t v___x_3450_; 
v___x_3450_ = 1;
return v___x_3450_;
}
}
}
LEAN_EXPORT lean_object* l_List_all___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__2___boxed(lean_object* v_x_3455_){
_start:
{
uint8_t v_res_3456_; lean_object* v_r_3457_; 
v_res_3456_ = l_List_all___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__2(v_x_3455_);
lean_dec(v_x_3455_);
v_r_3457_ = lean_box(v_res_3456_);
return v_r_3457_;
}
}
static lean_object* _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3(void){
_start:
{
lean_object* v___x_3463_; lean_object* v___x_3464_; 
v___x_3463_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__2));
v___x_3464_ = l_Lean_stringToMessageData(v___x_3463_);
return v___x_3464_;
}
}
static lean_object* _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5(void){
_start:
{
lean_object* v___x_3466_; lean_object* v___x_3467_; 
v___x_3466_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__4));
v___x_3467_ = l_Lean_stringToMessageData(v___x_3466_);
return v___x_3467_;
}
}
static lean_object* _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7(void){
_start:
{
lean_object* v___x_3469_; lean_object* v___x_3470_; 
v___x_3469_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__6));
v___x_3470_ = l_Lean_stringToMessageData(v___x_3469_);
return v___x_3470_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9(lean_object* v_decl_3471_, uint8_t v_hasTrace_3472_, uint8_t v___x_3473_, lean_object* v_cls_3474_, lean_object* v___x_3475_, lean_object* v___x_3476_, lean_object* v_____x_3477_, lean_object* v_exportedInfo_x3f_3478_, lean_object* v___y_3479_, lean_object* v___y_3480_){
_start:
{
lean_object* v___y_3483_; lean_object* v___y_3484_; lean_object* v_a_3485_; lean_object* v___y_3490_; lean_object* v___y_3491_; lean_object* v___y_3492_; lean_object* v___y_3493_; lean_object* v___y_3494_; lean_object* v___y_3495_; lean_object* v___y_3496_; lean_object* v___y_3497_; lean_object* v___y_3498_; lean_object* v___y_3499_; lean_object* v___y_3500_; lean_object* v_snd_3541_; lean_object* v_fst_3542_; lean_object* v___x_3544_; uint8_t v_isShared_3545_; uint8_t v_isSharedCheck_3670_; 
v_snd_3541_ = lean_ctor_get(v_____x_3477_, 1);
v_fst_3542_ = lean_ctor_get(v_____x_3477_, 0);
v_isSharedCheck_3670_ = !lean_is_exclusive(v_____x_3477_);
if (v_isSharedCheck_3670_ == 0)
{
v___x_3544_ = v_____x_3477_;
v_isShared_3545_ = v_isSharedCheck_3670_;
goto v_resetjp_3543_;
}
else
{
lean_inc(v_snd_3541_);
lean_inc(v_fst_3542_);
lean_dec(v_____x_3477_);
v___x_3544_ = lean_box(0);
v_isShared_3545_ = v_isSharedCheck_3670_;
goto v_resetjp_3543_;
}
v___jp_3482_:
{
lean_object* v___y_3486_; uint8_t v___y_3487_; uint8_t v_tag_3488_; 
{
struct lean_results_1 _res = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_3484_, v___y_3483_);
v___y_3486_ = _res.v0;
v___y_3487_ = _res.v1;
}
lean_dec(v___y_3486_);
v_tag_3488_ = 1;
struct lean_results_1 _res = {v_a_3485_, v_tag_3488_};
return _res;
}
v___jp_3489_:
{
lean_object* v___y_3501_; uint8_t v___y_3502_; 
lean_inc_ref(v___y_3490_);
{
struct lean_results_1 _res = l_Lean_Environment_AddConstAsyncResult_commitConst(v___y_3497_, v___y_3490_, v___y_3491_, v___y_3500_);
v___y_3501_ = _res.v0;
v___y_3502_ = _res.v1;
}
if (v___y_3502_ == 0)
{
lean_object* v___y_3503_; uint8_t v___y_3504_; lean_object* v___x_3505_; lean_object* v___x_3506_; uint8_t v___x_3507_; 
lean_dec(v___y_3501_);
lean_dec(v___y_3493_);
lean_inc_ref(v___y_3495_);
{
struct lean_results_1 _res = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_3495_, v___y_3496_);
v___y_3503_ = _res.v0;
v___y_3504_ = _res.v1;
}
lean_dec(v___y_3503_);
v___x_3505_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_3492_);
v___x_3506_ = l_Lean_Elab_async;
v___x_3507_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v___x_3505_, v___x_3506_);
lean_dec_ref(v___x_3505_);
if (v___x_3507_ == 0)
{
lean_object* v___y_3508_; uint8_t v___y_3509_; lean_object* v___y_3510_; uint8_t v___y_3511_; 
lean_dec_ref(v___y_3498_);
lean_dec_ref(v___y_3494_);
{
struct lean_results_1 _res = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_3490_, v___y_3496_);
v___y_3508_ = _res.v0;
v___y_3509_ = _res.v1;
}
lean_dec(v___y_3508_);
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_3471_, v___y_3492_, v___y_3496_);
v___y_3510_ = _res.v0;
v___y_3511_ = _res.v1;
}
if (v___y_3511_ == 0)
{
lean_object* v___x_3512_; lean_object* v___x_3513_; 
lean_inc(v___y_3510_);
v___x_3512_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3512_, 0, v___y_3510_);
v___x_3513_ = lean_apply_2(v___y_3499_, v___x_3512_, lean_box(0));
if (lean_ptr_tag(v___x_3513_) == 0)
{
lean_object* v___y_3514_; uint8_t v___y_3515_; uint8_t v_tag_3516_; 
lean_dec_ref_known(v___x_3513_, 1);
{
struct lean_results_1 _res = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_3495_, v___y_3496_);
v___y_3514_ = _res.v0;
v___y_3515_ = _res.v1;
}
lean_dec(v___y_3514_);
v_tag_3516_ = 0;
struct lean_results_1 _res = {v___y_3510_, v_tag_3516_};
return _res;
}
else
{
lean_object* v_a_3517_; 
lean_dec(v___y_3510_);
v_a_3517_ = lean_ctor_get(v___x_3513_, 0);
lean_inc(v_a_3517_);
lean_dec_ref_known(v___x_3513_, 1);
v___y_3483_ = v___y_3496_;
v___y_3484_ = v___y_3495_;
v_a_3485_ = v_a_3517_;
goto v___jp_3482_;
}
}
else
{
lean_object* v___x_3518_; lean_object* v___x_3519_; 
v___x_3518_ = lean_box(0);
v___x_3519_ = lean_apply_2(v___y_3499_, v___x_3518_, lean_box(0));
if (lean_ptr_tag(v___x_3519_) == 0)
{
lean_dec_ref_known(v___x_3519_, 1);
v___y_3483_ = v___y_3496_;
v___y_3484_ = v___y_3495_;
v_a_3485_ = v___y_3510_;
goto v___jp_3482_;
}
else
{
lean_object* v_a_3520_; 
lean_dec(v___y_3510_);
v_a_3520_ = lean_ctor_get(v___x_3519_, 0);
lean_inc(v_a_3520_);
lean_dec_ref_known(v___x_3519_, 1);
v___y_3483_ = v___y_3496_;
v___y_3484_ = v___y_3495_;
v_a_3485_ = v_a_3520_;
goto v___jp_3482_;
}
}
}
else
{
lean_object* v___x_3521_; lean_object* v___x_3522_; lean_object* v___x_3523_; lean_object* v___x_3524_; lean_object* v___x_3525_; lean_object* v___y_3526_; uint8_t v___y_3527_; 
lean_dec_ref(v___y_3499_);
lean_dec_ref(v___y_3495_);
lean_dec_ref(v___y_3490_);
lean_dec(v_decl_3471_);
v___x_3521_ = l_IO_CancelToken_new();
v___x_3522_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3522_, 0, v___x_3521_);
v___x_3523_ = lean_unsigned_to_nat(0u);
v___x_3524_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__1));
v___x_3525_ = l_Lean_Name_toString(v___x_3524_, v_hasTrace_3472_);
lean_inc_ref(v___x_3522_);
{
struct lean_results_1 _res = l_Lean_Core_wrapAsyncAsSnapshot___redArg(v___y_3494_, v___x_3522_, v___x_3525_, v___y_3492_, v___y_3496_);
v___y_3526_ = _res.v0;
v___y_3527_ = _res.v1;
}
if (v___y_3527_ == 0)
{
lean_object* v_checked_3528_; lean_object* v___x_3529_; lean_object* v___x_3530_; lean_object* v___x_3531_; lean_object* v___x_3532_; 
v_checked_3528_ = lean_ctor_get(v___y_3498_, 2);
lean_inc_ref(v_checked_3528_);
lean_dec_ref(v___y_3498_);
v___x_3529_ = lean_io_map_task(v___y_3526_, v_checked_3528_, v___x_3523_, v___x_3473_);
v___x_3530_ = lean_box(0);
v___x_3531_ = lean_box(2);
v___x_3532_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3532_, 0, v___x_3530_);
lean_ctor_set(v___x_3532_, 1, v___x_3531_);
lean_ctor_set(v___x_3532_, 2, v___x_3522_);
lean_ctor_set(v___x_3532_, 3, v___x_3529_);
return l_Lean_Core_logSnapshotTask___redArg(v___x_3532_, v___y_3496_);
}
else
{
uint8_t v_tag_3535_; 
lean_dec_ref_known(v___x_3522_, 1);
lean_dec_ref(v___y_3498_);
v_tag_3535_ = 1;
struct lean_results_1 _res = {v___y_3526_, v_tag_3535_};
return _res;
}
}
}
else
{
lean_object* v___x_3536_; lean_object* v___x_3537_; lean_object* v___x_3538_; lean_object* v___x_3539_; uint8_t v_tag_3540_; 
lean_dec_ref(v___y_3499_);
lean_dec_ref(v___y_3498_);
lean_dec_ref(v___y_3495_);
lean_dec_ref(v___y_3494_);
lean_dec_ref(v___y_3490_);
lean_dec(v_decl_3471_);
v___x_3536_ = lean_io_error_to_string(v___y_3501_);
v___x_3537_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3537_, 0, v___x_3536_);
v___x_3538_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3538_, 0, v___x_3537_);
v___x_3539_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3539_, 0, v___y_3493_);
lean_ctor_set(v___x_3539_, 1, v___x_3538_);
v_tag_3540_ = 1;
struct lean_results_1 _res = {v___x_3539_, v_tag_3540_};
return _res;
}
}
v_resetjp_3543_:
{
lean_object* v_fst_3546_; lean_object* v_snd_3547_; lean_object* v___x_3549_; uint8_t v_isShared_3550_; uint8_t v_isSharedCheck_3669_; 
v_fst_3546_ = lean_ctor_get(v_snd_3541_, 0);
v_snd_3547_ = lean_ctor_get(v_snd_3541_, 1);
v_isSharedCheck_3669_ = !lean_is_exclusive(v_snd_3541_);
if (v_isSharedCheck_3669_ == 0)
{
v___x_3549_ = v_snd_3541_;
v_isShared_3550_ = v_isSharedCheck_3669_;
goto v_resetjp_3548_;
}
else
{
lean_inc(v_snd_3547_);
lean_inc(v_fst_3546_);
lean_dec(v_snd_3541_);
v___x_3549_ = lean_box(0);
v_isShared_3550_ = v_isSharedCheck_3669_;
goto v_resetjp_3548_;
}
v_resetjp_3548_:
{
lean_object* v___y_3552_; lean_object* v___y_3553_; lean_object* v___y_3554_; lean_object* v___y_3555_; lean_object* v___y_3556_; lean_object* v_exportedInfo_x3f_3574_; lean_object* v___y_3575_; lean_object* v___y_3576_; lean_object* v___y_3586_; lean_object* v___y_3587_; lean_object* v___y_3590_; lean_object* v___y_3591_; lean_object* v___y_3594_; lean_object* v___y_3595_; lean_object* v___x_3658_; lean_object* v_env_3659_; uint8_t v___x_3660_; 
v___x_3658_ = lean_st_ref_get(v___y_3480_);
v_env_3659_ = lean_ctor_get(v___x_3658_, 0);
lean_inc_ref(v_env_3659_);
lean_dec(v___x_3658_);
v___x_3660_ = l_Lean_Environment_containsOnBranch(v_env_3659_, v_fst_3542_);
lean_dec_ref(v_env_3659_);
if (v___x_3660_ == 0)
{
lean_del_object(v___x_3544_);
v___y_3594_ = v___y_3479_;
v___y_3595_ = v___y_3480_;
goto v___jp_3593_;
}
else
{
lean_object* v___x_3661_; lean_object* v_env_3662_; lean_object* v___x_3663_; lean_object* v___x_3665_; 
lean_del_object(v___x_3549_);
lean_dec(v_snd_3547_);
lean_dec(v_fst_3546_);
lean_dec(v_exportedInfo_x3f_3478_);
lean_dec(v___x_3476_);
lean_dec_ref(v___x_3475_);
lean_dec(v_cls_3474_);
lean_dec(v_decl_3471_);
v___x_3661_ = lean_st_ref_get(v___y_3480_);
v_env_3662_ = lean_ctor_get(v___x_3661_, 0);
lean_inc_ref(v_env_3662_);
lean_dec(v___x_3661_);
v___x_3663_ = lean_elab_environment_to_kernel_env(v_env_3662_);
lean_dec_ref(v_env_3662_);
if (v_isShared_3545_ == 0)
{
lean_ctor_set_tag(v___x_3544_, 1);
lean_ctor_set(v___x_3544_, 1, v_fst_3542_);
lean_ctor_set(v___x_3544_, 0, v___x_3663_);
v___x_3665_ = v___x_3544_;
goto v_reusejp_3664_;
}
else
{
lean_object* v_reuseFailAlloc_3668_; 
v_reuseFailAlloc_3668_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3668_, 0, v___x_3663_);
lean_ctor_set(v_reuseFailAlloc_3668_, 1, v_fst_3542_);
v___x_3665_ = v_reuseFailAlloc_3668_;
goto v_reusejp_3664_;
}
v_reusejp_3664_:
{
return l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0___redArg(v___x_3665_, v___y_3479_, v___y_3480_);
}
}
v___jp_3551_:
{
lean_object* v_ref_3557_; uint8_t v___x_3558_; lean_object* v___y_3559_; uint8_t v___y_3560_; 
v_ref_3557_ = lean_ctor_get(v___y_3552_, 2);
v___x_3558_ = lean_unbox(v_snd_3547_);
lean_dec(v_snd_3547_);
lean_inc_ref(v___y_3555_);
{
struct lean_results_1 _res = l_Lean_Environment_addConstAsync(v___y_3555_, v_fst_3542_, v___x_3558_, v___y_3556_, v___x_3473_, v_hasTrace_3472_);
v___y_3559_ = _res.v0;
v___y_3560_ = _res.v1;
}
if (v___y_3560_ == 0)
{
lean_object* v_mainEnv_3561_; lean_object* v_asyncEnv_3562_; lean_object* v___f_3563_; lean_object* v___f_3564_; lean_object* v___x_3565_; 
lean_del_object(v___x_3549_);
v_mainEnv_3561_ = lean_ctor_get(v___y_3559_, 0);
lean_inc_ref(v_mainEnv_3561_);
v_asyncEnv_3562_ = lean_ctor_get(v___y_3559_, 1);
lean_inc_ref_n(v_asyncEnv_3562_, 2);
lean_inc(v_ref_3557_);
lean_inc_n(v___y_3559_, 2);
lean_inc(v___y_3554_);
v___f_3563_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__0___boxed), 5, 3);
lean_closure_set(v___f_3563_, 0, v___y_3554_);
lean_closure_set(v___f_3563_, 1, v___y_3559_);
lean_closure_set(v___f_3563_, 2, v_ref_3557_);
lean_inc(v_decl_3471_);
v___f_3564_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__2___boxed), 7, 3);
lean_closure_set(v___f_3564_, 0, v___y_3559_);
lean_closure_set(v___f_3564_, 1, v_asyncEnv_3562_);
lean_closure_set(v___f_3564_, 2, v_decl_3471_);
v___x_3565_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3565_, 0, v_fst_3546_);
if (!lean_is_scalar(v___y_3553_))
{
lean_inc(v_ref_3557_);
v___y_3490_ = v_asyncEnv_3562_;
v___y_3491_ = v___x_3565_;
v___y_3492_ = v___y_3552_;
v___y_3493_ = v_ref_3557_;
v___y_3494_ = v___f_3564_;
v___y_3495_ = v_mainEnv_3561_;
v___y_3496_ = v___y_3554_;
v___y_3497_ = v___y_3559_;
v___y_3498_ = v___y_3555_;
v___y_3499_ = v___f_3563_;
v___y_3500_ = v___y_3553_;
goto v___jp_3489_;
}
else
{
lean_inc(v_ref_3557_);
lean_inc_ref(v___x_3565_);
v___y_3490_ = v_asyncEnv_3562_;
v___y_3491_ = v___x_3565_;
v___y_3492_ = v___y_3552_;
v___y_3493_ = v_ref_3557_;
v___y_3494_ = v___f_3564_;
v___y_3495_ = v_mainEnv_3561_;
v___y_3496_ = v___y_3554_;
v___y_3497_ = v___y_3559_;
v___y_3498_ = v___y_3555_;
v___y_3499_ = v___f_3563_;
v___y_3500_ = v___x_3565_;
goto v___jp_3489_;
}
}
else
{
lean_object* v___x_3566_; lean_object* v___x_3567_; lean_object* v___x_3568_; lean_object* v___x_3570_; 
lean_dec_ref(v___y_3555_);
lean_dec(v___y_3553_);
lean_dec(v_fst_3546_);
lean_dec(v_decl_3471_);
v___x_3566_ = lean_io_error_to_string(v___y_3559_);
v___x_3567_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3567_, 0, v___x_3566_);
v___x_3568_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3568_, 0, v___x_3567_);
lean_inc(v_ref_3557_);
if (v_isShared_3550_ == 0)
{
lean_ctor_set(v___x_3549_, 1, v___x_3568_);
lean_ctor_set(v___x_3549_, 0, v_ref_3557_);
v___x_3570_ = v___x_3549_;
goto v_reusejp_3569_;
}
else
{
lean_object* v_reuseFailAlloc_3572_; 
v_reuseFailAlloc_3572_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3572_, 0, v_ref_3557_);
lean_ctor_set(v_reuseFailAlloc_3572_, 1, v___x_3568_);
v___x_3570_ = v_reuseFailAlloc_3572_;
goto v_reusejp_3569_;
}
v_reusejp_3569_:
{
uint8_t v_tag_3571_; 
v_tag_3571_ = 1;
struct lean_results_1 _res = {v___x_3570_, v_tag_3571_};
return _res;
}
}
}
v___jp_3573_:
{
lean_object* v___x_3577_; 
v___x_3577_ = lean_st_ref_get(v___y_3576_);
if (!lean_is_scalar(v_exportedInfo_x3f_3574_))
{
lean_object* v_env_3580_; lean_object* v_val_3581_; uint8_t v___x_3582_; lean_object* v___x_3583_; lean_object* v___x_3584_; 
v_env_3580_ = lean_ctor_get(v___x_3577_, 0);
lean_inc_ref(v_env_3580_);
lean_dec(v___x_3577_);
v_val_3581_ = lean_ctor_get(v_exportedInfo_x3f_3574_, 0);
v___x_3582_ = l_Lean_ConstantKind_ofConstantInfo(v_val_3581_);
v___x_3583_ = lean_box(v___x_3582_);
v___x_3584_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3584_, 0, v___x_3583_);
v___y_3552_ = v___y_3575_;
v___y_3553_ = v_exportedInfo_x3f_3574_;
v___y_3554_ = v___y_3576_;
v___y_3555_ = v_env_3580_;
v___y_3556_ = v___x_3584_;
goto v___jp_3551_;
}
else
{
lean_object* v_env_3578_; lean_object* v___x_3579_; 
v_env_3578_ = lean_ctor_get(v___x_3577_, 0);
lean_inc_ref(v_env_3578_);
lean_dec(v___x_3577_);
v___x_3579_ = lean_box(0);
v___y_3552_ = v___y_3575_;
v___y_3553_ = v_exportedInfo_x3f_3574_;
v___y_3554_ = v___y_3576_;
v___y_3555_ = v_env_3578_;
v___y_3556_ = v___x_3579_;
goto v___jp_3551_;
}
}
v___jp_3585_:
{
lean_object* v___x_3588_; 
lean_inc(v_fst_3546_);
v___x_3588_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3588_, 0, v_fst_3546_);
v_exportedInfo_x3f_3574_ = v___x_3588_;
v___y_3575_ = v___y_3586_;
v___y_3576_ = v___y_3587_;
goto v___jp_3573_;
}
v___jp_3589_:
{
lean_object* v___x_3592_; 
lean_inc(v_fst_3546_);
v___x_3592_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3592_, 0, v_fst_3546_);
v_exportedInfo_x3f_3574_ = v___x_3592_;
v___y_3575_ = v___y_3590_;
v___y_3576_ = v___y_3591_;
goto v___jp_3573_;
}
v___jp_3593_:
{
lean_object* v___x_3596_; uint8_t v___x_3597_; 
lean_inc(v_decl_3471_);
v___x_3596_ = l_Lean_Declaration_getTopLevelNames(v_decl_3471_);
v___x_3597_ = l_List_all___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__2(v___x_3596_);
lean_dec(v___x_3596_);
if (v___x_3597_ == 0)
{
lean_dec(v___x_3476_);
if (!lean_is_scalar(v_exportedInfo_x3f_3478_))
{
lean_object* v___x_3608_; lean_object* v_env_3609_; lean_object* v___x_3610_; lean_object* v___x_3611_; uint8_t v___x_3612_; lean_object* v___x_3613_; 
lean_dec(v_cls_3474_);
v___x_3608_ = lean_st_ref_get(v___y_3595_);
v_env_3609_ = lean_ctor_get(v___x_3608_, 0);
lean_inc_ref(v_env_3609_);
lean_dec(v___x_3608_);
v___x_3610_ = l___private_Lean_OriginalConstKind_0__Lean_privateConstKindsExt;
v___x_3611_ = lean_box(1);
v___x_3612_ = 0;
lean_inc(v_fst_3542_);
v___x_3613_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v___x_3610_, v_env_3609_, v_fst_3542_, v___x_3611_, v___x_3612_);
lean_dec_ref(v_env_3609_);
if (!lean_is_scalar(v___x_3613_))
{
lean_dec_ref_known(v___x_3613_, 1);
lean_dec_ref(v___x_3475_);
v_exportedInfo_x3f_3574_ = v_exportedInfo_x3f_3478_;
v___y_3575_ = v___y_3594_;
v___y_3576_ = v___y_3595_;
goto v___jp_3573_;
}
else
{
lean_object* v___x_3614_; lean_object* v_env_3615_; lean_object* v_nextMacroScope_3616_; lean_object* v_ngen_3617_; lean_object* v_auxDeclNGen_3618_; lean_object* v_traceState_3619_; lean_object* v_recordedDeps_3620_; lean_object* v_messages_3621_; lean_object* v_infoState_3622_; lean_object* v_snapshotTasks_3623_; lean_object* v___x_3625_; uint8_t v_isShared_3626_; uint8_t v_isSharedCheck_3632_; 
v___x_3614_ = lean_st_ref_take(v___y_3595_);
v_env_3615_ = lean_ctor_get(v___x_3614_, 0);
v_nextMacroScope_3616_ = lean_ctor_get(v___x_3614_, 1);
v_ngen_3617_ = lean_ctor_get(v___x_3614_, 2);
v_auxDeclNGen_3618_ = lean_ctor_get(v___x_3614_, 3);
v_traceState_3619_ = lean_ctor_get(v___x_3614_, 4);
v_recordedDeps_3620_ = lean_ctor_get(v___x_3614_, 6);
v_messages_3621_ = lean_ctor_get(v___x_3614_, 7);
v_infoState_3622_ = lean_ctor_get(v___x_3614_, 8);
v_snapshotTasks_3623_ = lean_ctor_get(v___x_3614_, 9);
v_isSharedCheck_3632_ = !lean_is_exclusive(v___x_3614_);
if (v_isSharedCheck_3632_ == 0)
{
lean_object* v_unused_3633_; 
v_unused_3633_ = lean_ctor_get(v___x_3614_, 5);
lean_dec(v_unused_3633_);
v___x_3625_ = v___x_3614_;
v_isShared_3626_ = v_isSharedCheck_3632_;
goto v_resetjp_3624_;
}
else
{
lean_inc(v_snapshotTasks_3623_);
lean_inc(v_infoState_3622_);
lean_inc(v_messages_3621_);
lean_inc(v_recordedDeps_3620_);
lean_inc(v_traceState_3619_);
lean_inc(v_auxDeclNGen_3618_);
lean_inc(v_ngen_3617_);
lean_inc(v_nextMacroScope_3616_);
lean_inc(v_env_3615_);
lean_dec(v___x_3614_);
v___x_3625_ = lean_box(0);
v_isShared_3626_ = v_isSharedCheck_3632_;
goto v_resetjp_3624_;
}
v_resetjp_3624_:
{
lean_object* v___x_3627_; lean_object* v___x_3629_; 
lean_inc(v_snd_3547_);
lean_inc(v_fst_3542_);
v___x_3627_ = l_Lean_MapDeclarationExtension_insert___redArg(v___x_3610_, v_env_3615_, v_fst_3542_, v_snd_3547_, v___x_3597_);
if (v_isShared_3626_ == 0)
{
lean_ctor_set(v___x_3625_, 5, v___x_3475_);
lean_ctor_set(v___x_3625_, 0, v___x_3627_);
v___x_3629_ = v___x_3625_;
goto v_reusejp_3628_;
}
else
{
lean_object* v_reuseFailAlloc_3631_; 
v_reuseFailAlloc_3631_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3631_, 0, v___x_3627_);
lean_ctor_set(v_reuseFailAlloc_3631_, 1, v_nextMacroScope_3616_);
lean_ctor_set(v_reuseFailAlloc_3631_, 2, v_ngen_3617_);
lean_ctor_set(v_reuseFailAlloc_3631_, 3, v_auxDeclNGen_3618_);
lean_ctor_set(v_reuseFailAlloc_3631_, 4, v_traceState_3619_);
lean_ctor_set(v_reuseFailAlloc_3631_, 5, v___x_3475_);
lean_ctor_set(v_reuseFailAlloc_3631_, 6, v_recordedDeps_3620_);
lean_ctor_set(v_reuseFailAlloc_3631_, 7, v_messages_3621_);
lean_ctor_set(v_reuseFailAlloc_3631_, 8, v_infoState_3622_);
lean_ctor_set(v_reuseFailAlloc_3631_, 9, v_snapshotTasks_3623_);
v___x_3629_ = v_reuseFailAlloc_3631_;
goto v_reusejp_3628_;
}
v_reusejp_3628_:
{
lean_object* v___x_3630_; 
v___x_3630_ = lean_st_ref_put(v___y_3595_, v___x_3629_);
v_exportedInfo_x3f_3574_ = v_exportedInfo_x3f_3478_;
v___y_3575_ = v___y_3594_;
v___y_3576_ = v___y_3595_;
goto v___jp_3573_;
}
}
}
}
else
{
lean_object* v_toCold_3598_; lean_object* v_options_3599_; uint8_t v_hasTrace_3600_; 
lean_dec_ref(v___x_3475_);
v_toCold_3598_ = lean_ctor_get(v___y_3594_, 0);
v_options_3599_ = lean_ctor_get(v_toCold_3598_, 2);
v_hasTrace_3600_ = lean_ctor_get_uint8(v_options_3599_, sizeof(void*)*1);
if (v_hasTrace_3600_ == 0)
{
lean_dec(v_cls_3474_);
v___y_3586_ = v___y_3594_;
v___y_3587_ = v___y_3595_;
goto v___jp_3585_;
}
else
{
lean_object* v_inheritedTraceOptions_3601_; lean_object* v___x_3602_; lean_object* v___x_3603_; uint8_t v___x_3604_; 
v_inheritedTraceOptions_3601_ = lean_ctor_get(v_toCold_3598_, 11);
v___x_3602_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0));
lean_inc(v_cls_3474_);
v___x_3603_ = l_Lean_Name_append(v___x_3602_, v_cls_3474_);
v___x_3604_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3601_, v_options_3599_, v___x_3603_);
lean_dec(v___x_3603_);
if (v___x_3604_ == 0)
{
lean_dec(v_cls_3474_);
v___y_3586_ = v___y_3594_;
v___y_3587_ = v___y_3595_;
goto v___jp_3585_;
}
else
{
lean_object* v___x_3605_; lean_object* v___y_3606_; uint8_t v___y_3607_; 
v___x_3605_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_3474_, v___x_3605_, v___y_3594_, v___y_3595_);
v___y_3606_ = _res.v0;
v___y_3607_ = _res.v1;
}
if (v___y_3607_ == 0)
{
lean_dec(v___y_3606_);
v___y_3586_ = v___y_3594_;
v___y_3587_ = v___y_3595_;
goto v___jp_3585_;
}
else
{
lean_del_object(v___x_3549_);
lean_dec(v_snd_3547_);
lean_dec(v_fst_3546_);
lean_dec(v_fst_3542_);
lean_dec(v_decl_3471_);
struct lean_results_1 _res = {v___y_3606_, v___y_3607_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_3634_; lean_object* v___y_3635_; uint8_t v___y_3636_; uint8_t v___x_3637_; 
lean_dec(v_exportedInfo_x3f_3478_);
lean_dec_ref(v___x_3475_);
v___x_3634_ = l_Lean_ResolveName_backward_privateInPublic;
{
struct lean_results_1 _res = l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3___redArg(v___x_3634_, v___y_3594_);
v___y_3635_ = _res.v0;
v___y_3636_ = _res.v1;
}
v___x_3637_ = lean_unbox(v___y_3635_);
lean_dec(v___y_3635_);
if (v___x_3637_ == 0)
{
lean_object* v_toCold_3638_; lean_object* v_options_3639_; uint8_t v_hasTrace_3640_; 
v_toCold_3638_ = lean_ctor_get(v___y_3594_, 0);
v_options_3639_ = lean_ctor_get(v_toCold_3638_, 2);
v_hasTrace_3640_ = lean_ctor_get_uint8(v_options_3639_, sizeof(void*)*1);
if (v_hasTrace_3640_ == 0)
{
lean_dec(v_cls_3474_);
v_exportedInfo_x3f_3574_ = v___x_3476_;
v___y_3575_ = v___y_3594_;
v___y_3576_ = v___y_3595_;
goto v___jp_3573_;
}
else
{
lean_object* v_inheritedTraceOptions_3641_; lean_object* v___x_3642_; lean_object* v___x_3643_; uint8_t v___x_3644_; 
v_inheritedTraceOptions_3641_ = lean_ctor_get(v_toCold_3638_, 11);
v___x_3642_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0));
lean_inc(v_cls_3474_);
v___x_3643_ = l_Lean_Name_append(v___x_3642_, v_cls_3474_);
v___x_3644_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3641_, v_options_3639_, v___x_3643_);
lean_dec(v___x_3643_);
if (v___x_3644_ == 0)
{
lean_dec(v_cls_3474_);
v_exportedInfo_x3f_3574_ = v___x_3476_;
v___y_3575_ = v___y_3594_;
v___y_3576_ = v___y_3595_;
goto v___jp_3573_;
}
else
{
lean_object* v___x_3645_; lean_object* v___y_3646_; uint8_t v___y_3647_; 
v___x_3645_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_3474_, v___x_3645_, v___y_3594_, v___y_3595_);
v___y_3646_ = _res.v0;
v___y_3647_ = _res.v1;
}
if (v___y_3647_ == 0)
{
lean_dec(v___y_3646_);
v_exportedInfo_x3f_3574_ = v___x_3476_;
v___y_3575_ = v___y_3594_;
v___y_3576_ = v___y_3595_;
goto v___jp_3573_;
}
else
{
lean_del_object(v___x_3549_);
lean_dec(v_snd_3547_);
lean_dec(v_fst_3546_);
lean_dec(v_fst_3542_);
lean_dec(v___x_3476_);
lean_dec(v_decl_3471_);
struct lean_results_1 _res = {v___y_3646_, v___y_3647_};
return _res;
}
}
}
}
else
{
lean_object* v_toCold_3648_; lean_object* v_options_3649_; uint8_t v_hasTrace_3650_; 
lean_dec(v___x_3476_);
v_toCold_3648_ = lean_ctor_get(v___y_3594_, 0);
v_options_3649_ = lean_ctor_get(v_toCold_3648_, 2);
v_hasTrace_3650_ = lean_ctor_get_uint8(v_options_3649_, sizeof(void*)*1);
if (v_hasTrace_3650_ == 0)
{
lean_dec(v_cls_3474_);
v___y_3590_ = v___y_3594_;
v___y_3591_ = v___y_3595_;
goto v___jp_3589_;
}
else
{
lean_object* v_inheritedTraceOptions_3651_; lean_object* v___x_3652_; lean_object* v___x_3653_; uint8_t v___x_3654_; 
v_inheritedTraceOptions_3651_ = lean_ctor_get(v_toCold_3648_, 11);
v___x_3652_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0));
lean_inc(v_cls_3474_);
v___x_3653_ = l_Lean_Name_append(v___x_3652_, v_cls_3474_);
v___x_3654_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3651_, v_options_3649_, v___x_3653_);
lean_dec(v___x_3653_);
if (v___x_3654_ == 0)
{
lean_dec(v_cls_3474_);
v___y_3590_ = v___y_3594_;
v___y_3591_ = v___y_3595_;
goto v___jp_3589_;
}
else
{
lean_object* v___x_3655_; lean_object* v___y_3656_; uint8_t v___y_3657_; 
v___x_3655_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_3474_, v___x_3655_, v___y_3594_, v___y_3595_);
v___y_3656_ = _res.v0;
v___y_3657_ = _res.v1;
}
if (v___y_3657_ == 0)
{
lean_dec(v___y_3656_);
v___y_3590_ = v___y_3594_;
v___y_3591_ = v___y_3595_;
goto v___jp_3589_;
}
else
{
lean_del_object(v___x_3549_);
lean_dec(v_snd_3547_);
lean_dec(v_fst_3546_);
lean_dec(v_fst_3542_);
lean_dec(v_decl_3471_);
struct lean_results_1 _res = {v___y_3656_, v___y_3657_};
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
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___boxed(lean_object* v_decl_3671_, lean_object* v_hasTrace_3672_, lean_object* v___x_3673_, lean_object* v_cls_3674_, lean_object* v___x_3675_, lean_object* v___x_3676_, lean_object* v_____x_3677_, lean_object* v_exportedInfo_x3f_3678_, lean_object* v___y_3679_, lean_object* v___y_3680_, lean_object* v___y_3681_){
_start:
{
uint8_t v_hasTrace_boxed_3682_; uint8_t v___x_53408__boxed_3683_; lean_object* v_res_3684_; 
v_hasTrace_boxed_3682_ = lean_unbox(v_hasTrace_3672_);
v___x_53408__boxed_3683_ = lean_unbox(v___x_3673_);
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9(v_decl_3671_, v_hasTrace_boxed_3682_, v___x_53408__boxed_3683_, v_cls_3674_, v___x_3675_, v___x_3676_, v_____x_3677_, v_exportedInfo_x3f_3678_, v___y_3679_, v___y_3680_);
v_res_3684_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3684_, 0, _res.v0);
}
lean_dec(v___y_3680_);
lean_dec_ref(v___y_3679_);
return v_res_3684_;
}
}
static lean_object* _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1(void){
_start:
{
lean_object* v___x_3686_; lean_object* v___x_3687_; 
v___x_3686_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__0));
v___x_3687_ = l_Lean_stringToMessageData(v___x_3686_);
return v___x_3687_;
}
}
static lean_object* _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3(void){
_start:
{
lean_object* v___x_3689_; lean_object* v___x_3690_; 
v___x_3689_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__2));
v___x_3690_ = l_Lean_stringToMessageData(v___x_3689_);
return v___x_3690_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5(lean_object* v___f_3691_, uint8_t v___x_3692_, uint8_t v_forceExpose_3693_, lean_object* v___x_3694_, lean_object* v_cls_3695_, lean_object* v_defn_3696_, lean_object* v___y_3697_, lean_object* v___y_3698_){
_start:
{
lean_object* v_exportedInfo_x3f_3701_; lean_object* v___y_3702_; lean_object* v___y_3703_; lean_object* v___y_3713_; lean_object* v___y_3714_; lean_object* v___y_3715_; uint8_t v___y_3716_; uint8_t v___y_3721_; lean_object* v___x_3726_; lean_object* v_env_3727_; lean_object* v___x_3728_; 
v___x_3726_ = lean_st_ref_get(v___y_3698_);
v_env_3727_ = lean_ctor_get(v___x_3726_, 0);
lean_inc_ref(v_env_3727_);
lean_dec(v___x_3726_);
v___x_3728_ = lean_st_ref_get(v___y_3698_);
if (v_forceExpose_3693_ == 0)
{
lean_object* v_env_3729_; lean_object* v___x_3730_; uint8_t v_isModule_3731_; 
v_env_3729_ = lean_ctor_get(v___x_3728_, 0);
lean_inc_ref(v_env_3729_);
lean_dec(v___x_3728_);
v___x_3730_ = l_Lean_Environment_header(v_env_3727_);
lean_dec_ref(v_env_3727_);
v_isModule_3731_ = lean_ctor_get_uint8(v___x_3730_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_3730_);
if (v_isModule_3731_ == 0)
{
lean_dec_ref(v_env_3729_);
lean_dec(v_cls_3695_);
v_exportedInfo_x3f_3701_ = v___x_3694_;
v___y_3702_ = v___y_3697_;
v___y_3703_ = v___y_3698_;
goto v___jp_3700_;
}
else
{
uint8_t v_isExporting_3732_; 
v_isExporting_3732_ = lean_ctor_get_uint8(v_env_3729_, sizeof(void*)*13);
lean_dec_ref(v_env_3729_);
if (v_isExporting_3732_ == 0)
{
lean_object* v_toCold_3733_; lean_object* v_options_3734_; uint8_t v_hasTrace_3735_; 
lean_dec(v___x_3694_);
v_toCold_3733_ = lean_ctor_get(v___y_3697_, 0);
v_options_3734_ = lean_ctor_get(v_toCold_3733_, 2);
v_hasTrace_3735_ = lean_ctor_get_uint8(v_options_3734_, sizeof(void*)*1);
if (v_hasTrace_3735_ == 0)
{
lean_dec(v_cls_3695_);
v___y_3721_ = v_isModule_3731_;
goto v___jp_3720_;
}
else
{
lean_object* v_inheritedTraceOptions_3736_; lean_object* v___x_3737_; lean_object* v___x_3738_; uint8_t v___x_3739_; 
v_inheritedTraceOptions_3736_ = lean_ctor_get(v_toCold_3733_, 11);
v___x_3737_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0));
lean_inc(v_cls_3695_);
v___x_3738_ = l_Lean_Name_append(v___x_3737_, v_cls_3695_);
v___x_3739_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3736_, v_options_3734_, v___x_3738_);
lean_dec(v___x_3738_);
if (v___x_3739_ == 0)
{
lean_dec(v_cls_3695_);
v___y_3721_ = v_isModule_3731_;
goto v___jp_3720_;
}
else
{
lean_object* v_toConstantVal_3740_; lean_object* v_name_3741_; lean_object* v___x_3742_; lean_object* v___x_3743_; lean_object* v___x_3744_; lean_object* v___x_3745_; lean_object* v___x_3746_; lean_object* v___y_3747_; uint8_t v___y_3748_; 
v_toConstantVal_3740_ = lean_ctor_get(v_defn_3696_, 0);
v_name_3741_ = lean_ctor_get(v_toConstantVal_3740_, 0);
v___x_3742_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1);
lean_inc(v_name_3741_);
v___x_3743_ = l_Lean_MessageData_ofName(v_name_3741_);
v___x_3744_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3744_, 0, v___x_3742_);
lean_ctor_set(v___x_3744_, 1, v___x_3743_);
v___x_3745_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3);
v___x_3746_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3746_, 0, v___x_3744_);
lean_ctor_set(v___x_3746_, 1, v___x_3745_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_3695_, v___x_3746_, v___y_3697_, v___y_3698_);
v___y_3747_ = _res.v0;
v___y_3748_ = _res.v1;
}
if (v___y_3748_ == 0)
{
lean_dec(v___y_3747_);
v___y_3721_ = v_isModule_3731_;
goto v___jp_3720_;
}
else
{
lean_dec_ref(v_defn_3696_);
lean_dec_ref(v___f_3691_);
struct lean_results_1 _res = {v___y_3747_, v___y_3748_};
return _res;
}
}
}
}
else
{
lean_dec(v_cls_3695_);
v_exportedInfo_x3f_3701_ = v___x_3694_;
v___y_3702_ = v___y_3697_;
v___y_3703_ = v___y_3698_;
goto v___jp_3700_;
}
}
}
else
{
lean_dec(v___x_3728_);
lean_dec_ref(v_env_3727_);
lean_dec(v_cls_3695_);
v_exportedInfo_x3f_3701_ = v___x_3694_;
v___y_3702_ = v___y_3697_;
v___y_3703_ = v___y_3698_;
goto v___jp_3700_;
}
v___jp_3700_:
{
lean_object* v_toConstantVal_3704_; lean_object* v_name_3705_; lean_object* v___x_3706_; uint8_t v___x_3707_; lean_object* v___x_3708_; lean_object* v___x_3709_; lean_object* v___x_3710_; lean_object* v___x_3711_; 
v_toConstantVal_3704_ = lean_ctor_get(v_defn_3696_, 0);
v_name_3705_ = lean_ctor_get(v_toConstantVal_3704_, 0);
lean_inc(v_name_3705_);
v___x_3706_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3706_, 0, v_defn_3696_);
v___x_3707_ = 0;
v___x_3708_ = lean_box(v___x_3707_);
v___x_3709_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3709_, 0, v___x_3706_);
lean_ctor_set(v___x_3709_, 1, v___x_3708_);
v___x_3710_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3710_, 0, v_name_3705_);
lean_ctor_set(v___x_3710_, 1, v___x_3709_);
lean_inc(v___y_3703_);
lean_inc_ref(v___y_3702_);
v___x_3711_ = lean_apply_5(v___f_3691_, v___x_3710_, v_exportedInfo_x3f_3701_, v___y_3702_, v___y_3703_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3711_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3711_);
lean_dec_ref(v___x_3711_);
return _res;
}
v___jp_3712_:
{
lean_object* v___x_3717_; lean_object* v___x_3718_; lean_object* v___x_3719_; 
v___x_3717_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3717_, 0, v___y_3713_);
lean_ctor_set_uint8(v___x_3717_, sizeof(void*)*1, v___y_3716_);
v___x_3718_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3718_, 0, v___x_3717_);
v___x_3719_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3719_, 0, v___x_3718_);
v_exportedInfo_x3f_3701_ = v___x_3719_;
v___y_3702_ = v___y_3715_;
v___y_3703_ = v___y_3714_;
goto v___jp_3700_;
}
v___jp_3720_:
{
lean_object* v_toConstantVal_3722_; uint8_t v_safety_3723_; uint8_t v___x_3724_; uint8_t v___x_3725_; 
v_toConstantVal_3722_ = lean_ctor_get(v_defn_3696_, 0);
v_safety_3723_ = lean_ctor_get_uint8(v_defn_3696_, sizeof(void*)*4);
v___x_3724_ = 1;
v___x_3725_ = l_Lean_instBEqDefinitionSafety_beq(v_safety_3723_, v___x_3724_);
if (v___x_3725_ == 0)
{
lean_inc_ref(v_toConstantVal_3722_);
v___y_3713_ = v_toConstantVal_3722_;
v___y_3714_ = v___y_3698_;
v___y_3715_ = v___y_3697_;
v___y_3716_ = v___y_3721_;
goto v___jp_3712_;
}
else
{
lean_inc_ref(v_toConstantVal_3722_);
v___y_3713_ = v_toConstantVal_3722_;
v___y_3714_ = v___y_3698_;
v___y_3715_ = v___y_3697_;
v___y_3716_ = v___x_3692_;
goto v___jp_3712_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___boxed(lean_object* v___f_3749_, lean_object* v___x_3750_, lean_object* v_forceExpose_3751_, lean_object* v___x_3752_, lean_object* v_cls_3753_, lean_object* v_defn_3754_, lean_object* v___y_3755_, lean_object* v___y_3756_, lean_object* v___y_3757_){
_start:
{
uint8_t v___x_53784__boxed_3758_; uint8_t v_forceExpose_boxed_3759_; lean_object* v_res_3760_; 
v___x_53784__boxed_3758_ = lean_unbox(v___x_3750_);
v_forceExpose_boxed_3759_ = lean_unbox(v_forceExpose_3751_);
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5(v___f_3749_, v___x_53784__boxed_3758_, v_forceExpose_boxed_3759_, v___x_3752_, v_cls_3753_, v_defn_3754_, v___y_3755_, v___y_3756_);
v_res_3760_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3760_, 0, _res.v0);
}
lean_dec(v___y_3756_);
lean_dec_ref(v___y_3755_);
return v_res_3760_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__6(lean_object* v_val_3761_, lean_object* v___f_3762_, lean_object* v_____r_3763_, lean_object* v_exportedInfo_x3f_3764_, lean_object* v___y_3765_, lean_object* v___y_3766_){
_start:
{
lean_object* v_toConstantVal_3768_; lean_object* v_name_3769_; lean_object* v___x_3770_; uint8_t v___x_3771_; lean_object* v___x_3772_; lean_object* v___x_3773_; lean_object* v___x_3774_; lean_object* v___x_3775_; 
v_toConstantVal_3768_ = lean_ctor_get(v_val_3761_, 0);
v_name_3769_ = lean_ctor_get(v_toConstantVal_3768_, 0);
lean_inc(v_name_3769_);
v___x_3770_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_3770_, 0, v_val_3761_);
v___x_3771_ = 1;
v___x_3772_ = lean_box(v___x_3771_);
v___x_3773_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3773_, 0, v___x_3770_);
lean_ctor_set(v___x_3773_, 1, v___x_3772_);
v___x_3774_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3774_, 0, v_name_3769_);
lean_ctor_set(v___x_3774_, 1, v___x_3773_);
lean_inc(v___y_3766_);
lean_inc_ref(v___y_3765_);
v___x_3775_ = lean_apply_5(v___f_3762_, v___x_3774_, v_exportedInfo_x3f_3764_, v___y_3765_, v___y_3766_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3775_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3775_);
lean_dec_ref(v___x_3775_);
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__6___boxed(lean_object* v_val_3776_, lean_object* v___f_3777_, lean_object* v_____r_3778_, lean_object* v_exportedInfo_x3f_3779_, lean_object* v___y_3780_, lean_object* v___y_3781_, lean_object* v___y_3782_){
_start:
{
lean_object* v_res_3783_; 
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__6(v_val_3776_, v___f_3777_, v_____r_3778_, v_exportedInfo_x3f_3779_, v___y_3780_, v___y_3781_);
v_res_3783_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3783_, 0, _res.v0);
}
lean_dec(v___y_3781_);
lean_dec_ref(v___y_3780_);
return v_res_3783_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__7(lean_object* v_val_3784_, uint8_t v___x_3785_, lean_object* v___f_3786_, lean_object* v_____r_3787_, lean_object* v___y_3788_, lean_object* v___y_3789_){
_start:
{
lean_object* v_toConstantVal_3791_; lean_object* v___x_3792_; lean_object* v___x_3793_; lean_object* v___x_3794_; lean_object* v___x_3795_; lean_object* v___x_3796_; 
v_toConstantVal_3791_ = lean_ctor_get(v_val_3784_, 0);
lean_inc_ref(v_toConstantVal_3791_);
v___x_3792_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3792_, 0, v_toConstantVal_3791_);
lean_ctor_set_uint8(v___x_3792_, sizeof(void*)*1, v___x_3785_);
v___x_3793_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3793_, 0, v___x_3792_);
v___x_3794_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3794_, 0, v___x_3793_);
v___x_3795_ = lean_box(0);
lean_inc(v___y_3789_);
lean_inc_ref(v___y_3788_);
v___x_3796_ = lean_apply_5(v___f_3786_, v___x_3795_, v___x_3794_, v___y_3788_, v___y_3789_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3796_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3796_);
lean_dec_ref(v___x_3796_);
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__7___boxed(lean_object* v_val_3797_, lean_object* v___x_3798_, lean_object* v___f_3799_, lean_object* v_____r_3800_, lean_object* v___y_3801_, lean_object* v___y_3802_, lean_object* v___y_3803_){
_start:
{
uint8_t v___x_53909__boxed_3804_; lean_object* v_res_3805_; 
v___x_53909__boxed_3804_ = lean_unbox(v___x_3798_);
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__7(v_val_3797_, v___x_53909__boxed_3804_, v___f_3799_, v_____r_3800_, v___y_3801_, v___y_3802_);
v_res_3805_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3805_, 0, _res.v0);
}
lean_dec(v___y_3802_);
lean_dec_ref(v___y_3801_);
lean_dec_ref(v_val_3797_);
return v_res_3805_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__8(lean_object* v_val_3806_, lean_object* v___f_3807_, lean_object* v_____r_3808_, lean_object* v_exportedInfo_x3f_3809_, lean_object* v___y_3810_, lean_object* v___y_3811_){
_start:
{
lean_object* v_toConstantVal_3813_; lean_object* v_name_3814_; lean_object* v___x_3815_; uint8_t v___x_3816_; lean_object* v___x_3817_; lean_object* v___x_3818_; lean_object* v___x_3819_; lean_object* v___x_3820_; 
v_toConstantVal_3813_ = lean_ctor_get(v_val_3806_, 0);
v_name_3814_ = lean_ctor_get(v_toConstantVal_3813_, 0);
lean_inc(v_name_3814_);
v___x_3815_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3815_, 0, v_val_3806_);
v___x_3816_ = 3;
v___x_3817_ = lean_box(v___x_3816_);
v___x_3818_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3818_, 0, v___x_3815_);
lean_ctor_set(v___x_3818_, 1, v___x_3817_);
v___x_3819_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3819_, 0, v_name_3814_);
lean_ctor_set(v___x_3819_, 1, v___x_3818_);
lean_inc(v___y_3811_);
lean_inc_ref(v___y_3810_);
v___x_3820_ = lean_apply_5(v___f_3807_, v___x_3819_, v_exportedInfo_x3f_3809_, v___y_3810_, v___y_3811_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3820_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3820_);
lean_dec_ref(v___x_3820_);
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__8___boxed(lean_object* v_val_3821_, lean_object* v___f_3822_, lean_object* v_____r_3823_, lean_object* v_exportedInfo_x3f_3824_, lean_object* v___y_3825_, lean_object* v___y_3826_, lean_object* v___y_3827_){
_start:
{
lean_object* v_res_3828_; 
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__8(v_val_3821_, v___f_3822_, v_____r_3823_, v_exportedInfo_x3f_3824_, v___y_3825_, v___y_3826_);
v_res_3828_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3828_, 0, _res.v0);
}
lean_dec(v___y_3826_);
lean_dec_ref(v___y_3825_);
return v_res_3828_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__10(lean_object* v_val_3829_, lean_object* v___f_3830_, lean_object* v_____r_3831_, lean_object* v___y_3832_, lean_object* v___y_3833_){
_start:
{
lean_object* v_toConstantVal_3835_; uint8_t v_isUnsafe_3836_; lean_object* v___x_3837_; lean_object* v___x_3838_; lean_object* v___x_3839_; lean_object* v___x_3840_; lean_object* v___x_3841_; 
v_toConstantVal_3835_ = lean_ctor_get(v_val_3829_, 0);
v_isUnsafe_3836_ = lean_ctor_get_uint8(v_val_3829_, sizeof(void*)*3);
lean_inc_ref(v_toConstantVal_3835_);
v___x_3837_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3837_, 0, v_toConstantVal_3835_);
lean_ctor_set_uint8(v___x_3837_, sizeof(void*)*1, v_isUnsafe_3836_);
v___x_3838_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3838_, 0, v___x_3837_);
v___x_3839_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3839_, 0, v___x_3838_);
v___x_3840_ = lean_box(0);
lean_inc(v___y_3833_);
lean_inc_ref(v___y_3832_);
v___x_3841_ = lean_apply_5(v___f_3830_, v___x_3840_, v___x_3839_, v___y_3832_, v___y_3833_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3841_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3841_);
lean_dec_ref(v___x_3841_);
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__10___boxed(lean_object* v_val_3842_, lean_object* v___f_3843_, lean_object* v_____r_3844_, lean_object* v___y_3845_, lean_object* v___y_3846_, lean_object* v___y_3847_){
_start:
{
lean_object* v_res_3848_; 
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__10(v_val_3842_, v___f_3843_, v_____r_3844_, v___y_3845_, v___y_3846_);
v_res_3848_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3848_, 0, _res.v0);
}
lean_dec(v___y_3846_);
lean_dec_ref(v___y_3845_);
lean_dec_ref(v_val_3842_);
return v_res_3848_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__14(lean_object* v_decl_3849_, uint8_t v___x_3850_, lean_object* v_cls_3851_, lean_object* v___x_3852_, lean_object* v___x_3853_, lean_object* v_____x_3854_, lean_object* v_exportedInfo_x3f_3855_, lean_object* v___y_3856_, lean_object* v___y_3857_){
_start:
{
lean_object* v___y_3860_; lean_object* v___y_3861_; lean_object* v_a_3862_; lean_object* v___y_3867_; lean_object* v___y_3868_; uint8_t v___y_3869_; lean_object* v___y_3870_; lean_object* v___y_3871_; lean_object* v___y_3872_; lean_object* v___y_3873_; lean_object* v___y_3874_; lean_object* v___y_3875_; lean_object* v___y_3876_; lean_object* v___y_3877_; lean_object* v___y_3878_; lean_object* v_snd_3919_; lean_object* v_fst_3920_; lean_object* v___x_3922_; uint8_t v_isShared_3923_; uint8_t v_isSharedCheck_4049_; 
v_snd_3919_ = lean_ctor_get(v_____x_3854_, 1);
v_fst_3920_ = lean_ctor_get(v_____x_3854_, 0);
v_isSharedCheck_4049_ = !lean_is_exclusive(v_____x_3854_);
if (v_isSharedCheck_4049_ == 0)
{
v___x_3922_ = v_____x_3854_;
v_isShared_3923_ = v_isSharedCheck_4049_;
goto v_resetjp_3921_;
}
else
{
lean_inc(v_snd_3919_);
lean_inc(v_fst_3920_);
lean_dec(v_____x_3854_);
v___x_3922_ = lean_box(0);
v_isShared_3923_ = v_isSharedCheck_4049_;
goto v_resetjp_3921_;
}
v___jp_3859_:
{
lean_object* v___y_3863_; uint8_t v___y_3864_; uint8_t v_tag_3865_; 
{
struct lean_results_1 _res = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_3861_, v___y_3860_);
v___y_3863_ = _res.v0;
v___y_3864_ = _res.v1;
}
lean_dec(v___y_3863_);
v_tag_3865_ = 1;
struct lean_results_1 _res = {v_a_3862_, v_tag_3865_};
return _res;
}
v___jp_3866_:
{
lean_object* v___y_3879_; uint8_t v___y_3880_; 
lean_inc_ref(v___y_3870_);
{
struct lean_results_1 _res = l_Lean_Environment_AddConstAsyncResult_commitConst(v___y_3871_, v___y_3870_, v___y_3874_, v___y_3878_);
v___y_3879_ = _res.v0;
v___y_3880_ = _res.v1;
}
if (v___y_3880_ == 0)
{
lean_object* v___y_3881_; uint8_t v___y_3882_; lean_object* v___x_3883_; lean_object* v___x_3884_; uint8_t v___x_3885_; 
lean_dec(v___y_3879_);
lean_dec(v___y_3875_);
lean_inc_ref(v___y_3876_);
{
struct lean_results_1 _res = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_3876_, v___y_3872_);
v___y_3881_ = _res.v0;
v___y_3882_ = _res.v1;
}
lean_dec(v___y_3881_);
v___x_3883_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_3868_);
v___x_3884_ = l_Lean_Elab_async;
v___x_3885_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v___x_3883_, v___x_3884_);
lean_dec_ref(v___x_3883_);
if (v___x_3885_ == 0)
{
lean_object* v___y_3886_; uint8_t v___y_3887_; lean_object* v___y_3888_; uint8_t v___y_3889_; 
lean_dec_ref(v___y_3873_);
lean_dec_ref(v___y_3867_);
{
struct lean_results_1 _res = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_3870_, v___y_3872_);
v___y_3886_ = _res.v0;
v___y_3887_ = _res.v1;
}
lean_dec(v___y_3886_);
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_3849_, v___y_3868_, v___y_3872_);
v___y_3888_ = _res.v0;
v___y_3889_ = _res.v1;
}
if (v___y_3889_ == 0)
{
lean_object* v___x_3890_; lean_object* v___x_3891_; 
lean_inc(v___y_3888_);
v___x_3890_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3890_, 0, v___y_3888_);
v___x_3891_ = lean_apply_2(v___y_3877_, v___x_3890_, lean_box(0));
if (lean_ptr_tag(v___x_3891_) == 0)
{
lean_object* v___y_3892_; uint8_t v___y_3893_; uint8_t v_tag_3894_; 
lean_dec_ref_known(v___x_3891_, 1);
{
struct lean_results_1 _res = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_3876_, v___y_3872_);
v___y_3892_ = _res.v0;
v___y_3893_ = _res.v1;
}
lean_dec(v___y_3892_);
v_tag_3894_ = 0;
struct lean_results_1 _res = {v___y_3888_, v_tag_3894_};
return _res;
}
else
{
lean_object* v_a_3895_; 
lean_dec(v___y_3888_);
v_a_3895_ = lean_ctor_get(v___x_3891_, 0);
lean_inc(v_a_3895_);
lean_dec_ref_known(v___x_3891_, 1);
v___y_3860_ = v___y_3872_;
v___y_3861_ = v___y_3876_;
v_a_3862_ = v_a_3895_;
goto v___jp_3859_;
}
}
else
{
lean_object* v___x_3896_; lean_object* v___x_3897_; 
v___x_3896_ = lean_box(0);
v___x_3897_ = lean_apply_2(v___y_3877_, v___x_3896_, lean_box(0));
if (lean_ptr_tag(v___x_3897_) == 0)
{
lean_dec_ref_known(v___x_3897_, 1);
v___y_3860_ = v___y_3872_;
v___y_3861_ = v___y_3876_;
v_a_3862_ = v___y_3888_;
goto v___jp_3859_;
}
else
{
lean_object* v_a_3898_; 
lean_dec(v___y_3888_);
v_a_3898_ = lean_ctor_get(v___x_3897_, 0);
lean_inc(v_a_3898_);
lean_dec_ref_known(v___x_3897_, 1);
v___y_3860_ = v___y_3872_;
v___y_3861_ = v___y_3876_;
v_a_3862_ = v_a_3898_;
goto v___jp_3859_;
}
}
}
else
{
lean_object* v___x_3899_; lean_object* v___x_3900_; lean_object* v___x_3901_; lean_object* v___x_3902_; lean_object* v___x_3903_; lean_object* v___y_3904_; uint8_t v___y_3905_; 
lean_dec_ref(v___y_3877_);
lean_dec_ref(v___y_3876_);
lean_dec_ref(v___y_3870_);
lean_dec(v_decl_3849_);
v___x_3899_ = l_IO_CancelToken_new();
v___x_3900_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3900_, 0, v___x_3899_);
v___x_3901_ = lean_unsigned_to_nat(0u);
v___x_3902_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__1));
v___x_3903_ = l_Lean_Name_toString(v___x_3902_, v___x_3850_);
lean_inc_ref(v___x_3900_);
{
struct lean_results_1 _res = l_Lean_Core_wrapAsyncAsSnapshot___redArg(v___y_3867_, v___x_3900_, v___x_3903_, v___y_3868_, v___y_3872_);
v___y_3904_ = _res.v0;
v___y_3905_ = _res.v1;
}
if (v___y_3905_ == 0)
{
lean_object* v_checked_3906_; lean_object* v___x_3907_; lean_object* v___x_3908_; lean_object* v___x_3909_; lean_object* v___x_3910_; 
v_checked_3906_ = lean_ctor_get(v___y_3873_, 2);
lean_inc_ref(v_checked_3906_);
lean_dec_ref(v___y_3873_);
v___x_3907_ = lean_io_map_task(v___y_3904_, v_checked_3906_, v___x_3901_, v___y_3869_);
v___x_3908_ = lean_box(0);
v___x_3909_ = lean_box(2);
v___x_3910_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3910_, 0, v___x_3908_);
lean_ctor_set(v___x_3910_, 1, v___x_3909_);
lean_ctor_set(v___x_3910_, 2, v___x_3900_);
lean_ctor_set(v___x_3910_, 3, v___x_3907_);
return l_Lean_Core_logSnapshotTask___redArg(v___x_3910_, v___y_3872_);
}
else
{
uint8_t v_tag_3913_; 
lean_dec_ref_known(v___x_3900_, 1);
lean_dec_ref(v___y_3873_);
v_tag_3913_ = 1;
struct lean_results_1 _res = {v___y_3904_, v_tag_3913_};
return _res;
}
}
}
else
{
lean_object* v___x_3914_; lean_object* v___x_3915_; lean_object* v___x_3916_; lean_object* v___x_3917_; uint8_t v_tag_3918_; 
lean_dec_ref(v___y_3877_);
lean_dec_ref(v___y_3876_);
lean_dec_ref(v___y_3873_);
lean_dec_ref(v___y_3870_);
lean_dec_ref(v___y_3867_);
lean_dec(v_decl_3849_);
v___x_3914_ = lean_io_error_to_string(v___y_3879_);
v___x_3915_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3915_, 0, v___x_3914_);
v___x_3916_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3916_, 0, v___x_3915_);
v___x_3917_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3917_, 0, v___y_3875_);
lean_ctor_set(v___x_3917_, 1, v___x_3916_);
v_tag_3918_ = 1;
struct lean_results_1 _res = {v___x_3917_, v_tag_3918_};
return _res;
}
}
v_resetjp_3921_:
{
lean_object* v_fst_3924_; lean_object* v_snd_3925_; lean_object* v___x_3927_; uint8_t v_isShared_3928_; uint8_t v_isSharedCheck_4048_; 
v_fst_3924_ = lean_ctor_get(v_snd_3919_, 0);
v_snd_3925_ = lean_ctor_get(v_snd_3919_, 1);
v_isSharedCheck_4048_ = !lean_is_exclusive(v_snd_3919_);
if (v_isSharedCheck_4048_ == 0)
{
v___x_3927_ = v_snd_3919_;
v_isShared_3928_ = v_isSharedCheck_4048_;
goto v_resetjp_3926_;
}
else
{
lean_inc(v_snd_3925_);
lean_inc(v_fst_3924_);
lean_dec(v_snd_3919_);
v___x_3927_ = lean_box(0);
v_isShared_3928_ = v_isSharedCheck_4048_;
goto v_resetjp_3926_;
}
v_resetjp_3926_:
{
lean_object* v___y_3930_; lean_object* v___y_3931_; lean_object* v___y_3932_; lean_object* v___y_3933_; lean_object* v___y_3934_; lean_object* v_exportedInfo_x3f_3953_; lean_object* v___y_3954_; lean_object* v___y_3955_; lean_object* v___y_3965_; lean_object* v___y_3966_; lean_object* v___y_3969_; lean_object* v___y_3970_; lean_object* v___y_3973_; lean_object* v___y_3974_; lean_object* v___x_4037_; lean_object* v_env_4038_; uint8_t v___x_4039_; 
v___x_4037_ = lean_st_ref_get(v___y_3857_);
v_env_4038_ = lean_ctor_get(v___x_4037_, 0);
lean_inc_ref(v_env_4038_);
lean_dec(v___x_4037_);
v___x_4039_ = l_Lean_Environment_containsOnBranch(v_env_4038_, v_fst_3920_);
lean_dec_ref(v_env_4038_);
if (v___x_4039_ == 0)
{
lean_del_object(v___x_3922_);
v___y_3973_ = v___y_3856_;
v___y_3974_ = v___y_3857_;
goto v___jp_3972_;
}
else
{
lean_object* v___x_4040_; lean_object* v_env_4041_; lean_object* v___x_4042_; lean_object* v___x_4044_; 
lean_del_object(v___x_3927_);
lean_dec(v_snd_3925_);
lean_dec(v_fst_3924_);
lean_dec(v_exportedInfo_x3f_3855_);
lean_dec(v___x_3853_);
lean_dec_ref(v___x_3852_);
lean_dec(v_cls_3851_);
lean_dec(v_decl_3849_);
v___x_4040_ = lean_st_ref_get(v___y_3857_);
v_env_4041_ = lean_ctor_get(v___x_4040_, 0);
lean_inc_ref(v_env_4041_);
lean_dec(v___x_4040_);
v___x_4042_ = lean_elab_environment_to_kernel_env(v_env_4041_);
lean_dec_ref(v_env_4041_);
if (v_isShared_3923_ == 0)
{
lean_ctor_set_tag(v___x_3922_, 1);
lean_ctor_set(v___x_3922_, 1, v_fst_3920_);
lean_ctor_set(v___x_3922_, 0, v___x_4042_);
v___x_4044_ = v___x_3922_;
goto v_reusejp_4043_;
}
else
{
lean_object* v_reuseFailAlloc_4047_; 
v_reuseFailAlloc_4047_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4047_, 0, v___x_4042_);
lean_ctor_set(v_reuseFailAlloc_4047_, 1, v_fst_3920_);
v___x_4044_ = v_reuseFailAlloc_4047_;
goto v_reusejp_4043_;
}
v_reusejp_4043_:
{
return l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0___redArg(v___x_4044_, v___y_3856_, v___y_3857_);
}
}
v___jp_3929_:
{
lean_object* v_ref_3935_; uint8_t v___x_3936_; uint8_t v___x_3937_; lean_object* v___y_3938_; uint8_t v___y_3939_; 
v_ref_3935_ = lean_ctor_get(v___y_3930_, 2);
v___x_3936_ = 0;
v___x_3937_ = lean_unbox(v_snd_3925_);
lean_dec(v_snd_3925_);
lean_inc_ref(v___y_3933_);
{
struct lean_results_1 _res = l_Lean_Environment_addConstAsync(v___y_3933_, v_fst_3920_, v___x_3937_, v___y_3934_, v___x_3936_, v___x_3850_);
v___y_3938_ = _res.v0;
v___y_3939_ = _res.v1;
}
if (v___y_3939_ == 0)
{
lean_object* v_mainEnv_3940_; lean_object* v_asyncEnv_3941_; lean_object* v___f_3942_; lean_object* v___f_3943_; lean_object* v___x_3944_; 
lean_del_object(v___x_3927_);
v_mainEnv_3940_ = lean_ctor_get(v___y_3938_, 0);
lean_inc_ref(v_mainEnv_3940_);
v_asyncEnv_3941_ = lean_ctor_get(v___y_3938_, 1);
lean_inc_ref_n(v_asyncEnv_3941_, 2);
lean_inc(v_ref_3935_);
lean_inc_n(v___y_3938_, 2);
lean_inc(v___y_3932_);
v___f_3942_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__0___boxed), 5, 3);
lean_closure_set(v___f_3942_, 0, v___y_3932_);
lean_closure_set(v___f_3942_, 1, v___y_3938_);
lean_closure_set(v___f_3942_, 2, v_ref_3935_);
lean_inc(v_decl_3849_);
v___f_3943_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__2___boxed), 7, 3);
lean_closure_set(v___f_3943_, 0, v___y_3938_);
lean_closure_set(v___f_3943_, 1, v_asyncEnv_3941_);
lean_closure_set(v___f_3943_, 2, v_decl_3849_);
v___x_3944_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3944_, 0, v_fst_3924_);
if (!lean_is_scalar(v___y_3931_))
{
lean_inc(v_ref_3935_);
v___y_3867_ = v___f_3943_;
v___y_3868_ = v___y_3930_;
v___y_3869_ = v___x_3936_;
v___y_3870_ = v_asyncEnv_3941_;
v___y_3871_ = v___y_3938_;
v___y_3872_ = v___y_3932_;
v___y_3873_ = v___y_3933_;
v___y_3874_ = v___x_3944_;
v___y_3875_ = v_ref_3935_;
v___y_3876_ = v_mainEnv_3940_;
v___y_3877_ = v___f_3942_;
v___y_3878_ = v___y_3931_;
goto v___jp_3866_;
}
else
{
lean_inc(v_ref_3935_);
lean_inc_ref(v___x_3944_);
v___y_3867_ = v___f_3943_;
v___y_3868_ = v___y_3930_;
v___y_3869_ = v___x_3936_;
v___y_3870_ = v_asyncEnv_3941_;
v___y_3871_ = v___y_3938_;
v___y_3872_ = v___y_3932_;
v___y_3873_ = v___y_3933_;
v___y_3874_ = v___x_3944_;
v___y_3875_ = v_ref_3935_;
v___y_3876_ = v_mainEnv_3940_;
v___y_3877_ = v___f_3942_;
v___y_3878_ = v___x_3944_;
goto v___jp_3866_;
}
}
else
{
lean_object* v___x_3945_; lean_object* v___x_3946_; lean_object* v___x_3947_; lean_object* v___x_3949_; 
lean_dec_ref(v___y_3933_);
lean_dec(v___y_3931_);
lean_dec(v_fst_3924_);
lean_dec(v_decl_3849_);
v___x_3945_ = lean_io_error_to_string(v___y_3938_);
v___x_3946_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3946_, 0, v___x_3945_);
v___x_3947_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3947_, 0, v___x_3946_);
lean_inc(v_ref_3935_);
if (v_isShared_3928_ == 0)
{
lean_ctor_set(v___x_3927_, 1, v___x_3947_);
lean_ctor_set(v___x_3927_, 0, v_ref_3935_);
v___x_3949_ = v___x_3927_;
goto v_reusejp_3948_;
}
else
{
lean_object* v_reuseFailAlloc_3951_; 
v_reuseFailAlloc_3951_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3951_, 0, v_ref_3935_);
lean_ctor_set(v_reuseFailAlloc_3951_, 1, v___x_3947_);
v___x_3949_ = v_reuseFailAlloc_3951_;
goto v_reusejp_3948_;
}
v_reusejp_3948_:
{
uint8_t v_tag_3950_; 
v_tag_3950_ = 1;
struct lean_results_1 _res = {v___x_3949_, v_tag_3950_};
return _res;
}
}
}
v___jp_3952_:
{
lean_object* v___x_3956_; 
v___x_3956_ = lean_st_ref_get(v___y_3955_);
if (!lean_is_scalar(v_exportedInfo_x3f_3953_))
{
lean_object* v_env_3959_; lean_object* v_val_3960_; uint8_t v___x_3961_; lean_object* v___x_3962_; lean_object* v___x_3963_; 
v_env_3959_ = lean_ctor_get(v___x_3956_, 0);
lean_inc_ref(v_env_3959_);
lean_dec(v___x_3956_);
v_val_3960_ = lean_ctor_get(v_exportedInfo_x3f_3953_, 0);
v___x_3961_ = l_Lean_ConstantKind_ofConstantInfo(v_val_3960_);
v___x_3962_ = lean_box(v___x_3961_);
v___x_3963_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3963_, 0, v___x_3962_);
v___y_3930_ = v___y_3954_;
v___y_3931_ = v_exportedInfo_x3f_3953_;
v___y_3932_ = v___y_3955_;
v___y_3933_ = v_env_3959_;
v___y_3934_ = v___x_3963_;
goto v___jp_3929_;
}
else
{
lean_object* v_env_3957_; lean_object* v___x_3958_; 
v_env_3957_ = lean_ctor_get(v___x_3956_, 0);
lean_inc_ref(v_env_3957_);
lean_dec(v___x_3956_);
v___x_3958_ = lean_box(0);
v___y_3930_ = v___y_3954_;
v___y_3931_ = v_exportedInfo_x3f_3953_;
v___y_3932_ = v___y_3955_;
v___y_3933_ = v_env_3957_;
v___y_3934_ = v___x_3958_;
goto v___jp_3929_;
}
}
v___jp_3964_:
{
lean_object* v___x_3967_; 
lean_inc(v_fst_3924_);
v___x_3967_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3967_, 0, v_fst_3924_);
v_exportedInfo_x3f_3953_ = v___x_3967_;
v___y_3954_ = v___y_3965_;
v___y_3955_ = v___y_3966_;
goto v___jp_3952_;
}
v___jp_3968_:
{
lean_object* v___x_3971_; 
lean_inc(v_fst_3924_);
v___x_3971_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3971_, 0, v_fst_3924_);
v_exportedInfo_x3f_3953_ = v___x_3971_;
v___y_3954_ = v___y_3969_;
v___y_3955_ = v___y_3970_;
goto v___jp_3952_;
}
v___jp_3972_:
{
lean_object* v___x_3975_; uint8_t v___x_3976_; 
lean_inc(v_decl_3849_);
v___x_3975_ = l_Lean_Declaration_getTopLevelNames(v_decl_3849_);
v___x_3976_ = l_List_all___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__2(v___x_3975_);
lean_dec(v___x_3975_);
if (v___x_3976_ == 0)
{
lean_dec(v___x_3853_);
if (!lean_is_scalar(v_exportedInfo_x3f_3855_))
{
lean_object* v___x_3987_; lean_object* v_env_3988_; lean_object* v___x_3989_; lean_object* v___x_3990_; uint8_t v___x_3991_; lean_object* v___x_3992_; 
lean_dec(v_cls_3851_);
v___x_3987_ = lean_st_ref_get(v___y_3974_);
v_env_3988_ = lean_ctor_get(v___x_3987_, 0);
lean_inc_ref(v_env_3988_);
lean_dec(v___x_3987_);
v___x_3989_ = l___private_Lean_OriginalConstKind_0__Lean_privateConstKindsExt;
v___x_3990_ = lean_box(1);
v___x_3991_ = 0;
lean_inc(v_fst_3920_);
v___x_3992_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v___x_3989_, v_env_3988_, v_fst_3920_, v___x_3990_, v___x_3991_);
lean_dec_ref(v_env_3988_);
if (!lean_is_scalar(v___x_3992_))
{
lean_dec_ref_known(v___x_3992_, 1);
lean_dec_ref(v___x_3852_);
v_exportedInfo_x3f_3953_ = v_exportedInfo_x3f_3855_;
v___y_3954_ = v___y_3973_;
v___y_3955_ = v___y_3974_;
goto v___jp_3952_;
}
else
{
lean_object* v___x_3993_; lean_object* v_env_3994_; lean_object* v_nextMacroScope_3995_; lean_object* v_ngen_3996_; lean_object* v_auxDeclNGen_3997_; lean_object* v_traceState_3998_; lean_object* v_recordedDeps_3999_; lean_object* v_messages_4000_; lean_object* v_infoState_4001_; lean_object* v_snapshotTasks_4002_; lean_object* v___x_4004_; uint8_t v_isShared_4005_; uint8_t v_isSharedCheck_4011_; 
v___x_3993_ = lean_st_ref_take(v___y_3974_);
v_env_3994_ = lean_ctor_get(v___x_3993_, 0);
v_nextMacroScope_3995_ = lean_ctor_get(v___x_3993_, 1);
v_ngen_3996_ = lean_ctor_get(v___x_3993_, 2);
v_auxDeclNGen_3997_ = lean_ctor_get(v___x_3993_, 3);
v_traceState_3998_ = lean_ctor_get(v___x_3993_, 4);
v_recordedDeps_3999_ = lean_ctor_get(v___x_3993_, 6);
v_messages_4000_ = lean_ctor_get(v___x_3993_, 7);
v_infoState_4001_ = lean_ctor_get(v___x_3993_, 8);
v_snapshotTasks_4002_ = lean_ctor_get(v___x_3993_, 9);
v_isSharedCheck_4011_ = !lean_is_exclusive(v___x_3993_);
if (v_isSharedCheck_4011_ == 0)
{
lean_object* v_unused_4012_; 
v_unused_4012_ = lean_ctor_get(v___x_3993_, 5);
lean_dec(v_unused_4012_);
v___x_4004_ = v___x_3993_;
v_isShared_4005_ = v_isSharedCheck_4011_;
goto v_resetjp_4003_;
}
else
{
lean_inc(v_snapshotTasks_4002_);
lean_inc(v_infoState_4001_);
lean_inc(v_messages_4000_);
lean_inc(v_recordedDeps_3999_);
lean_inc(v_traceState_3998_);
lean_inc(v_auxDeclNGen_3997_);
lean_inc(v_ngen_3996_);
lean_inc(v_nextMacroScope_3995_);
lean_inc(v_env_3994_);
lean_dec(v___x_3993_);
v___x_4004_ = lean_box(0);
v_isShared_4005_ = v_isSharedCheck_4011_;
goto v_resetjp_4003_;
}
v_resetjp_4003_:
{
lean_object* v___x_4006_; lean_object* v___x_4008_; 
lean_inc(v_snd_3925_);
lean_inc(v_fst_3920_);
v___x_4006_ = l_Lean_MapDeclarationExtension_insert___redArg(v___x_3989_, v_env_3994_, v_fst_3920_, v_snd_3925_, v___x_3976_);
if (v_isShared_4005_ == 0)
{
lean_ctor_set(v___x_4004_, 5, v___x_3852_);
lean_ctor_set(v___x_4004_, 0, v___x_4006_);
v___x_4008_ = v___x_4004_;
goto v_reusejp_4007_;
}
else
{
lean_object* v_reuseFailAlloc_4010_; 
v_reuseFailAlloc_4010_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4010_, 0, v___x_4006_);
lean_ctor_set(v_reuseFailAlloc_4010_, 1, v_nextMacroScope_3995_);
lean_ctor_set(v_reuseFailAlloc_4010_, 2, v_ngen_3996_);
lean_ctor_set(v_reuseFailAlloc_4010_, 3, v_auxDeclNGen_3997_);
lean_ctor_set(v_reuseFailAlloc_4010_, 4, v_traceState_3998_);
lean_ctor_set(v_reuseFailAlloc_4010_, 5, v___x_3852_);
lean_ctor_set(v_reuseFailAlloc_4010_, 6, v_recordedDeps_3999_);
lean_ctor_set(v_reuseFailAlloc_4010_, 7, v_messages_4000_);
lean_ctor_set(v_reuseFailAlloc_4010_, 8, v_infoState_4001_);
lean_ctor_set(v_reuseFailAlloc_4010_, 9, v_snapshotTasks_4002_);
v___x_4008_ = v_reuseFailAlloc_4010_;
goto v_reusejp_4007_;
}
v_reusejp_4007_:
{
lean_object* v___x_4009_; 
v___x_4009_ = lean_st_ref_put(v___y_3974_, v___x_4008_);
v_exportedInfo_x3f_3953_ = v_exportedInfo_x3f_3855_;
v___y_3954_ = v___y_3973_;
v___y_3955_ = v___y_3974_;
goto v___jp_3952_;
}
}
}
}
else
{
lean_object* v_toCold_3977_; lean_object* v_options_3978_; uint8_t v_hasTrace_3979_; 
lean_dec_ref(v___x_3852_);
v_toCold_3977_ = lean_ctor_get(v___y_3973_, 0);
v_options_3978_ = lean_ctor_get(v_toCold_3977_, 2);
v_hasTrace_3979_ = lean_ctor_get_uint8(v_options_3978_, sizeof(void*)*1);
if (v_hasTrace_3979_ == 0)
{
lean_dec(v_cls_3851_);
v___y_3965_ = v___y_3973_;
v___y_3966_ = v___y_3974_;
goto v___jp_3964_;
}
else
{
lean_object* v_inheritedTraceOptions_3980_; lean_object* v___x_3981_; lean_object* v___x_3982_; uint8_t v___x_3983_; 
v_inheritedTraceOptions_3980_ = lean_ctor_get(v_toCold_3977_, 11);
v___x_3981_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0));
lean_inc(v_cls_3851_);
v___x_3982_ = l_Lean_Name_append(v___x_3981_, v_cls_3851_);
v___x_3983_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3980_, v_options_3978_, v___x_3982_);
lean_dec(v___x_3982_);
if (v___x_3983_ == 0)
{
lean_dec(v_cls_3851_);
v___y_3965_ = v___y_3973_;
v___y_3966_ = v___y_3974_;
goto v___jp_3964_;
}
else
{
lean_object* v___x_3984_; lean_object* v___y_3985_; uint8_t v___y_3986_; 
v___x_3984_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_3851_, v___x_3984_, v___y_3973_, v___y_3974_);
v___y_3985_ = _res.v0;
v___y_3986_ = _res.v1;
}
if (v___y_3986_ == 0)
{
lean_dec(v___y_3985_);
v___y_3965_ = v___y_3973_;
v___y_3966_ = v___y_3974_;
goto v___jp_3964_;
}
else
{
lean_del_object(v___x_3927_);
lean_dec(v_snd_3925_);
lean_dec(v_fst_3924_);
lean_dec(v_fst_3920_);
lean_dec(v_decl_3849_);
struct lean_results_1 _res = {v___y_3985_, v___y_3986_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_4013_; lean_object* v___y_4014_; uint8_t v___y_4015_; uint8_t v___x_4016_; 
lean_dec(v_exportedInfo_x3f_3855_);
lean_dec_ref(v___x_3852_);
v___x_4013_ = l_Lean_ResolveName_backward_privateInPublic;
{
struct lean_results_1 _res = l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3___redArg(v___x_4013_, v___y_3973_);
v___y_4014_ = _res.v0;
v___y_4015_ = _res.v1;
}
v___x_4016_ = lean_unbox(v___y_4014_);
lean_dec(v___y_4014_);
if (v___x_4016_ == 0)
{
lean_object* v_toCold_4017_; lean_object* v_options_4018_; uint8_t v_hasTrace_4019_; 
v_toCold_4017_ = lean_ctor_get(v___y_3973_, 0);
v_options_4018_ = lean_ctor_get(v_toCold_4017_, 2);
v_hasTrace_4019_ = lean_ctor_get_uint8(v_options_4018_, sizeof(void*)*1);
if (v_hasTrace_4019_ == 0)
{
lean_dec(v_cls_3851_);
v_exportedInfo_x3f_3953_ = v___x_3853_;
v___y_3954_ = v___y_3973_;
v___y_3955_ = v___y_3974_;
goto v___jp_3952_;
}
else
{
lean_object* v_inheritedTraceOptions_4020_; lean_object* v___x_4021_; lean_object* v___x_4022_; uint8_t v___x_4023_; 
v_inheritedTraceOptions_4020_ = lean_ctor_get(v_toCold_4017_, 11);
v___x_4021_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0));
lean_inc(v_cls_3851_);
v___x_4022_ = l_Lean_Name_append(v___x_4021_, v_cls_3851_);
v___x_4023_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4020_, v_options_4018_, v___x_4022_);
lean_dec(v___x_4022_);
if (v___x_4023_ == 0)
{
lean_dec(v_cls_3851_);
v_exportedInfo_x3f_3953_ = v___x_3853_;
v___y_3954_ = v___y_3973_;
v___y_3955_ = v___y_3974_;
goto v___jp_3952_;
}
else
{
lean_object* v___x_4024_; lean_object* v___y_4025_; uint8_t v___y_4026_; 
v___x_4024_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_3851_, v___x_4024_, v___y_3973_, v___y_3974_);
v___y_4025_ = _res.v0;
v___y_4026_ = _res.v1;
}
if (v___y_4026_ == 0)
{
lean_dec(v___y_4025_);
v_exportedInfo_x3f_3953_ = v___x_3853_;
v___y_3954_ = v___y_3973_;
v___y_3955_ = v___y_3974_;
goto v___jp_3952_;
}
else
{
lean_del_object(v___x_3927_);
lean_dec(v_snd_3925_);
lean_dec(v_fst_3924_);
lean_dec(v_fst_3920_);
lean_dec(v___x_3853_);
lean_dec(v_decl_3849_);
struct lean_results_1 _res = {v___y_4025_, v___y_4026_};
return _res;
}
}
}
}
else
{
lean_object* v_toCold_4027_; lean_object* v_options_4028_; uint8_t v_hasTrace_4029_; 
lean_dec(v___x_3853_);
v_toCold_4027_ = lean_ctor_get(v___y_3973_, 0);
v_options_4028_ = lean_ctor_get(v_toCold_4027_, 2);
v_hasTrace_4029_ = lean_ctor_get_uint8(v_options_4028_, sizeof(void*)*1);
if (v_hasTrace_4029_ == 0)
{
lean_dec(v_cls_3851_);
v___y_3969_ = v___y_3973_;
v___y_3970_ = v___y_3974_;
goto v___jp_3968_;
}
else
{
lean_object* v_inheritedTraceOptions_4030_; lean_object* v___x_4031_; lean_object* v___x_4032_; uint8_t v___x_4033_; 
v_inheritedTraceOptions_4030_ = lean_ctor_get(v_toCold_4027_, 11);
v___x_4031_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0));
lean_inc(v_cls_3851_);
v___x_4032_ = l_Lean_Name_append(v___x_4031_, v_cls_3851_);
v___x_4033_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4030_, v_options_4028_, v___x_4032_);
lean_dec(v___x_4032_);
if (v___x_4033_ == 0)
{
lean_dec(v_cls_3851_);
v___y_3969_ = v___y_3973_;
v___y_3970_ = v___y_3974_;
goto v___jp_3968_;
}
else
{
lean_object* v___x_4034_; lean_object* v___y_4035_; uint8_t v___y_4036_; 
v___x_4034_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_3851_, v___x_4034_, v___y_3973_, v___y_3974_);
v___y_4035_ = _res.v0;
v___y_4036_ = _res.v1;
}
if (v___y_4036_ == 0)
{
lean_dec(v___y_4035_);
v___y_3969_ = v___y_3973_;
v___y_3970_ = v___y_3974_;
goto v___jp_3968_;
}
else
{
lean_del_object(v___x_3927_);
lean_dec(v_snd_3925_);
lean_dec(v_fst_3924_);
lean_dec(v_fst_3920_);
lean_dec(v_decl_3849_);
struct lean_results_1 _res = {v___y_4035_, v___y_4036_};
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
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__14___boxed(lean_object* v_decl_4050_, lean_object* v___x_4051_, lean_object* v_cls_4052_, lean_object* v___x_4053_, lean_object* v___x_4054_, lean_object* v_____x_4055_, lean_object* v_exportedInfo_x3f_4056_, lean_object* v___y_4057_, lean_object* v___y_4058_, lean_object* v___y_4059_){
_start:
{
uint8_t v___x_54073__boxed_4060_; lean_object* v_res_4061_; 
v___x_54073__boxed_4060_ = lean_unbox(v___x_4051_);
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__14(v_decl_4050_, v___x_54073__boxed_4060_, v_cls_4052_, v___x_4053_, v___x_4054_, v_____x_4055_, v_exportedInfo_x3f_4056_, v___y_4057_, v___y_4058_);
v_res_4061_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4061_, 0, _res.v0);
}
lean_dec(v___y_4058_);
lean_dec_ref(v___y_4057_);
return v_res_4061_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__11(lean_object* v___f_4062_, uint8_t v_forceExpose_4063_, lean_object* v___x_4064_, lean_object* v_cls_4065_, lean_object* v_defn_4066_, lean_object* v___y_4067_, lean_object* v___y_4068_){
_start:
{
lean_object* v_exportedInfo_x3f_4071_; lean_object* v___y_4072_; lean_object* v___y_4073_; lean_object* v___y_4083_; lean_object* v___y_4084_; lean_object* v___y_4085_; uint8_t v___y_4086_; lean_object* v___x_4090_; lean_object* v_env_4091_; lean_object* v___x_4092_; 
v___x_4090_ = lean_st_ref_get(v___y_4068_);
v_env_4091_ = lean_ctor_get(v___x_4090_, 0);
lean_inc_ref(v_env_4091_);
lean_dec(v___x_4090_);
v___x_4092_ = lean_st_ref_get(v___y_4068_);
if (v_forceExpose_4063_ == 0)
{
lean_object* v_env_4093_; lean_object* v___x_4094_; uint8_t v_isModule_4095_; 
v_env_4093_ = lean_ctor_get(v___x_4092_, 0);
lean_inc_ref(v_env_4093_);
lean_dec(v___x_4092_);
v___x_4094_ = l_Lean_Environment_header(v_env_4091_);
lean_dec_ref(v_env_4091_);
v_isModule_4095_ = lean_ctor_get_uint8(v___x_4094_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_4094_);
if (v_isModule_4095_ == 0)
{
lean_dec_ref(v_env_4093_);
lean_dec(v_cls_4065_);
v_exportedInfo_x3f_4071_ = v___x_4064_;
v___y_4072_ = v___y_4067_;
v___y_4073_ = v___y_4068_;
goto v___jp_4070_;
}
else
{
uint8_t v_isExporting_4096_; lean_object* v___y_4098_; lean_object* v___y_4099_; 
v_isExporting_4096_ = lean_ctor_get_uint8(v_env_4093_, sizeof(void*)*13);
lean_dec_ref(v_env_4093_);
if (v_isExporting_4096_ == 0)
{
lean_object* v_toCold_4104_; lean_object* v_options_4105_; uint8_t v_hasTrace_4106_; 
lean_dec(v___x_4064_);
v_toCold_4104_ = lean_ctor_get(v___y_4067_, 0);
v_options_4105_ = lean_ctor_get(v_toCold_4104_, 2);
v_hasTrace_4106_ = lean_ctor_get_uint8(v_options_4105_, sizeof(void*)*1);
if (v_hasTrace_4106_ == 0)
{
lean_dec(v_cls_4065_);
v___y_4098_ = v___y_4067_;
v___y_4099_ = v___y_4068_;
goto v___jp_4097_;
}
else
{
lean_object* v_inheritedTraceOptions_4107_; lean_object* v___x_4108_; lean_object* v___x_4109_; uint8_t v___x_4110_; 
v_inheritedTraceOptions_4107_ = lean_ctor_get(v_toCold_4104_, 11);
v___x_4108_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0));
lean_inc(v_cls_4065_);
v___x_4109_ = l_Lean_Name_append(v___x_4108_, v_cls_4065_);
v___x_4110_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4107_, v_options_4105_, v___x_4109_);
lean_dec(v___x_4109_);
if (v___x_4110_ == 0)
{
lean_dec(v_cls_4065_);
v___y_4098_ = v___y_4067_;
v___y_4099_ = v___y_4068_;
goto v___jp_4097_;
}
else
{
lean_object* v_toConstantVal_4111_; lean_object* v_name_4112_; lean_object* v___x_4113_; lean_object* v___x_4114_; lean_object* v___x_4115_; lean_object* v___x_4116_; lean_object* v___x_4117_; lean_object* v___y_4118_; uint8_t v___y_4119_; 
v_toConstantVal_4111_ = lean_ctor_get(v_defn_4066_, 0);
v_name_4112_ = lean_ctor_get(v_toConstantVal_4111_, 0);
v___x_4113_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1);
lean_inc(v_name_4112_);
v___x_4114_ = l_Lean_MessageData_ofName(v_name_4112_);
v___x_4115_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4115_, 0, v___x_4113_);
lean_ctor_set(v___x_4115_, 1, v___x_4114_);
v___x_4116_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3);
v___x_4117_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4117_, 0, v___x_4115_);
lean_ctor_set(v___x_4117_, 1, v___x_4116_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4065_, v___x_4117_, v___y_4067_, v___y_4068_);
v___y_4118_ = _res.v0;
v___y_4119_ = _res.v1;
}
if (v___y_4119_ == 0)
{
lean_dec(v___y_4118_);
v___y_4098_ = v___y_4067_;
v___y_4099_ = v___y_4068_;
goto v___jp_4097_;
}
else
{
lean_dec_ref(v_defn_4066_);
lean_dec_ref(v___f_4062_);
struct lean_results_1 _res = {v___y_4118_, v___y_4119_};
return _res;
}
}
}
}
else
{
lean_dec(v_cls_4065_);
v_exportedInfo_x3f_4071_ = v___x_4064_;
v___y_4072_ = v___y_4067_;
v___y_4073_ = v___y_4068_;
goto v___jp_4070_;
}
v___jp_4097_:
{
lean_object* v_toConstantVal_4100_; uint8_t v_safety_4101_; uint8_t v___x_4102_; uint8_t v___x_4103_; 
v_toConstantVal_4100_ = lean_ctor_get(v_defn_4066_, 0);
v_safety_4101_ = lean_ctor_get_uint8(v_defn_4066_, sizeof(void*)*4);
v___x_4102_ = 1;
v___x_4103_ = l_Lean_instBEqDefinitionSafety_beq(v_safety_4101_, v___x_4102_);
if (v___x_4103_ == 0)
{
lean_inc_ref(v_toConstantVal_4100_);
v___y_4083_ = v___y_4098_;
v___y_4084_ = v___y_4099_;
v___y_4085_ = v_toConstantVal_4100_;
v___y_4086_ = v_isModule_4095_;
goto v___jp_4082_;
}
else
{
lean_inc_ref(v_toConstantVal_4100_);
v___y_4083_ = v___y_4098_;
v___y_4084_ = v___y_4099_;
v___y_4085_ = v_toConstantVal_4100_;
v___y_4086_ = v_isExporting_4096_;
goto v___jp_4082_;
}
}
}
}
else
{
lean_dec(v___x_4092_);
lean_dec_ref(v_env_4091_);
lean_dec(v_cls_4065_);
v_exportedInfo_x3f_4071_ = v___x_4064_;
v___y_4072_ = v___y_4067_;
v___y_4073_ = v___y_4068_;
goto v___jp_4070_;
}
v___jp_4070_:
{
lean_object* v_toConstantVal_4074_; lean_object* v_name_4075_; lean_object* v___x_4076_; uint8_t v___x_4077_; lean_object* v___x_4078_; lean_object* v___x_4079_; lean_object* v___x_4080_; lean_object* v___x_4081_; 
v_toConstantVal_4074_ = lean_ctor_get(v_defn_4066_, 0);
v_name_4075_ = lean_ctor_get(v_toConstantVal_4074_, 0);
lean_inc(v_name_4075_);
v___x_4076_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4076_, 0, v_defn_4066_);
v___x_4077_ = 0;
v___x_4078_ = lean_box(v___x_4077_);
v___x_4079_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4079_, 0, v___x_4076_);
lean_ctor_set(v___x_4079_, 1, v___x_4078_);
v___x_4080_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4080_, 0, v_name_4075_);
lean_ctor_set(v___x_4080_, 1, v___x_4079_);
lean_inc(v___y_4073_);
lean_inc_ref(v___y_4072_);
v___x_4081_ = lean_apply_5(v___f_4062_, v___x_4080_, v_exportedInfo_x3f_4071_, v___y_4072_, v___y_4073_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4081_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4081_);
lean_dec_ref(v___x_4081_);
return _res;
}
v___jp_4082_:
{
lean_object* v___x_4087_; lean_object* v___x_4088_; lean_object* v___x_4089_; 
v___x_4087_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4087_, 0, v___y_4085_);
lean_ctor_set_uint8(v___x_4087_, sizeof(void*)*1, v___y_4086_);
v___x_4088_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4088_, 0, v___x_4087_);
v___x_4089_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4089_, 0, v___x_4088_);
v_exportedInfo_x3f_4071_ = v___x_4089_;
v___y_4072_ = v___y_4083_;
v___y_4073_ = v___y_4084_;
goto v___jp_4070_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__11___boxed(lean_object* v___f_4120_, lean_object* v_forceExpose_4121_, lean_object* v___x_4122_, lean_object* v_cls_4123_, lean_object* v_defn_4124_, lean_object* v___y_4125_, lean_object* v___y_4126_, lean_object* v___y_4127_){
_start:
{
uint8_t v_forceExpose_boxed_4128_; lean_object* v_res_4129_; 
v_forceExpose_boxed_4128_ = lean_unbox(v_forceExpose_4121_);
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__11(v___f_4120_, v_forceExpose_boxed_4128_, v___x_4122_, v_cls_4123_, v_defn_4124_, v___y_4125_, v___y_4126_);
v_res_4129_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4129_, 0, _res.v0);
}
lean_dec(v___y_4126_);
lean_dec_ref(v___y_4125_);
return v_res_4129_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__13(lean_object* v_val_4130_, lean_object* v___f_4131_, lean_object* v_____r_4132_, lean_object* v___y_4133_, lean_object* v___y_4134_){
_start:
{
lean_object* v_toConstantVal_4136_; uint8_t v___x_4137_; lean_object* v___x_4138_; lean_object* v___x_4139_; lean_object* v___x_4140_; lean_object* v___x_4141_; lean_object* v___x_4142_; 
v_toConstantVal_4136_ = lean_ctor_get(v_val_4130_, 0);
v___x_4137_ = 0;
lean_inc_ref(v_toConstantVal_4136_);
v___x_4138_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4138_, 0, v_toConstantVal_4136_);
lean_ctor_set_uint8(v___x_4138_, sizeof(void*)*1, v___x_4137_);
v___x_4139_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4139_, 0, v___x_4138_);
v___x_4140_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4140_, 0, v___x_4139_);
v___x_4141_ = lean_box(0);
lean_inc(v___y_4134_);
lean_inc_ref(v___y_4133_);
v___x_4142_ = lean_apply_5(v___f_4131_, v___x_4141_, v___x_4140_, v___y_4133_, v___y_4134_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4142_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4142_);
lean_dec_ref(v___x_4142_);
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__13___boxed(lean_object* v_val_4143_, lean_object* v___f_4144_, lean_object* v_____r_4145_, lean_object* v___y_4146_, lean_object* v___y_4147_, lean_object* v___y_4148_){
_start:
{
lean_object* v_res_4149_; 
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__13(v_val_4143_, v___f_4144_, v_____r_4145_, v___y_4146_, v___y_4147_);
v_res_4149_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4149_, 0, _res.v0);
}
lean_dec(v___y_4147_);
lean_dec_ref(v___y_4146_);
lean_dec_ref(v_val_4143_);
return v_res_4149_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__1(lean_object* v_x_4150_, lean_object* v_x_4151_){
_start:
{
if (!lean_is_scalar(v_x_4151_))
{
lean_object* v_head_4152_; lean_object* v_tail_4153_; lean_object* v___x_4154_; 
v_head_4152_ = lean_ctor_get(v_x_4151_, 0);
lean_inc(v_head_4152_);
v_tail_4153_ = lean_ctor_get(v_x_4151_, 1);
lean_inc(v_tail_4153_);
lean_dec_ref_known(v_x_4151_, 2);
v___x_4154_ = l___private_Lean_AddDecl_0__Lean_registerNamePrefixes(v_x_4150_, v_head_4152_);
v_x_4150_ = v___x_4154_;
v_x_4151_ = v_tail_4153_;
goto _start;
}
else
{
return v_x_4150_;
}
}
}
static lean_object* _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0(void){
_start:
{
lean_object* v_cls_4156_; lean_object* v___x_4157_; lean_object* v___x_4158_; 
v_cls_4156_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_initFn___closed__1_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2_));
v___x_4157_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0));
v___x_4158_ = l_Lean_Name_append(v___x_4157_, v_cls_4156_);
return v___x_4158_;
}
}
static lean_object* _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__2(void){
_start:
{
lean_object* v___x_4160_; lean_object* v___x_4161_; 
v___x_4160_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__1));
v___x_4161_ = l_Lean_stringToMessageData(v___x_4160_);
return v___x_4161_;
}
}
static lean_object* _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__4(void){
_start:
{
lean_object* v___x_4163_; lean_object* v___x_4164_; 
v___x_4163_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__3));
v___x_4164_ = l_Lean_stringToMessageData(v___x_4163_);
return v___x_4164_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_AddDecl_0__Lean_addDeclCore(lean_object* v_decl_4165_, uint8_t v_forceExpose_4166_, lean_object* v_a_4167_, lean_object* v_a_4168_){
_start:
{
lean_object* v___y_4171_; lean_object* v___y_4172_; lean_object* v_a_4173_; lean_object* v___y_4178_; lean_object* v___y_4179_; lean_object* v_a_4180_; lean_object* v_toCold_4184_; lean_object* v_options_4185_; lean_object* v_inheritedTraceOptions_4186_; uint8_t v_hasTrace_4187_; uint8_t v___y_4189_; lean_object* v___y_4190_; lean_object* v___y_4191_; lean_object* v___y_4192_; lean_object* v___y_4193_; lean_object* v___y_4194_; lean_object* v___y_4195_; lean_object* v___y_4196_; lean_object* v___y_4197_; lean_object* v___y_4198_; lean_object* v___y_4199_; lean_object* v___y_4200_; lean_object* v___y_4242_; lean_object* v___y_4243_; uint8_t v___y_4244_; lean_object* v___y_4245_; lean_object* v___y_4246_; lean_object* v___y_4247_; lean_object* v___y_4248_; lean_object* v___y_4249_; lean_object* v___y_4265_; lean_object* v___y_4266_; uint8_t v___y_4267_; lean_object* v_exportedInfo_x3f_4268_; lean_object* v___y_4269_; lean_object* v___y_4270_; lean_object* v___y_4280_; lean_object* v___y_4281_; uint8_t v___y_4282_; lean_object* v___y_4283_; lean_object* v___y_4284_; lean_object* v___y_4287_; lean_object* v___y_4288_; uint8_t v___y_4289_; lean_object* v___y_4290_; lean_object* v___y_4291_; lean_object* v_cls_4293_; lean_object* v___y_4295_; lean_object* v_options_4296_; lean_object* v_inheritedTraceOptions_4297_; lean_object* v___y_4298_; 
v_toCold_4184_ = lean_ctor_get(v_a_4167_, 0);
v_options_4185_ = lean_ctor_get(v_toCold_4184_, 2);
v_inheritedTraceOptions_4186_ = lean_ctor_get(v_toCold_4184_, 11);
v_hasTrace_4187_ = lean_ctor_get_uint8(v_options_4185_, sizeof(void*)*1);
v_cls_4293_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_initFn___closed__1_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2_));
if (v_hasTrace_4187_ == 0)
{
lean_object* v___x_4308_; lean_object* v_env_4309_; lean_object* v_nextMacroScope_4310_; lean_object* v_ngen_4311_; lean_object* v_auxDeclNGen_4312_; lean_object* v_traceState_4313_; lean_object* v_recordedDeps_4314_; lean_object* v_messages_4315_; lean_object* v_infoState_4316_; lean_object* v_snapshotTasks_4317_; lean_object* v___x_4319_; uint8_t v_isShared_4320_; uint8_t v_isSharedCheck_4526_; 
v___x_4308_ = lean_st_ref_take(v_a_4168_);
v_env_4309_ = lean_ctor_get(v___x_4308_, 0);
v_nextMacroScope_4310_ = lean_ctor_get(v___x_4308_, 1);
v_ngen_4311_ = lean_ctor_get(v___x_4308_, 2);
v_auxDeclNGen_4312_ = lean_ctor_get(v___x_4308_, 3);
v_traceState_4313_ = lean_ctor_get(v___x_4308_, 4);
v_recordedDeps_4314_ = lean_ctor_get(v___x_4308_, 6);
v_messages_4315_ = lean_ctor_get(v___x_4308_, 7);
v_infoState_4316_ = lean_ctor_get(v___x_4308_, 8);
v_snapshotTasks_4317_ = lean_ctor_get(v___x_4308_, 9);
v_isSharedCheck_4526_ = !lean_is_exclusive(v___x_4308_);
if (v_isSharedCheck_4526_ == 0)
{
lean_object* v_unused_4527_; 
v_unused_4527_ = lean_ctor_get(v___x_4308_, 5);
lean_dec(v_unused_4527_);
v___x_4319_ = v___x_4308_;
v_isShared_4320_ = v_isSharedCheck_4526_;
goto v_resetjp_4318_;
}
else
{
lean_inc(v_snapshotTasks_4317_);
lean_inc(v_infoState_4316_);
lean_inc(v_messages_4315_);
lean_inc(v_recordedDeps_4314_);
lean_inc(v_traceState_4313_);
lean_inc(v_auxDeclNGen_4312_);
lean_inc(v_ngen_4311_);
lean_inc(v_nextMacroScope_4310_);
lean_inc(v_env_4309_);
lean_dec(v___x_4308_);
v___x_4319_ = lean_box(0);
v_isShared_4320_ = v_isSharedCheck_4526_;
goto v_resetjp_4318_;
}
v_resetjp_4318_:
{
lean_object* v___x_4321_; lean_object* v___x_4322_; lean_object* v___x_4323_; lean_object* v___x_4325_; 
lean_inc(v_decl_4165_);
v___x_4321_ = l_Lean_Declaration_getNames(v_decl_4165_);
v___x_4322_ = l_List_foldl___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__1(v_env_4309_, v___x_4321_);
v___x_4323_ = lean_obj_once(&l_Lean_snapshotEnvLinterOptions___closed__2, &l_Lean_snapshotEnvLinterOptions___closed__2_once, _init_l_Lean_snapshotEnvLinterOptions___closed__2);
if (v_isShared_4320_ == 0)
{
lean_ctor_set(v___x_4319_, 5, v___x_4323_);
lean_ctor_set(v___x_4319_, 0, v___x_4322_);
v___x_4325_ = v___x_4319_;
goto v_reusejp_4324_;
}
else
{
lean_object* v_reuseFailAlloc_4525_; 
v_reuseFailAlloc_4525_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4525_, 0, v___x_4322_);
lean_ctor_set(v_reuseFailAlloc_4525_, 1, v_nextMacroScope_4310_);
lean_ctor_set(v_reuseFailAlloc_4525_, 2, v_ngen_4311_);
lean_ctor_set(v_reuseFailAlloc_4525_, 3, v_auxDeclNGen_4312_);
lean_ctor_set(v_reuseFailAlloc_4525_, 4, v_traceState_4313_);
lean_ctor_set(v_reuseFailAlloc_4525_, 5, v___x_4323_);
lean_ctor_set(v_reuseFailAlloc_4525_, 6, v_recordedDeps_4314_);
lean_ctor_set(v_reuseFailAlloc_4525_, 7, v_messages_4315_);
lean_ctor_set(v_reuseFailAlloc_4525_, 8, v_infoState_4316_);
lean_ctor_set(v_reuseFailAlloc_4525_, 9, v_snapshotTasks_4317_);
v___x_4325_ = v_reuseFailAlloc_4525_;
goto v_reusejp_4324_;
}
v_reusejp_4324_:
{
lean_object* v___x_4326_; lean_object* v___x_4327_; lean_object* v___y_4329_; lean_object* v___y_4330_; lean_object* v___y_4331_; uint8_t v___y_4332_; lean_object* v___y_4333_; lean_object* v___y_4334_; lean_object* v_fst_4396_; lean_object* v_fst_4397_; uint8_t v_snd_4398_; lean_object* v_exportedInfo_x3f_4399_; lean_object* v___y_4400_; lean_object* v___y_4401_; lean_object* v___y_4412_; lean_object* v_exportedInfo_x3f_4413_; lean_object* v___y_4414_; lean_object* v___y_4415_; lean_object* v___y_4421_; lean_object* v___y_4422_; lean_object* v___y_4423_; lean_object* v___y_4424_; uint8_t v___y_4425_; lean_object* v___y_4430_; lean_object* v_toConstantVal_4431_; uint8_t v_safety_4432_; uint8_t v___y_4433_; lean_object* v___y_4434_; lean_object* v___y_4435_; lean_object* v___y_4439_; uint8_t v___y_4440_; lean_object* v___y_4441_; lean_object* v___y_4442_; lean_object* v_defn_4446_; lean_object* v___y_4447_; lean_object* v___y_4448_; 
v___x_4326_ = lean_st_ref_put(v_a_4168_, v___x_4325_);
v___x_4327_ = lean_box(0);
switch(lean_obj_tag(v_decl_4165_))
{
case 2:
{
lean_object* v_val_4472_; lean_object* v_exportedInfo_x3f_4474_; lean_object* v___y_4475_; lean_object* v___y_4476_; lean_object* v___x_4481_; 
v_val_4472_ = lean_ctor_get(v_decl_4165_, 0);
v___x_4481_ = lean_st_ref_get(v_a_4168_);
if (v_forceExpose_4166_ == 0)
{
lean_object* v_env_4482_; lean_object* v___x_4483_; uint8_t v_isModule_4484_; 
v_env_4482_ = lean_ctor_get(v___x_4481_, 0);
lean_inc_ref(v_env_4482_);
lean_dec(v___x_4481_);
v___x_4483_ = l_Lean_Environment_header(v_env_4482_);
lean_dec_ref(v_env_4482_);
v_isModule_4484_ = lean_ctor_get_uint8(v___x_4483_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_4483_);
if (v_isModule_4484_ == 0)
{
v_exportedInfo_x3f_4474_ = v___x_4327_;
v___y_4475_ = v_a_4167_;
v___y_4476_ = v_a_4168_;
goto v___jp_4473_;
}
else
{
lean_object* v_toConstantVal_4485_; lean_object* v___x_4486_; lean_object* v___x_4487_; lean_object* v___x_4488_; 
v_toConstantVal_4485_ = lean_ctor_get(v_val_4472_, 0);
lean_inc_ref(v_toConstantVal_4485_);
v___x_4486_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4486_, 0, v_toConstantVal_4485_);
lean_ctor_set_uint8(v___x_4486_, sizeof(void*)*1, v_hasTrace_4187_);
v___x_4487_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4487_, 0, v___x_4486_);
v___x_4488_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4488_, 0, v___x_4487_);
v_exportedInfo_x3f_4474_ = v___x_4488_;
v___y_4475_ = v_a_4167_;
v___y_4476_ = v_a_4168_;
goto v___jp_4473_;
}
}
else
{
lean_dec(v___x_4481_);
v_exportedInfo_x3f_4474_ = v___x_4327_;
v___y_4475_ = v_a_4167_;
v___y_4476_ = v_a_4168_;
goto v___jp_4473_;
}
v___jp_4473_:
{
lean_object* v_toConstantVal_4477_; lean_object* v_name_4478_; lean_object* v___x_4479_; uint8_t v___x_4480_; 
v_toConstantVal_4477_ = lean_ctor_get(v_val_4472_, 0);
v_name_4478_ = lean_ctor_get(v_toConstantVal_4477_, 0);
lean_inc_ref(v_val_4472_);
v___x_4479_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_4479_, 0, v_val_4472_);
v___x_4480_ = 1;
lean_inc(v_name_4478_);
v_fst_4396_ = v_name_4478_;
v_fst_4397_ = v___x_4479_;
v_snd_4398_ = v___x_4480_;
v_exportedInfo_x3f_4399_ = v_exportedInfo_x3f_4474_;
v___y_4400_ = v___y_4475_;
v___y_4401_ = v___y_4476_;
goto v___jp_4395_;
}
}
case 1:
{
lean_object* v_val_4489_; 
v_val_4489_ = lean_ctor_get(v_decl_4165_, 0);
lean_inc_ref(v_val_4489_);
v_defn_4446_ = v_val_4489_;
v___y_4447_ = v_a_4167_;
v___y_4448_ = v_a_4168_;
goto v___jp_4445_;
}
case 5:
{
lean_object* v_defns_4490_; 
v_defns_4490_ = lean_ctor_get(v_decl_4165_, 0);
if (lean_obj_tag(v_defns_4490_) == 1)
{
lean_object* v_tail_4491_; 
v_tail_4491_ = lean_ctor_get(v_defns_4490_, 1);
if (lean_obj_tag(v_tail_4491_) == 0)
{
lean_object* v_head_4492_; 
v_head_4492_ = lean_ctor_get(v_defns_4490_, 0);
lean_inc(v_head_4492_);
v_defn_4446_ = v_head_4492_;
v___y_4447_ = v_a_4167_;
v___y_4448_ = v_a_4168_;
goto v___jp_4445_;
}
else
{
return l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_4165_, v_a_4167_, v_a_4168_);
}
}
else
{
return l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_4165_, v_a_4167_, v_a_4168_);
}
}
case 3:
{
lean_object* v_val_4497_; lean_object* v_exportedInfo_x3f_4499_; lean_object* v___y_4500_; lean_object* v___y_4501_; lean_object* v___x_4506_; lean_object* v_env_4507_; lean_object* v___x_4508_; 
v_val_4497_ = lean_ctor_get(v_decl_4165_, 0);
v___x_4506_ = lean_st_ref_get(v_a_4168_);
v_env_4507_ = lean_ctor_get(v___x_4506_, 0);
lean_inc_ref(v_env_4507_);
lean_dec(v___x_4506_);
v___x_4508_ = lean_st_ref_get(v_a_4168_);
if (v_forceExpose_4166_ == 0)
{
lean_object* v_env_4509_; lean_object* v___x_4510_; uint8_t v_isModule_4511_; 
v_env_4509_ = lean_ctor_get(v___x_4508_, 0);
lean_inc_ref(v_env_4509_);
lean_dec(v___x_4508_);
v___x_4510_ = l_Lean_Environment_header(v_env_4507_);
lean_dec_ref(v_env_4507_);
v_isModule_4511_ = lean_ctor_get_uint8(v___x_4510_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_4510_);
if (v_isModule_4511_ == 0)
{
lean_dec_ref(v_env_4509_);
v_exportedInfo_x3f_4499_ = v___x_4327_;
v___y_4500_ = v_a_4167_;
v___y_4501_ = v_a_4168_;
goto v___jp_4498_;
}
else
{
uint8_t v_isExporting_4512_; 
v_isExporting_4512_ = lean_ctor_get_uint8(v_env_4509_, sizeof(void*)*13);
lean_dec_ref(v_env_4509_);
if (v_isExporting_4512_ == 0)
{
lean_object* v_toConstantVal_4513_; uint8_t v_isUnsafe_4514_; lean_object* v___x_4515_; lean_object* v___x_4516_; lean_object* v___x_4517_; 
v_toConstantVal_4513_ = lean_ctor_get(v_val_4497_, 0);
v_isUnsafe_4514_ = lean_ctor_get_uint8(v_val_4497_, sizeof(void*)*3);
lean_inc_ref(v_toConstantVal_4513_);
v___x_4515_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4515_, 0, v_toConstantVal_4513_);
lean_ctor_set_uint8(v___x_4515_, sizeof(void*)*1, v_isUnsafe_4514_);
v___x_4516_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4516_, 0, v___x_4515_);
v___x_4517_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4517_, 0, v___x_4516_);
v_exportedInfo_x3f_4499_ = v___x_4517_;
v___y_4500_ = v_a_4167_;
v___y_4501_ = v_a_4168_;
goto v___jp_4498_;
}
else
{
v_exportedInfo_x3f_4499_ = v___x_4327_;
v___y_4500_ = v_a_4167_;
v___y_4501_ = v_a_4168_;
goto v___jp_4498_;
}
}
}
else
{
lean_dec(v___x_4508_);
lean_dec_ref(v_env_4507_);
v_exportedInfo_x3f_4499_ = v___x_4327_;
v___y_4500_ = v_a_4167_;
v___y_4501_ = v_a_4168_;
goto v___jp_4498_;
}
v___jp_4498_:
{
lean_object* v_toConstantVal_4502_; lean_object* v_name_4503_; lean_object* v___x_4504_; uint8_t v___x_4505_; 
v_toConstantVal_4502_ = lean_ctor_get(v_val_4497_, 0);
v_name_4503_ = lean_ctor_get(v_toConstantVal_4502_, 0);
lean_inc_ref(v_val_4497_);
v___x_4504_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4504_, 0, v_val_4497_);
v___x_4505_ = 3;
lean_inc(v_name_4503_);
v_fst_4396_ = v_name_4503_;
v_fst_4397_ = v___x_4504_;
v_snd_4398_ = v___x_4505_;
v_exportedInfo_x3f_4399_ = v_exportedInfo_x3f_4499_;
v___y_4400_ = v___y_4500_;
v___y_4401_ = v___y_4501_;
goto v___jp_4395_;
}
}
case 0:
{
lean_object* v_val_4518_; lean_object* v_toConstantVal_4519_; lean_object* v_name_4520_; lean_object* v___x_4521_; uint8_t v___x_4522_; 
v_val_4518_ = lean_ctor_get(v_decl_4165_, 0);
v_toConstantVal_4519_ = lean_ctor_get(v_val_4518_, 0);
v_name_4520_ = lean_ctor_get(v_toConstantVal_4519_, 0);
lean_inc_ref(v_val_4518_);
v___x_4521_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4521_, 0, v_val_4518_);
v___x_4522_ = 2;
lean_inc(v_name_4520_);
v_fst_4396_ = v_name_4520_;
v_fst_4397_ = v___x_4521_;
v_snd_4398_ = v___x_4522_;
v_exportedInfo_x3f_4399_ = v___x_4327_;
v___y_4400_ = v_a_4167_;
v___y_4401_ = v_a_4168_;
goto v___jp_4395_;
}
default: 
{
return l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_4165_, v_a_4167_, v_a_4168_);
}
}
v___jp_4328_:
{
lean_object* v___x_4335_; uint8_t v___x_4336_; 
lean_inc(v_decl_4165_);
v___x_4335_ = l_Lean_Declaration_getTopLevelNames(v_decl_4165_);
v___x_4336_ = l_List_all___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__2(v___x_4335_);
lean_dec(v___x_4335_);
if (v___x_4336_ == 0)
{
if (!lean_is_scalar(v___y_4329_))
{
lean_object* v___x_4346_; lean_object* v_env_4347_; lean_object* v___x_4348_; lean_object* v___x_4349_; uint8_t v___x_4350_; lean_object* v___x_4351_; 
v___x_4346_ = lean_st_ref_get(v___y_4334_);
v_env_4347_ = lean_ctor_get(v___x_4346_, 0);
lean_inc_ref(v_env_4347_);
lean_dec(v___x_4346_);
v___x_4348_ = l___private_Lean_OriginalConstKind_0__Lean_privateConstKindsExt;
v___x_4349_ = lean_box(1);
v___x_4350_ = 0;
lean_inc(v___y_4331_);
v___x_4351_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v___x_4348_, v_env_4347_, v___y_4331_, v___x_4349_, v___x_4350_);
lean_dec_ref(v_env_4347_);
if (!lean_is_scalar(v___x_4351_))
{
lean_dec_ref_known(v___x_4351_, 1);
v___y_4265_ = v___y_4330_;
v___y_4266_ = v___y_4331_;
v___y_4267_ = v___y_4332_;
v_exportedInfo_x3f_4268_ = v___y_4329_;
v___y_4269_ = v___y_4333_;
v___y_4270_ = v___y_4334_;
goto v___jp_4264_;
}
else
{
lean_object* v___x_4352_; lean_object* v_env_4353_; lean_object* v_nextMacroScope_4354_; lean_object* v_ngen_4355_; lean_object* v_auxDeclNGen_4356_; lean_object* v_traceState_4357_; lean_object* v_recordedDeps_4358_; lean_object* v_messages_4359_; lean_object* v_infoState_4360_; lean_object* v_snapshotTasks_4361_; lean_object* v___x_4363_; uint8_t v_isShared_4364_; uint8_t v_isSharedCheck_4371_; 
v___x_4352_ = lean_st_ref_take(v___y_4334_);
v_env_4353_ = lean_ctor_get(v___x_4352_, 0);
v_nextMacroScope_4354_ = lean_ctor_get(v___x_4352_, 1);
v_ngen_4355_ = lean_ctor_get(v___x_4352_, 2);
v_auxDeclNGen_4356_ = lean_ctor_get(v___x_4352_, 3);
v_traceState_4357_ = lean_ctor_get(v___x_4352_, 4);
v_recordedDeps_4358_ = lean_ctor_get(v___x_4352_, 6);
v_messages_4359_ = lean_ctor_get(v___x_4352_, 7);
v_infoState_4360_ = lean_ctor_get(v___x_4352_, 8);
v_snapshotTasks_4361_ = lean_ctor_get(v___x_4352_, 9);
v_isSharedCheck_4371_ = !lean_is_exclusive(v___x_4352_);
if (v_isSharedCheck_4371_ == 0)
{
lean_object* v_unused_4372_; 
v_unused_4372_ = lean_ctor_get(v___x_4352_, 5);
lean_dec(v_unused_4372_);
v___x_4363_ = v___x_4352_;
v_isShared_4364_ = v_isSharedCheck_4371_;
goto v_resetjp_4362_;
}
else
{
lean_inc(v_snapshotTasks_4361_);
lean_inc(v_infoState_4360_);
lean_inc(v_messages_4359_);
lean_inc(v_recordedDeps_4358_);
lean_inc(v_traceState_4357_);
lean_inc(v_auxDeclNGen_4356_);
lean_inc(v_ngen_4355_);
lean_inc(v_nextMacroScope_4354_);
lean_inc(v_env_4353_);
lean_dec(v___x_4352_);
v___x_4363_ = lean_box(0);
v_isShared_4364_ = v_isSharedCheck_4371_;
goto v_resetjp_4362_;
}
v_resetjp_4362_:
{
lean_object* v___x_4365_; lean_object* v___x_4366_; lean_object* v___x_4368_; 
v___x_4365_ = lean_box(v___y_4332_);
lean_inc(v___y_4331_);
v___x_4366_ = l_Lean_MapDeclarationExtension_insert___redArg(v___x_4348_, v_env_4353_, v___y_4331_, v___x_4365_, v___x_4336_);
if (v_isShared_4364_ == 0)
{
lean_ctor_set(v___x_4363_, 5, v___x_4323_);
lean_ctor_set(v___x_4363_, 0, v___x_4366_);
v___x_4368_ = v___x_4363_;
goto v_reusejp_4367_;
}
else
{
lean_object* v_reuseFailAlloc_4370_; 
v_reuseFailAlloc_4370_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4370_, 0, v___x_4366_);
lean_ctor_set(v_reuseFailAlloc_4370_, 1, v_nextMacroScope_4354_);
lean_ctor_set(v_reuseFailAlloc_4370_, 2, v_ngen_4355_);
lean_ctor_set(v_reuseFailAlloc_4370_, 3, v_auxDeclNGen_4356_);
lean_ctor_set(v_reuseFailAlloc_4370_, 4, v_traceState_4357_);
lean_ctor_set(v_reuseFailAlloc_4370_, 5, v___x_4323_);
lean_ctor_set(v_reuseFailAlloc_4370_, 6, v_recordedDeps_4358_);
lean_ctor_set(v_reuseFailAlloc_4370_, 7, v_messages_4359_);
lean_ctor_set(v_reuseFailAlloc_4370_, 8, v_infoState_4360_);
lean_ctor_set(v_reuseFailAlloc_4370_, 9, v_snapshotTasks_4361_);
v___x_4368_ = v_reuseFailAlloc_4370_;
goto v_reusejp_4367_;
}
v_reusejp_4367_:
{
lean_object* v___x_4369_; 
v___x_4369_ = lean_st_ref_put(v___y_4334_, v___x_4368_);
v___y_4265_ = v___y_4330_;
v___y_4266_ = v___y_4331_;
v___y_4267_ = v___y_4332_;
v_exportedInfo_x3f_4268_ = v___y_4329_;
v___y_4269_ = v___y_4333_;
v___y_4270_ = v___y_4334_;
goto v___jp_4264_;
}
}
}
}
else
{
lean_object* v_toCold_4337_; lean_object* v_options_4338_; uint8_t v_hasTrace_4339_; 
v_toCold_4337_ = lean_ctor_get(v___y_4333_, 0);
v_options_4338_ = lean_ctor_get(v_toCold_4337_, 2);
v_hasTrace_4339_ = lean_ctor_get_uint8(v_options_4338_, sizeof(void*)*1);
if (v_hasTrace_4339_ == 0)
{
v___y_4287_ = v___y_4330_;
v___y_4288_ = v___y_4331_;
v___y_4289_ = v___y_4332_;
v___y_4290_ = v___y_4333_;
v___y_4291_ = v___y_4334_;
goto v___jp_4286_;
}
else
{
lean_object* v_inheritedTraceOptions_4340_; lean_object* v___x_4341_; uint8_t v___x_4342_; 
v_inheritedTraceOptions_4340_ = lean_ctor_get(v_toCold_4337_, 11);
v___x_4341_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0, &l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0);
v___x_4342_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4340_, v_options_4338_, v___x_4341_);
if (v___x_4342_ == 0)
{
v___y_4287_ = v___y_4330_;
v___y_4288_ = v___y_4331_;
v___y_4289_ = v___y_4332_;
v___y_4290_ = v___y_4333_;
v___y_4291_ = v___y_4334_;
goto v___jp_4286_;
}
else
{
lean_object* v___x_4343_; lean_object* v___y_4344_; uint8_t v___y_4345_; 
v___x_4343_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4293_, v___x_4343_, v___y_4333_, v___y_4334_);
v___y_4344_ = _res.v0;
v___y_4345_ = _res.v1;
}
if (v___y_4345_ == 0)
{
lean_dec(v___y_4344_);
v___y_4287_ = v___y_4330_;
v___y_4288_ = v___y_4331_;
v___y_4289_ = v___y_4332_;
v___y_4290_ = v___y_4333_;
v___y_4291_ = v___y_4334_;
goto v___jp_4286_;
}
else
{
lean_dec(v___y_4331_);
lean_dec_ref(v___y_4330_);
lean_dec(v_decl_4165_);
struct lean_results_1 _res = {v___y_4344_, v___y_4345_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_4373_; lean_object* v___y_4374_; uint8_t v___y_4375_; uint8_t v___x_4376_; 
lean_dec(v___y_4329_);
v___x_4373_ = l_Lean_ResolveName_backward_privateInPublic;
{
struct lean_results_1 _res = l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3___redArg(v___x_4373_, v___y_4333_);
v___y_4374_ = _res.v0;
v___y_4375_ = _res.v1;
}
v___x_4376_ = lean_unbox(v___y_4374_);
lean_dec(v___y_4374_);
if (v___x_4376_ == 0)
{
lean_object* v_toCold_4377_; lean_object* v_options_4378_; uint8_t v_hasTrace_4379_; 
v_toCold_4377_ = lean_ctor_get(v___y_4333_, 0);
v_options_4378_ = lean_ctor_get(v_toCold_4377_, 2);
v_hasTrace_4379_ = lean_ctor_get_uint8(v_options_4378_, sizeof(void*)*1);
if (v_hasTrace_4379_ == 0)
{
v___y_4265_ = v___y_4330_;
v___y_4266_ = v___y_4331_;
v___y_4267_ = v___y_4332_;
v_exportedInfo_x3f_4268_ = v___x_4327_;
v___y_4269_ = v___y_4333_;
v___y_4270_ = v___y_4334_;
goto v___jp_4264_;
}
else
{
lean_object* v_inheritedTraceOptions_4380_; lean_object* v___x_4381_; uint8_t v___x_4382_; 
v_inheritedTraceOptions_4380_ = lean_ctor_get(v_toCold_4377_, 11);
v___x_4381_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0, &l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0);
v___x_4382_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4380_, v_options_4378_, v___x_4381_);
if (v___x_4382_ == 0)
{
v___y_4265_ = v___y_4330_;
v___y_4266_ = v___y_4331_;
v___y_4267_ = v___y_4332_;
v_exportedInfo_x3f_4268_ = v___x_4327_;
v___y_4269_ = v___y_4333_;
v___y_4270_ = v___y_4334_;
goto v___jp_4264_;
}
else
{
lean_object* v___x_4383_; lean_object* v___y_4384_; uint8_t v___y_4385_; 
v___x_4383_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4293_, v___x_4383_, v___y_4333_, v___y_4334_);
v___y_4384_ = _res.v0;
v___y_4385_ = _res.v1;
}
if (v___y_4385_ == 0)
{
lean_dec(v___y_4384_);
v___y_4265_ = v___y_4330_;
v___y_4266_ = v___y_4331_;
v___y_4267_ = v___y_4332_;
v_exportedInfo_x3f_4268_ = v___x_4327_;
v___y_4269_ = v___y_4333_;
v___y_4270_ = v___y_4334_;
goto v___jp_4264_;
}
else
{
lean_dec(v___y_4331_);
lean_dec_ref(v___y_4330_);
lean_dec(v_decl_4165_);
struct lean_results_1 _res = {v___y_4384_, v___y_4385_};
return _res;
}
}
}
}
else
{
lean_object* v_toCold_4386_; lean_object* v_options_4387_; uint8_t v_hasTrace_4388_; 
v_toCold_4386_ = lean_ctor_get(v___y_4333_, 0);
v_options_4387_ = lean_ctor_get(v_toCold_4386_, 2);
v_hasTrace_4388_ = lean_ctor_get_uint8(v_options_4387_, sizeof(void*)*1);
if (v_hasTrace_4388_ == 0)
{
v___y_4280_ = v___y_4330_;
v___y_4281_ = v___y_4331_;
v___y_4282_ = v___y_4332_;
v___y_4283_ = v___y_4333_;
v___y_4284_ = v___y_4334_;
goto v___jp_4279_;
}
else
{
lean_object* v_inheritedTraceOptions_4389_; lean_object* v___x_4390_; uint8_t v___x_4391_; 
v_inheritedTraceOptions_4389_ = lean_ctor_get(v_toCold_4386_, 11);
v___x_4390_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0, &l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0);
v___x_4391_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4389_, v_options_4387_, v___x_4390_);
if (v___x_4391_ == 0)
{
v___y_4280_ = v___y_4330_;
v___y_4281_ = v___y_4331_;
v___y_4282_ = v___y_4332_;
v___y_4283_ = v___y_4333_;
v___y_4284_ = v___y_4334_;
goto v___jp_4279_;
}
else
{
lean_object* v___x_4392_; lean_object* v___y_4393_; uint8_t v___y_4394_; 
v___x_4392_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4293_, v___x_4392_, v___y_4333_, v___y_4334_);
v___y_4393_ = _res.v0;
v___y_4394_ = _res.v1;
}
if (v___y_4394_ == 0)
{
lean_dec(v___y_4393_);
v___y_4280_ = v___y_4330_;
v___y_4281_ = v___y_4331_;
v___y_4282_ = v___y_4332_;
v___y_4283_ = v___y_4333_;
v___y_4284_ = v___y_4334_;
goto v___jp_4279_;
}
else
{
lean_dec(v___y_4331_);
lean_dec_ref(v___y_4330_);
lean_dec(v_decl_4165_);
struct lean_results_1 _res = {v___y_4393_, v___y_4394_};
return _res;
}
}
}
}
}
}
v___jp_4395_:
{
lean_object* v___x_4402_; lean_object* v_env_4403_; uint8_t v___x_4404_; 
v___x_4402_ = lean_st_ref_get(v___y_4401_);
v_env_4403_ = lean_ctor_get(v___x_4402_, 0);
lean_inc_ref(v_env_4403_);
lean_dec(v___x_4402_);
v___x_4404_ = l_Lean_Environment_containsOnBranch(v_env_4403_, v_fst_4396_);
lean_dec_ref(v_env_4403_);
if (v___x_4404_ == 0)
{
v___y_4329_ = v_exportedInfo_x3f_4399_;
v___y_4330_ = v_fst_4397_;
v___y_4331_ = v_fst_4396_;
v___y_4332_ = v_snd_4398_;
v___y_4333_ = v___y_4400_;
v___y_4334_ = v___y_4401_;
goto v___jp_4328_;
}
else
{
lean_object* v___x_4405_; lean_object* v_env_4406_; lean_object* v___x_4407_; lean_object* v___x_4408_; 
lean_dec(v_exportedInfo_x3f_4399_);
lean_dec_ref(v_fst_4397_);
lean_dec(v_decl_4165_);
v___x_4405_ = lean_st_ref_get(v___y_4401_);
v_env_4406_ = lean_ctor_get(v___x_4405_, 0);
lean_inc_ref(v_env_4406_);
lean_dec(v___x_4405_);
v___x_4407_ = lean_elab_environment_to_kernel_env(v_env_4406_);
lean_dec_ref(v_env_4406_);
v___x_4408_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4408_, 0, v___x_4407_);
lean_ctor_set(v___x_4408_, 1, v_fst_4396_);
return l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0___redArg(v___x_4408_, v___y_4400_, v___y_4401_);
}
}
v___jp_4411_:
{
lean_object* v_toConstantVal_4416_; lean_object* v_name_4417_; lean_object* v___x_4418_; uint8_t v___x_4419_; 
v_toConstantVal_4416_ = lean_ctor_get(v___y_4412_, 0);
v_name_4417_ = lean_ctor_get(v_toConstantVal_4416_, 0);
lean_inc(v_name_4417_);
v___x_4418_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4418_, 0, v___y_4412_);
v___x_4419_ = 0;
v_fst_4396_ = v_name_4417_;
v_fst_4397_ = v___x_4418_;
v_snd_4398_ = v___x_4419_;
v_exportedInfo_x3f_4399_ = v_exportedInfo_x3f_4413_;
v___y_4400_ = v___y_4414_;
v___y_4401_ = v___y_4415_;
goto v___jp_4395_;
}
v___jp_4420_:
{
lean_object* v___x_4426_; lean_object* v___x_4427_; lean_object* v___x_4428_; 
v___x_4426_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4426_, 0, v___y_4422_);
lean_ctor_set_uint8(v___x_4426_, sizeof(void*)*1, v___y_4425_);
v___x_4427_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4427_, 0, v___x_4426_);
v___x_4428_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4428_, 0, v___x_4427_);
v___y_4412_ = v___y_4421_;
v_exportedInfo_x3f_4413_ = v___x_4428_;
v___y_4414_ = v___y_4423_;
v___y_4415_ = v___y_4424_;
goto v___jp_4411_;
}
v___jp_4429_:
{
uint8_t v___x_4436_; uint8_t v___x_4437_; 
v___x_4436_ = 1;
v___x_4437_ = l_Lean_instBEqDefinitionSafety_beq(v_safety_4432_, v___x_4436_);
if (v___x_4437_ == 0)
{
v___y_4421_ = v___y_4430_;
v___y_4422_ = v_toConstantVal_4431_;
v___y_4423_ = v___y_4434_;
v___y_4424_ = v___y_4435_;
v___y_4425_ = v___y_4433_;
goto v___jp_4420_;
}
else
{
v___y_4421_ = v___y_4430_;
v___y_4422_ = v_toConstantVal_4431_;
v___y_4423_ = v___y_4434_;
v___y_4424_ = v___y_4435_;
v___y_4425_ = v_hasTrace_4187_;
goto v___jp_4420_;
}
}
v___jp_4438_:
{
lean_object* v_toConstantVal_4443_; uint8_t v_safety_4444_; 
v_toConstantVal_4443_ = lean_ctor_get(v___y_4439_, 0);
lean_inc_ref(v_toConstantVal_4443_);
v_safety_4444_ = lean_ctor_get_uint8(v___y_4439_, sizeof(void*)*4);
v___y_4430_ = v___y_4439_;
v_toConstantVal_4431_ = v_toConstantVal_4443_;
v_safety_4432_ = v_safety_4444_;
v___y_4433_ = v___y_4440_;
v___y_4434_ = v___y_4441_;
v___y_4435_ = v___y_4442_;
goto v___jp_4429_;
}
v___jp_4445_:
{
lean_object* v___x_4449_; lean_object* v_env_4450_; lean_object* v___x_4451_; 
v___x_4449_ = lean_st_ref_get(v___y_4448_);
v_env_4450_ = lean_ctor_get(v___x_4449_, 0);
lean_inc_ref(v_env_4450_);
lean_dec(v___x_4449_);
v___x_4451_ = lean_st_ref_get(v___y_4448_);
if (v_forceExpose_4166_ == 0)
{
lean_object* v_env_4452_; lean_object* v___x_4453_; uint8_t v_isModule_4454_; 
v_env_4452_ = lean_ctor_get(v___x_4451_, 0);
lean_inc_ref(v_env_4452_);
lean_dec(v___x_4451_);
v___x_4453_ = l_Lean_Environment_header(v_env_4450_);
lean_dec_ref(v_env_4450_);
v_isModule_4454_ = lean_ctor_get_uint8(v___x_4453_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_4453_);
if (v_isModule_4454_ == 0)
{
lean_dec_ref(v_env_4452_);
v___y_4412_ = v_defn_4446_;
v_exportedInfo_x3f_4413_ = v___x_4327_;
v___y_4414_ = v___y_4447_;
v___y_4415_ = v___y_4448_;
goto v___jp_4411_;
}
else
{
uint8_t v_isExporting_4455_; 
v_isExporting_4455_ = lean_ctor_get_uint8(v_env_4452_, sizeof(void*)*13);
lean_dec_ref(v_env_4452_);
if (v_isExporting_4455_ == 0)
{
lean_object* v_toCold_4456_; lean_object* v_options_4457_; uint8_t v_hasTrace_4458_; 
v_toCold_4456_ = lean_ctor_get(v___y_4447_, 0);
v_options_4457_ = lean_ctor_get(v_toCold_4456_, 2);
v_hasTrace_4458_ = lean_ctor_get_uint8(v_options_4457_, sizeof(void*)*1);
if (v_hasTrace_4458_ == 0)
{
v___y_4439_ = v_defn_4446_;
v___y_4440_ = v_isModule_4454_;
v___y_4441_ = v___y_4447_;
v___y_4442_ = v___y_4448_;
goto v___jp_4438_;
}
else
{
lean_object* v_inheritedTraceOptions_4459_; lean_object* v___x_4460_; uint8_t v___x_4461_; 
v_inheritedTraceOptions_4459_ = lean_ctor_get(v_toCold_4456_, 11);
v___x_4460_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0, &l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0);
v___x_4461_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4459_, v_options_4457_, v___x_4460_);
if (v___x_4461_ == 0)
{
v___y_4439_ = v_defn_4446_;
v___y_4440_ = v_isModule_4454_;
v___y_4441_ = v___y_4447_;
v___y_4442_ = v___y_4448_;
goto v___jp_4438_;
}
else
{
lean_object* v_toConstantVal_4462_; uint8_t v_safety_4463_; lean_object* v_name_4464_; lean_object* v___x_4465_; lean_object* v___x_4466_; lean_object* v___x_4467_; lean_object* v___x_4468_; lean_object* v___x_4469_; lean_object* v___y_4470_; uint8_t v___y_4471_; 
v_toConstantVal_4462_ = lean_ctor_get(v_defn_4446_, 0);
lean_inc_ref(v_toConstantVal_4462_);
v_safety_4463_ = lean_ctor_get_uint8(v_defn_4446_, sizeof(void*)*4);
v_name_4464_ = lean_ctor_get(v_toConstantVal_4462_, 0);
v___x_4465_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1);
lean_inc(v_name_4464_);
v___x_4466_ = l_Lean_MessageData_ofName(v_name_4464_);
v___x_4467_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4467_, 0, v___x_4465_);
lean_ctor_set(v___x_4467_, 1, v___x_4466_);
v___x_4468_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3);
v___x_4469_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4469_, 0, v___x_4467_);
lean_ctor_set(v___x_4469_, 1, v___x_4468_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4293_, v___x_4469_, v___y_4447_, v___y_4448_);
v___y_4470_ = _res.v0;
v___y_4471_ = _res.v1;
}
if (v___y_4471_ == 0)
{
lean_dec(v___y_4470_);
v___y_4430_ = v_defn_4446_;
v_toConstantVal_4431_ = v_toConstantVal_4462_;
v_safety_4432_ = v_safety_4463_;
v___y_4433_ = v_isModule_4454_;
v___y_4434_ = v___y_4447_;
v___y_4435_ = v___y_4448_;
goto v___jp_4429_;
}
else
{
lean_dec_ref(v_toConstantVal_4462_);
lean_dec_ref(v_defn_4446_);
lean_dec(v_decl_4165_);
struct lean_results_1 _res = {v___y_4470_, v___y_4471_};
return _res;
}
}
}
}
else
{
v___y_4412_ = v_defn_4446_;
v_exportedInfo_x3f_4413_ = v___x_4327_;
v___y_4414_ = v___y_4447_;
v___y_4415_ = v___y_4448_;
goto v___jp_4411_;
}
}
}
else
{
lean_dec(v___x_4451_);
lean_dec_ref(v_env_4450_);
v___y_4412_ = v_defn_4446_;
v_exportedInfo_x3f_4413_ = v___x_4327_;
v___y_4414_ = v___y_4447_;
v___y_4415_ = v___y_4448_;
goto v___jp_4411_;
}
}
}
}
}
else
{
lean_object* v___f_4528_; lean_object* v___x_4529_; lean_object* v___x_4530_; uint8_t v___x_4531_; lean_object* v___y_4533_; lean_object* v___y_4534_; lean_object* v_a_4535_; lean_object* v___y_4549_; lean_object* v___y_4550_; lean_object* v_a_4551_; lean_object* v___y_4554_; lean_object* v___y_4555_; lean_object* v___y_4556_; lean_object* v___y_4567_; lean_object* v___y_4568_; lean_object* v___y_4569_; lean_object* v___y_4570_; lean_object* v___y_4574_; lean_object* v___y_4575_; lean_object* v___y_4576_; lean_object* v___y_4577_; lean_object* v___y_4581_; lean_object* v___y_4582_; lean_object* v_a_4583_; lean_object* v___y_4594_; lean_object* v___y_4595_; lean_object* v_a_4596_; lean_object* v___y_4599_; lean_object* v___y_4600_; lean_object* v___y_4601_; lean_object* v___y_4612_; lean_object* v___y_4613_; lean_object* v___y_4614_; lean_object* v___y_4615_; lean_object* v___y_4619_; lean_object* v___y_4620_; lean_object* v___y_4621_; lean_object* v___y_4622_; 
lean_inc(v_decl_4165_);
v___f_4528_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__3___boxed), 5, 1);
lean_closure_set(v___f_4528_, 0, v_decl_4165_);
v___x_4529_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___closed__0));
v___x_4530_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0, &l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0);
v___x_4531_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4186_, v_options_4185_, v___x_4530_);
if (v___x_4531_ == 0)
{
lean_object* v___x_4797_; uint8_t v___x_4798_; lean_object* v___y_4800_; lean_object* v___y_4801_; lean_object* v___y_4802_; lean_object* v___y_4803_; lean_object* v___y_4804_; lean_object* v___y_4805_; lean_object* v___y_4806_; lean_object* v___y_4807_; lean_object* v___y_4808_; lean_object* v___y_4809_; lean_object* v___y_4810_; lean_object* v___y_4852_; uint8_t v___y_4853_; lean_object* v___y_4854_; lean_object* v___y_4855_; lean_object* v___y_4856_; lean_object* v___y_4857_; lean_object* v___y_4858_; lean_object* v___y_4859_; uint8_t v___y_4874_; lean_object* v___y_4875_; lean_object* v___y_4876_; lean_object* v_exportedInfo_x3f_4877_; lean_object* v___y_4878_; lean_object* v___y_4879_; uint8_t v___y_4889_; lean_object* v___y_4890_; lean_object* v___y_4891_; lean_object* v___y_4892_; lean_object* v___y_4893_; uint8_t v___y_4896_; lean_object* v___y_4897_; lean_object* v___y_4898_; lean_object* v___y_4899_; lean_object* v___y_4900_; 
v___x_4797_ = l_Lean_trace_profiler;
v___x_4798_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v_options_4185_, v___x_4797_);
if (v___x_4798_ == 0)
{
lean_object* v___x_4902_; lean_object* v_env_4903_; lean_object* v_nextMacroScope_4904_; lean_object* v_ngen_4905_; lean_object* v_auxDeclNGen_4906_; lean_object* v_traceState_4907_; lean_object* v_recordedDeps_4908_; lean_object* v_messages_4909_; lean_object* v_infoState_4910_; lean_object* v_snapshotTasks_4911_; lean_object* v___x_4913_; uint8_t v_isShared_4914_; uint8_t v_isSharedCheck_5134_; 
lean_dec_ref(v___f_4528_);
v___x_4902_ = lean_st_ref_take(v_a_4168_);
v_env_4903_ = lean_ctor_get(v___x_4902_, 0);
v_nextMacroScope_4904_ = lean_ctor_get(v___x_4902_, 1);
v_ngen_4905_ = lean_ctor_get(v___x_4902_, 2);
v_auxDeclNGen_4906_ = lean_ctor_get(v___x_4902_, 3);
v_traceState_4907_ = lean_ctor_get(v___x_4902_, 4);
v_recordedDeps_4908_ = lean_ctor_get(v___x_4902_, 6);
v_messages_4909_ = lean_ctor_get(v___x_4902_, 7);
v_infoState_4910_ = lean_ctor_get(v___x_4902_, 8);
v_snapshotTasks_4911_ = lean_ctor_get(v___x_4902_, 9);
v_isSharedCheck_5134_ = !lean_is_exclusive(v___x_4902_);
if (v_isSharedCheck_5134_ == 0)
{
lean_object* v_unused_5135_; 
v_unused_5135_ = lean_ctor_get(v___x_4902_, 5);
lean_dec(v_unused_5135_);
v___x_4913_ = v___x_4902_;
v_isShared_4914_ = v_isSharedCheck_5134_;
goto v_resetjp_4912_;
}
else
{
lean_inc(v_snapshotTasks_4911_);
lean_inc(v_infoState_4910_);
lean_inc(v_messages_4909_);
lean_inc(v_recordedDeps_4908_);
lean_inc(v_traceState_4907_);
lean_inc(v_auxDeclNGen_4906_);
lean_inc(v_ngen_4905_);
lean_inc(v_nextMacroScope_4904_);
lean_inc(v_env_4903_);
lean_dec(v___x_4902_);
v___x_4913_ = lean_box(0);
v_isShared_4914_ = v_isSharedCheck_5134_;
goto v_resetjp_4912_;
}
v_resetjp_4912_:
{
lean_object* v___x_4915_; lean_object* v___x_4916_; lean_object* v___x_4917_; lean_object* v___x_4919_; 
lean_inc(v_decl_4165_);
v___x_4915_ = l_Lean_Declaration_getNames(v_decl_4165_);
v___x_4916_ = l_List_foldl___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__1(v_env_4903_, v___x_4915_);
v___x_4917_ = lean_obj_once(&l_Lean_snapshotEnvLinterOptions___closed__2, &l_Lean_snapshotEnvLinterOptions___closed__2_once, _init_l_Lean_snapshotEnvLinterOptions___closed__2);
if (v_isShared_4914_ == 0)
{
lean_ctor_set(v___x_4913_, 5, v___x_4917_);
lean_ctor_set(v___x_4913_, 0, v___x_4916_);
v___x_4919_ = v___x_4913_;
goto v_reusejp_4918_;
}
else
{
lean_object* v_reuseFailAlloc_5133_; 
v_reuseFailAlloc_5133_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_5133_, 0, v___x_4916_);
lean_ctor_set(v_reuseFailAlloc_5133_, 1, v_nextMacroScope_4904_);
lean_ctor_set(v_reuseFailAlloc_5133_, 2, v_ngen_4905_);
lean_ctor_set(v_reuseFailAlloc_5133_, 3, v_auxDeclNGen_4906_);
lean_ctor_set(v_reuseFailAlloc_5133_, 4, v_traceState_4907_);
lean_ctor_set(v_reuseFailAlloc_5133_, 5, v___x_4917_);
lean_ctor_set(v_reuseFailAlloc_5133_, 6, v_recordedDeps_4908_);
lean_ctor_set(v_reuseFailAlloc_5133_, 7, v_messages_4909_);
lean_ctor_set(v_reuseFailAlloc_5133_, 8, v_infoState_4910_);
lean_ctor_set(v_reuseFailAlloc_5133_, 9, v_snapshotTasks_4911_);
v___x_4919_ = v_reuseFailAlloc_5133_;
goto v_reusejp_4918_;
}
v_reusejp_4918_:
{
lean_object* v___x_4920_; lean_object* v___x_4921_; uint8_t v___y_4923_; lean_object* v___y_4924_; lean_object* v___y_4925_; lean_object* v___y_4926_; lean_object* v___y_4927_; lean_object* v___y_4928_; lean_object* v_fst_4987_; lean_object* v_fst_4988_; uint8_t v_snd_4989_; lean_object* v_exportedInfo_x3f_4990_; lean_object* v___y_4991_; lean_object* v___y_4992_; lean_object* v___y_5003_; lean_object* v_exportedInfo_x3f_5004_; lean_object* v___y_5005_; lean_object* v___y_5006_; lean_object* v___y_5012_; lean_object* v___y_5013_; lean_object* v___y_5014_; lean_object* v___y_5015_; uint8_t v___y_5016_; uint8_t v___y_5021_; lean_object* v___y_5022_; lean_object* v_toConstantVal_5023_; uint8_t v_safety_5024_; lean_object* v___y_5025_; lean_object* v___y_5026_; uint8_t v___y_5030_; lean_object* v___y_5031_; lean_object* v___y_5032_; lean_object* v___y_5033_; lean_object* v_defn_5037_; lean_object* v___y_5038_; lean_object* v___y_5039_; 
v___x_4920_ = lean_st_ref_put(v_a_4168_, v___x_4919_);
v___x_4921_ = lean_box(0);
switch(lean_obj_tag(v_decl_4165_))
{
case 2:
{
lean_object* v_val_5062_; lean_object* v_exportedInfo_x3f_5064_; lean_object* v___y_5065_; lean_object* v___y_5066_; lean_object* v___y_5072_; lean_object* v___y_5073_; lean_object* v___x_5078_; 
v_val_5062_ = lean_ctor_get(v_decl_4165_, 0);
v___x_5078_ = lean_st_ref_get(v_a_4168_);
if (v_forceExpose_4166_ == 0)
{
lean_object* v_env_5079_; lean_object* v___x_5080_; uint8_t v_isModule_5081_; 
v_env_5079_ = lean_ctor_get(v___x_5078_, 0);
lean_inc_ref(v_env_5079_);
lean_dec(v___x_5078_);
v___x_5080_ = l_Lean_Environment_header(v_env_5079_);
lean_dec_ref(v_env_5079_);
v_isModule_5081_ = lean_ctor_get_uint8(v___x_5080_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_5080_);
if (v_isModule_5081_ == 0)
{
v_exportedInfo_x3f_5064_ = v___x_4921_;
v___y_5065_ = v_a_4167_;
v___y_5066_ = v_a_4168_;
goto v___jp_5063_;
}
else
{
if (v___x_4531_ == 0)
{
v___y_5072_ = v_a_4167_;
v___y_5073_ = v_a_4168_;
goto v___jp_5071_;
}
else
{
lean_object* v_toConstantVal_5082_; lean_object* v_name_5083_; lean_object* v___x_5084_; lean_object* v___x_5085_; lean_object* v___x_5086_; lean_object* v___x_5087_; lean_object* v___x_5088_; lean_object* v___y_5089_; uint8_t v___y_5090_; 
v_toConstantVal_5082_ = lean_ctor_get(v_val_5062_, 0);
v_name_5083_ = lean_ctor_get(v_toConstantVal_5082_, 0);
v___x_5084_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__2, &l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__2_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__2);
lean_inc(v_name_5083_);
v___x_5085_ = l_Lean_MessageData_ofName(v_name_5083_);
v___x_5086_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5086_, 0, v___x_5084_);
lean_ctor_set(v___x_5086_, 1, v___x_5085_);
v___x_5087_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3);
v___x_5088_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5088_, 0, v___x_5086_);
lean_ctor_set(v___x_5088_, 1, v___x_5087_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4293_, v___x_5088_, v_a_4167_, v_a_4168_);
v___y_5089_ = _res.v0;
v___y_5090_ = _res.v1;
}
if (v___y_5090_ == 0)
{
lean_dec(v___y_5089_);
v___y_5072_ = v_a_4167_;
v___y_5073_ = v_a_4168_;
goto v___jp_5071_;
}
else
{
lean_dec_ref_known(v_decl_4165_, 1);
struct lean_results_1 _res = {v___y_5089_, v___y_5090_};
return _res;
}
}
}
}
else
{
lean_dec(v___x_5078_);
v_exportedInfo_x3f_5064_ = v___x_4921_;
v___y_5065_ = v_a_4167_;
v___y_5066_ = v_a_4168_;
goto v___jp_5063_;
}
v___jp_5063_:
{
lean_object* v_toConstantVal_5067_; lean_object* v_name_5068_; lean_object* v___x_5069_; uint8_t v___x_5070_; 
v_toConstantVal_5067_ = lean_ctor_get(v_val_5062_, 0);
v_name_5068_ = lean_ctor_get(v_toConstantVal_5067_, 0);
lean_inc_ref(v_val_5062_);
v___x_5069_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_5069_, 0, v_val_5062_);
v___x_5070_ = 1;
lean_inc(v_name_5068_);
v_fst_4987_ = v_name_5068_;
v_fst_4988_ = v___x_5069_;
v_snd_4989_ = v___x_5070_;
v_exportedInfo_x3f_4990_ = v_exportedInfo_x3f_5064_;
v___y_4991_ = v___y_5065_;
v___y_4992_ = v___y_5066_;
goto v___jp_4986_;
}
v___jp_5071_:
{
lean_object* v_toConstantVal_5074_; lean_object* v___x_5075_; lean_object* v___x_5076_; lean_object* v___x_5077_; 
v_toConstantVal_5074_ = lean_ctor_get(v_val_5062_, 0);
lean_inc_ref(v_toConstantVal_5074_);
v___x_5075_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5075_, 0, v_toConstantVal_5074_);
lean_ctor_set_uint8(v___x_5075_, sizeof(void*)*1, v___x_4798_);
v___x_5076_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5076_, 0, v___x_5075_);
v___x_5077_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5077_, 0, v___x_5076_);
v_exportedInfo_x3f_5064_ = v___x_5077_;
v___y_5065_ = v___y_5072_;
v___y_5066_ = v___y_5073_;
goto v___jp_5063_;
}
}
case 1:
{
lean_object* v_val_5091_; 
v_val_5091_ = lean_ctor_get(v_decl_4165_, 0);
lean_inc_ref(v_val_5091_);
v_defn_5037_ = v_val_5091_;
v___y_5038_ = v_a_4167_;
v___y_5039_ = v_a_4168_;
goto v___jp_5036_;
}
case 5:
{
lean_object* v_defns_5092_; 
v_defns_5092_ = lean_ctor_get(v_decl_4165_, 0);
if (lean_obj_tag(v_defns_5092_) == 1)
{
lean_object* v_tail_5093_; 
v_tail_5093_ = lean_ctor_get(v_defns_5092_, 1);
if (lean_obj_tag(v_tail_5093_) == 0)
{
lean_object* v_head_5094_; 
v_head_5094_ = lean_ctor_get(v_defns_5092_, 0);
lean_inc(v_head_5094_);
v_defn_5037_ = v_head_5094_;
v___y_5038_ = v_a_4167_;
v___y_5039_ = v_a_4168_;
goto v___jp_5036_;
}
else
{
v___y_4295_ = v_a_4167_;
v_options_4296_ = v_options_4185_;
v_inheritedTraceOptions_4297_ = v_inheritedTraceOptions_4186_;
v___y_4298_ = v_a_4168_;
goto v___jp_4294_;
}
}
else
{
v___y_4295_ = v_a_4167_;
v_options_4296_ = v_options_4185_;
v_inheritedTraceOptions_4297_ = v_inheritedTraceOptions_4186_;
v___y_4298_ = v_a_4168_;
goto v___jp_4294_;
}
}
case 3:
{
lean_object* v_val_5095_; lean_object* v_exportedInfo_x3f_5097_; lean_object* v___y_5098_; lean_object* v___y_5099_; lean_object* v___y_5105_; lean_object* v___y_5106_; lean_object* v___x_5112_; lean_object* v_env_5113_; lean_object* v___x_5114_; 
v_val_5095_ = lean_ctor_get(v_decl_4165_, 0);
v___x_5112_ = lean_st_ref_get(v_a_4168_);
v_env_5113_ = lean_ctor_get(v___x_5112_, 0);
lean_inc_ref(v_env_5113_);
lean_dec(v___x_5112_);
v___x_5114_ = lean_st_ref_get(v_a_4168_);
if (v_forceExpose_4166_ == 0)
{
lean_object* v_env_5115_; lean_object* v___x_5116_; uint8_t v_isModule_5117_; 
v_env_5115_ = lean_ctor_get(v___x_5114_, 0);
lean_inc_ref(v_env_5115_);
lean_dec(v___x_5114_);
v___x_5116_ = l_Lean_Environment_header(v_env_5113_);
lean_dec_ref(v_env_5113_);
v_isModule_5117_ = lean_ctor_get_uint8(v___x_5116_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_5116_);
if (v_isModule_5117_ == 0)
{
lean_dec_ref(v_env_5115_);
v_exportedInfo_x3f_5097_ = v___x_4921_;
v___y_5098_ = v_a_4167_;
v___y_5099_ = v_a_4168_;
goto v___jp_5096_;
}
else
{
uint8_t v_isExporting_5118_; 
v_isExporting_5118_ = lean_ctor_get_uint8(v_env_5115_, sizeof(void*)*13);
lean_dec_ref(v_env_5115_);
if (v_isExporting_5118_ == 0)
{
if (v___x_4531_ == 0)
{
v___y_5105_ = v_a_4167_;
v___y_5106_ = v_a_4168_;
goto v___jp_5104_;
}
else
{
lean_object* v_toConstantVal_5119_; lean_object* v_name_5120_; lean_object* v___x_5121_; lean_object* v___x_5122_; lean_object* v___x_5123_; lean_object* v___x_5124_; lean_object* v___x_5125_; lean_object* v___y_5126_; uint8_t v___y_5127_; 
v_toConstantVal_5119_ = lean_ctor_get(v_val_5095_, 0);
v_name_5120_ = lean_ctor_get(v_toConstantVal_5119_, 0);
v___x_5121_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__4, &l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__4_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__4);
lean_inc(v_name_5120_);
v___x_5122_ = l_Lean_MessageData_ofName(v_name_5120_);
v___x_5123_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5123_, 0, v___x_5121_);
lean_ctor_set(v___x_5123_, 1, v___x_5122_);
v___x_5124_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3);
v___x_5125_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5125_, 0, v___x_5123_);
lean_ctor_set(v___x_5125_, 1, v___x_5124_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4293_, v___x_5125_, v_a_4167_, v_a_4168_);
v___y_5126_ = _res.v0;
v___y_5127_ = _res.v1;
}
if (v___y_5127_ == 0)
{
lean_dec(v___y_5126_);
v___y_5105_ = v_a_4167_;
v___y_5106_ = v_a_4168_;
goto v___jp_5104_;
}
else
{
lean_dec_ref_known(v_decl_4165_, 1);
struct lean_results_1 _res = {v___y_5126_, v___y_5127_};
return _res;
}
}
}
else
{
v_exportedInfo_x3f_5097_ = v___x_4921_;
v___y_5098_ = v_a_4167_;
v___y_5099_ = v_a_4168_;
goto v___jp_5096_;
}
}
}
else
{
lean_dec(v___x_5114_);
lean_dec_ref(v_env_5113_);
v_exportedInfo_x3f_5097_ = v___x_4921_;
v___y_5098_ = v_a_4167_;
v___y_5099_ = v_a_4168_;
goto v___jp_5096_;
}
v___jp_5096_:
{
lean_object* v_toConstantVal_5100_; lean_object* v_name_5101_; lean_object* v___x_5102_; uint8_t v___x_5103_; 
v_toConstantVal_5100_ = lean_ctor_get(v_val_5095_, 0);
v_name_5101_ = lean_ctor_get(v_toConstantVal_5100_, 0);
lean_inc_ref(v_val_5095_);
v___x_5102_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_5102_, 0, v_val_5095_);
v___x_5103_ = 3;
lean_inc(v_name_5101_);
v_fst_4987_ = v_name_5101_;
v_fst_4988_ = v___x_5102_;
v_snd_4989_ = v___x_5103_;
v_exportedInfo_x3f_4990_ = v_exportedInfo_x3f_5097_;
v___y_4991_ = v___y_5098_;
v___y_4992_ = v___y_5099_;
goto v___jp_4986_;
}
v___jp_5104_:
{
lean_object* v_toConstantVal_5107_; uint8_t v_isUnsafe_5108_; lean_object* v___x_5109_; lean_object* v___x_5110_; lean_object* v___x_5111_; 
v_toConstantVal_5107_ = lean_ctor_get(v_val_5095_, 0);
v_isUnsafe_5108_ = lean_ctor_get_uint8(v_val_5095_, sizeof(void*)*3);
lean_inc_ref(v_toConstantVal_5107_);
v___x_5109_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5109_, 0, v_toConstantVal_5107_);
lean_ctor_set_uint8(v___x_5109_, sizeof(void*)*1, v_isUnsafe_5108_);
v___x_5110_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5110_, 0, v___x_5109_);
v___x_5111_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5111_, 0, v___x_5110_);
v_exportedInfo_x3f_5097_ = v___x_5111_;
v___y_5098_ = v___y_5105_;
v___y_5099_ = v___y_5106_;
goto v___jp_5096_;
}
}
case 0:
{
lean_object* v_val_5128_; lean_object* v_toConstantVal_5129_; lean_object* v_name_5130_; lean_object* v___x_5131_; uint8_t v___x_5132_; 
v_val_5128_ = lean_ctor_get(v_decl_4165_, 0);
v_toConstantVal_5129_ = lean_ctor_get(v_val_5128_, 0);
v_name_5130_ = lean_ctor_get(v_toConstantVal_5129_, 0);
lean_inc_ref(v_val_5128_);
v___x_5131_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5131_, 0, v_val_5128_);
v___x_5132_ = 2;
lean_inc(v_name_5130_);
v_fst_4987_ = v_name_5130_;
v_fst_4988_ = v___x_5131_;
v_snd_4989_ = v___x_5132_;
v_exportedInfo_x3f_4990_ = v___x_4921_;
v___y_4991_ = v_a_4167_;
v___y_4992_ = v_a_4168_;
goto v___jp_4986_;
}
default: 
{
v___y_4295_ = v_a_4167_;
v_options_4296_ = v_options_4185_;
v_inheritedTraceOptions_4297_ = v_inheritedTraceOptions_4186_;
v___y_4298_ = v_a_4168_;
goto v___jp_4294_;
}
}
v___jp_4922_:
{
lean_object* v___x_4929_; uint8_t v___x_4930_; 
lean_inc(v_decl_4165_);
v___x_4929_ = l_Lean_Declaration_getTopLevelNames(v_decl_4165_);
v___x_4930_ = l_List_all___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__2(v___x_4929_);
lean_dec(v___x_4929_);
if (v___x_4930_ == 0)
{
if (!lean_is_scalar(v___y_4925_))
{
lean_object* v___x_4939_; lean_object* v_env_4940_; lean_object* v___x_4941_; lean_object* v___x_4942_; uint8_t v___x_4943_; lean_object* v___x_4944_; 
v___x_4939_ = lean_st_ref_get(v___y_4928_);
v_env_4940_ = lean_ctor_get(v___x_4939_, 0);
lean_inc_ref(v_env_4940_);
lean_dec(v___x_4939_);
v___x_4941_ = l___private_Lean_OriginalConstKind_0__Lean_privateConstKindsExt;
v___x_4942_ = lean_box(1);
v___x_4943_ = 0;
lean_inc(v___y_4926_);
v___x_4944_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v___x_4941_, v_env_4940_, v___y_4926_, v___x_4942_, v___x_4943_);
lean_dec_ref(v_env_4940_);
if (!lean_is_scalar(v___x_4944_))
{
lean_dec_ref_known(v___x_4944_, 1);
v___y_4874_ = v___y_4923_;
v___y_4875_ = v___y_4924_;
v___y_4876_ = v___y_4926_;
v_exportedInfo_x3f_4877_ = v___y_4925_;
v___y_4878_ = v___y_4927_;
v___y_4879_ = v___y_4928_;
goto v___jp_4873_;
}
else
{
lean_object* v___x_4945_; lean_object* v_env_4946_; lean_object* v_nextMacroScope_4947_; lean_object* v_ngen_4948_; lean_object* v_auxDeclNGen_4949_; lean_object* v_traceState_4950_; lean_object* v_recordedDeps_4951_; lean_object* v_messages_4952_; lean_object* v_infoState_4953_; lean_object* v_snapshotTasks_4954_; lean_object* v___x_4956_; uint8_t v_isShared_4957_; uint8_t v_isSharedCheck_4964_; 
v___x_4945_ = lean_st_ref_take(v___y_4928_);
v_env_4946_ = lean_ctor_get(v___x_4945_, 0);
v_nextMacroScope_4947_ = lean_ctor_get(v___x_4945_, 1);
v_ngen_4948_ = lean_ctor_get(v___x_4945_, 2);
v_auxDeclNGen_4949_ = lean_ctor_get(v___x_4945_, 3);
v_traceState_4950_ = lean_ctor_get(v___x_4945_, 4);
v_recordedDeps_4951_ = lean_ctor_get(v___x_4945_, 6);
v_messages_4952_ = lean_ctor_get(v___x_4945_, 7);
v_infoState_4953_ = lean_ctor_get(v___x_4945_, 8);
v_snapshotTasks_4954_ = lean_ctor_get(v___x_4945_, 9);
v_isSharedCheck_4964_ = !lean_is_exclusive(v___x_4945_);
if (v_isSharedCheck_4964_ == 0)
{
lean_object* v_unused_4965_; 
v_unused_4965_ = lean_ctor_get(v___x_4945_, 5);
lean_dec(v_unused_4965_);
v___x_4956_ = v___x_4945_;
v_isShared_4957_ = v_isSharedCheck_4964_;
goto v_resetjp_4955_;
}
else
{
lean_inc(v_snapshotTasks_4954_);
lean_inc(v_infoState_4953_);
lean_inc(v_messages_4952_);
lean_inc(v_recordedDeps_4951_);
lean_inc(v_traceState_4950_);
lean_inc(v_auxDeclNGen_4949_);
lean_inc(v_ngen_4948_);
lean_inc(v_nextMacroScope_4947_);
lean_inc(v_env_4946_);
lean_dec(v___x_4945_);
v___x_4956_ = lean_box(0);
v_isShared_4957_ = v_isSharedCheck_4964_;
goto v_resetjp_4955_;
}
v_resetjp_4955_:
{
lean_object* v___x_4958_; lean_object* v___x_4959_; lean_object* v___x_4961_; 
v___x_4958_ = lean_box(v___y_4923_);
lean_inc(v___y_4926_);
v___x_4959_ = l_Lean_MapDeclarationExtension_insert___redArg(v___x_4941_, v_env_4946_, v___y_4926_, v___x_4958_, v___x_4930_);
if (v_isShared_4957_ == 0)
{
lean_ctor_set(v___x_4956_, 5, v___x_4917_);
lean_ctor_set(v___x_4956_, 0, v___x_4959_);
v___x_4961_ = v___x_4956_;
goto v_reusejp_4960_;
}
else
{
lean_object* v_reuseFailAlloc_4963_; 
v_reuseFailAlloc_4963_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4963_, 0, v___x_4959_);
lean_ctor_set(v_reuseFailAlloc_4963_, 1, v_nextMacroScope_4947_);
lean_ctor_set(v_reuseFailAlloc_4963_, 2, v_ngen_4948_);
lean_ctor_set(v_reuseFailAlloc_4963_, 3, v_auxDeclNGen_4949_);
lean_ctor_set(v_reuseFailAlloc_4963_, 4, v_traceState_4950_);
lean_ctor_set(v_reuseFailAlloc_4963_, 5, v___x_4917_);
lean_ctor_set(v_reuseFailAlloc_4963_, 6, v_recordedDeps_4951_);
lean_ctor_set(v_reuseFailAlloc_4963_, 7, v_messages_4952_);
lean_ctor_set(v_reuseFailAlloc_4963_, 8, v_infoState_4953_);
lean_ctor_set(v_reuseFailAlloc_4963_, 9, v_snapshotTasks_4954_);
v___x_4961_ = v_reuseFailAlloc_4963_;
goto v_reusejp_4960_;
}
v_reusejp_4960_:
{
lean_object* v___x_4962_; 
v___x_4962_ = lean_st_ref_put(v___y_4928_, v___x_4961_);
v___y_4874_ = v___y_4923_;
v___y_4875_ = v___y_4924_;
v___y_4876_ = v___y_4926_;
v_exportedInfo_x3f_4877_ = v___y_4925_;
v___y_4878_ = v___y_4927_;
v___y_4879_ = v___y_4928_;
goto v___jp_4873_;
}
}
}
}
else
{
lean_object* v_toCold_4931_; lean_object* v_options_4932_; uint8_t v_hasTrace_4933_; 
v_toCold_4931_ = lean_ctor_get(v___y_4927_, 0);
v_options_4932_ = lean_ctor_get(v_toCold_4931_, 2);
v_hasTrace_4933_ = lean_ctor_get_uint8(v_options_4932_, sizeof(void*)*1);
if (v_hasTrace_4933_ == 0)
{
v___y_4896_ = v___y_4923_;
v___y_4897_ = v___y_4924_;
v___y_4898_ = v___y_4926_;
v___y_4899_ = v___y_4927_;
v___y_4900_ = v___y_4928_;
goto v___jp_4895_;
}
else
{
lean_object* v_inheritedTraceOptions_4934_; uint8_t v___x_4935_; 
v_inheritedTraceOptions_4934_ = lean_ctor_get(v_toCold_4931_, 11);
v___x_4935_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4934_, v_options_4932_, v___x_4530_);
if (v___x_4935_ == 0)
{
v___y_4896_ = v___y_4923_;
v___y_4897_ = v___y_4924_;
v___y_4898_ = v___y_4926_;
v___y_4899_ = v___y_4927_;
v___y_4900_ = v___y_4928_;
goto v___jp_4895_;
}
else
{
lean_object* v___x_4936_; lean_object* v___y_4937_; uint8_t v___y_4938_; 
v___x_4936_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4293_, v___x_4936_, v___y_4927_, v___y_4928_);
v___y_4937_ = _res.v0;
v___y_4938_ = _res.v1;
}
if (v___y_4938_ == 0)
{
lean_dec(v___y_4937_);
v___y_4896_ = v___y_4923_;
v___y_4897_ = v___y_4924_;
v___y_4898_ = v___y_4926_;
v___y_4899_ = v___y_4927_;
v___y_4900_ = v___y_4928_;
goto v___jp_4895_;
}
else
{
lean_dec(v___y_4926_);
lean_dec_ref(v___y_4924_);
lean_dec(v_decl_4165_);
struct lean_results_1 _res = {v___y_4937_, v___y_4938_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_4966_; lean_object* v___y_4967_; uint8_t v___y_4968_; uint8_t v___x_4969_; 
lean_dec(v___y_4925_);
v___x_4966_ = l_Lean_ResolveName_backward_privateInPublic;
{
struct lean_results_1 _res = l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3___redArg(v___x_4966_, v___y_4927_);
v___y_4967_ = _res.v0;
v___y_4968_ = _res.v1;
}
v___x_4969_ = lean_unbox(v___y_4967_);
lean_dec(v___y_4967_);
if (v___x_4969_ == 0)
{
lean_object* v_toCold_4970_; lean_object* v_options_4971_; uint8_t v_hasTrace_4972_; 
v_toCold_4970_ = lean_ctor_get(v___y_4927_, 0);
v_options_4971_ = lean_ctor_get(v_toCold_4970_, 2);
v_hasTrace_4972_ = lean_ctor_get_uint8(v_options_4971_, sizeof(void*)*1);
if (v_hasTrace_4972_ == 0)
{
v___y_4874_ = v___y_4923_;
v___y_4875_ = v___y_4924_;
v___y_4876_ = v___y_4926_;
v_exportedInfo_x3f_4877_ = v___x_4921_;
v___y_4878_ = v___y_4927_;
v___y_4879_ = v___y_4928_;
goto v___jp_4873_;
}
else
{
lean_object* v_inheritedTraceOptions_4973_; uint8_t v___x_4974_; 
v_inheritedTraceOptions_4973_ = lean_ctor_get(v_toCold_4970_, 11);
v___x_4974_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4973_, v_options_4971_, v___x_4530_);
if (v___x_4974_ == 0)
{
v___y_4874_ = v___y_4923_;
v___y_4875_ = v___y_4924_;
v___y_4876_ = v___y_4926_;
v_exportedInfo_x3f_4877_ = v___x_4921_;
v___y_4878_ = v___y_4927_;
v___y_4879_ = v___y_4928_;
goto v___jp_4873_;
}
else
{
lean_object* v___x_4975_; lean_object* v___y_4976_; uint8_t v___y_4977_; 
v___x_4975_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4293_, v___x_4975_, v___y_4927_, v___y_4928_);
v___y_4976_ = _res.v0;
v___y_4977_ = _res.v1;
}
if (v___y_4977_ == 0)
{
lean_dec(v___y_4976_);
v___y_4874_ = v___y_4923_;
v___y_4875_ = v___y_4924_;
v___y_4876_ = v___y_4926_;
v_exportedInfo_x3f_4877_ = v___x_4921_;
v___y_4878_ = v___y_4927_;
v___y_4879_ = v___y_4928_;
goto v___jp_4873_;
}
else
{
lean_dec(v___y_4926_);
lean_dec_ref(v___y_4924_);
lean_dec(v_decl_4165_);
struct lean_results_1 _res = {v___y_4976_, v___y_4977_};
return _res;
}
}
}
}
else
{
lean_object* v_toCold_4978_; lean_object* v_options_4979_; uint8_t v_hasTrace_4980_; 
v_toCold_4978_ = lean_ctor_get(v___y_4927_, 0);
v_options_4979_ = lean_ctor_get(v_toCold_4978_, 2);
v_hasTrace_4980_ = lean_ctor_get_uint8(v_options_4979_, sizeof(void*)*1);
if (v_hasTrace_4980_ == 0)
{
v___y_4889_ = v___y_4923_;
v___y_4890_ = v___y_4924_;
v___y_4891_ = v___y_4926_;
v___y_4892_ = v___y_4927_;
v___y_4893_ = v___y_4928_;
goto v___jp_4888_;
}
else
{
lean_object* v_inheritedTraceOptions_4981_; uint8_t v___x_4982_; 
v_inheritedTraceOptions_4981_ = lean_ctor_get(v_toCold_4978_, 11);
v___x_4982_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4981_, v_options_4979_, v___x_4530_);
if (v___x_4982_ == 0)
{
v___y_4889_ = v___y_4923_;
v___y_4890_ = v___y_4924_;
v___y_4891_ = v___y_4926_;
v___y_4892_ = v___y_4927_;
v___y_4893_ = v___y_4928_;
goto v___jp_4888_;
}
else
{
lean_object* v___x_4983_; lean_object* v___y_4984_; uint8_t v___y_4985_; 
v___x_4983_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4293_, v___x_4983_, v___y_4927_, v___y_4928_);
v___y_4984_ = _res.v0;
v___y_4985_ = _res.v1;
}
if (v___y_4985_ == 0)
{
lean_dec(v___y_4984_);
v___y_4889_ = v___y_4923_;
v___y_4890_ = v___y_4924_;
v___y_4891_ = v___y_4926_;
v___y_4892_ = v___y_4927_;
v___y_4893_ = v___y_4928_;
goto v___jp_4888_;
}
else
{
lean_dec(v___y_4926_);
lean_dec_ref(v___y_4924_);
lean_dec(v_decl_4165_);
struct lean_results_1 _res = {v___y_4984_, v___y_4985_};
return _res;
}
}
}
}
}
}
v___jp_4986_:
{
lean_object* v___x_4993_; lean_object* v_env_4994_; uint8_t v___x_4995_; 
v___x_4993_ = lean_st_ref_get(v___y_4992_);
v_env_4994_ = lean_ctor_get(v___x_4993_, 0);
lean_inc_ref(v_env_4994_);
lean_dec(v___x_4993_);
v___x_4995_ = l_Lean_Environment_containsOnBranch(v_env_4994_, v_fst_4987_);
lean_dec_ref(v_env_4994_);
if (v___x_4995_ == 0)
{
v___y_4923_ = v_snd_4989_;
v___y_4924_ = v_fst_4988_;
v___y_4925_ = v_exportedInfo_x3f_4990_;
v___y_4926_ = v_fst_4987_;
v___y_4927_ = v___y_4991_;
v___y_4928_ = v___y_4992_;
goto v___jp_4922_;
}
else
{
lean_object* v___x_4996_; lean_object* v_env_4997_; lean_object* v___x_4998_; lean_object* v___x_4999_; 
lean_dec(v_exportedInfo_x3f_4990_);
lean_dec_ref(v_fst_4988_);
lean_dec(v_decl_4165_);
v___x_4996_ = lean_st_ref_get(v___y_4992_);
v_env_4997_ = lean_ctor_get(v___x_4996_, 0);
lean_inc_ref(v_env_4997_);
lean_dec(v___x_4996_);
v___x_4998_ = lean_elab_environment_to_kernel_env(v_env_4997_);
lean_dec_ref(v_env_4997_);
v___x_4999_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4999_, 0, v___x_4998_);
lean_ctor_set(v___x_4999_, 1, v_fst_4987_);
return l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0___redArg(v___x_4999_, v___y_4991_, v___y_4992_);
}
}
v___jp_5002_:
{
lean_object* v_toConstantVal_5007_; lean_object* v_name_5008_; lean_object* v___x_5009_; uint8_t v___x_5010_; 
v_toConstantVal_5007_ = lean_ctor_get(v___y_5003_, 0);
v_name_5008_ = lean_ctor_get(v_toConstantVal_5007_, 0);
lean_inc(v_name_5008_);
v___x_5009_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5009_, 0, v___y_5003_);
v___x_5010_ = 0;
v_fst_4987_ = v_name_5008_;
v_fst_4988_ = v___x_5009_;
v_snd_4989_ = v___x_5010_;
v_exportedInfo_x3f_4990_ = v_exportedInfo_x3f_5004_;
v___y_4991_ = v___y_5005_;
v___y_4992_ = v___y_5006_;
goto v___jp_4986_;
}
v___jp_5011_:
{
lean_object* v___x_5017_; lean_object* v___x_5018_; lean_object* v___x_5019_; 
v___x_5017_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5017_, 0, v___y_5013_);
lean_ctor_set_uint8(v___x_5017_, sizeof(void*)*1, v___y_5016_);
v___x_5018_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5018_, 0, v___x_5017_);
v___x_5019_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5019_, 0, v___x_5018_);
v___y_5003_ = v___y_5015_;
v_exportedInfo_x3f_5004_ = v___x_5019_;
v___y_5005_ = v___y_5012_;
v___y_5006_ = v___y_5014_;
goto v___jp_5002_;
}
v___jp_5020_:
{
uint8_t v___x_5027_; uint8_t v___x_5028_; 
v___x_5027_ = 1;
v___x_5028_ = l_Lean_instBEqDefinitionSafety_beq(v_safety_5024_, v___x_5027_);
if (v___x_5028_ == 0)
{
v___y_5012_ = v___y_5025_;
v___y_5013_ = v_toConstantVal_5023_;
v___y_5014_ = v___y_5026_;
v___y_5015_ = v___y_5022_;
v___y_5016_ = v___y_5021_;
goto v___jp_5011_;
}
else
{
v___y_5012_ = v___y_5025_;
v___y_5013_ = v_toConstantVal_5023_;
v___y_5014_ = v___y_5026_;
v___y_5015_ = v___y_5022_;
v___y_5016_ = v___x_4798_;
goto v___jp_5011_;
}
}
v___jp_5029_:
{
lean_object* v_toConstantVal_5034_; uint8_t v_safety_5035_; 
v_toConstantVal_5034_ = lean_ctor_get(v___y_5031_, 0);
lean_inc_ref(v_toConstantVal_5034_);
v_safety_5035_ = lean_ctor_get_uint8(v___y_5031_, sizeof(void*)*4);
v___y_5021_ = v___y_5030_;
v___y_5022_ = v___y_5031_;
v_toConstantVal_5023_ = v_toConstantVal_5034_;
v_safety_5024_ = v_safety_5035_;
v___y_5025_ = v___y_5032_;
v___y_5026_ = v___y_5033_;
goto v___jp_5020_;
}
v___jp_5036_:
{
lean_object* v___x_5040_; lean_object* v_env_5041_; lean_object* v___x_5042_; 
v___x_5040_ = lean_st_ref_get(v___y_5039_);
v_env_5041_ = lean_ctor_get(v___x_5040_, 0);
lean_inc_ref(v_env_5041_);
lean_dec(v___x_5040_);
v___x_5042_ = lean_st_ref_get(v___y_5039_);
if (v_forceExpose_4166_ == 0)
{
lean_object* v_env_5043_; lean_object* v___x_5044_; uint8_t v_isModule_5045_; 
v_env_5043_ = lean_ctor_get(v___x_5042_, 0);
lean_inc_ref(v_env_5043_);
lean_dec(v___x_5042_);
v___x_5044_ = l_Lean_Environment_header(v_env_5041_);
lean_dec_ref(v_env_5041_);
v_isModule_5045_ = lean_ctor_get_uint8(v___x_5044_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_5044_);
if (v_isModule_5045_ == 0)
{
lean_dec_ref(v_env_5043_);
v___y_5003_ = v_defn_5037_;
v_exportedInfo_x3f_5004_ = v___x_4921_;
v___y_5005_ = v___y_5038_;
v___y_5006_ = v___y_5039_;
goto v___jp_5002_;
}
else
{
uint8_t v_isExporting_5046_; 
v_isExporting_5046_ = lean_ctor_get_uint8(v_env_5043_, sizeof(void*)*13);
lean_dec_ref(v_env_5043_);
if (v_isExporting_5046_ == 0)
{
lean_object* v_toCold_5047_; lean_object* v_options_5048_; uint8_t v_hasTrace_5049_; 
v_toCold_5047_ = lean_ctor_get(v___y_5038_, 0);
v_options_5048_ = lean_ctor_get(v_toCold_5047_, 2);
v_hasTrace_5049_ = lean_ctor_get_uint8(v_options_5048_, sizeof(void*)*1);
if (v_hasTrace_5049_ == 0)
{
v___y_5030_ = v_isModule_5045_;
v___y_5031_ = v_defn_5037_;
v___y_5032_ = v___y_5038_;
v___y_5033_ = v___y_5039_;
goto v___jp_5029_;
}
else
{
lean_object* v_inheritedTraceOptions_5050_; uint8_t v___x_5051_; 
v_inheritedTraceOptions_5050_ = lean_ctor_get(v_toCold_5047_, 11);
v___x_5051_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_5050_, v_options_5048_, v___x_4530_);
if (v___x_5051_ == 0)
{
v___y_5030_ = v_isModule_5045_;
v___y_5031_ = v_defn_5037_;
v___y_5032_ = v___y_5038_;
v___y_5033_ = v___y_5039_;
goto v___jp_5029_;
}
else
{
lean_object* v_toConstantVal_5052_; uint8_t v_safety_5053_; lean_object* v_name_5054_; lean_object* v___x_5055_; lean_object* v___x_5056_; lean_object* v___x_5057_; lean_object* v___x_5058_; lean_object* v___x_5059_; lean_object* v___y_5060_; uint8_t v___y_5061_; 
v_toConstantVal_5052_ = lean_ctor_get(v_defn_5037_, 0);
lean_inc_ref(v_toConstantVal_5052_);
v_safety_5053_ = lean_ctor_get_uint8(v_defn_5037_, sizeof(void*)*4);
v_name_5054_ = lean_ctor_get(v_toConstantVal_5052_, 0);
v___x_5055_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1);
lean_inc(v_name_5054_);
v___x_5056_ = l_Lean_MessageData_ofName(v_name_5054_);
v___x_5057_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5057_, 0, v___x_5055_);
lean_ctor_set(v___x_5057_, 1, v___x_5056_);
v___x_5058_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3);
v___x_5059_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5059_, 0, v___x_5057_);
lean_ctor_set(v___x_5059_, 1, v___x_5058_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4293_, v___x_5059_, v___y_5038_, v___y_5039_);
v___y_5060_ = _res.v0;
v___y_5061_ = _res.v1;
}
if (v___y_5061_ == 0)
{
lean_dec(v___y_5060_);
v___y_5021_ = v_isModule_5045_;
v___y_5022_ = v_defn_5037_;
v_toConstantVal_5023_ = v_toConstantVal_5052_;
v_safety_5024_ = v_safety_5053_;
v___y_5025_ = v___y_5038_;
v___y_5026_ = v___y_5039_;
goto v___jp_5020_;
}
else
{
lean_dec_ref(v_toConstantVal_5052_);
lean_dec_ref(v_defn_5037_);
lean_dec(v_decl_4165_);
struct lean_results_1 _res = {v___y_5060_, v___y_5061_};
return _res;
}
}
}
}
else
{
v___y_5003_ = v_defn_5037_;
v_exportedInfo_x3f_5004_ = v___x_4921_;
v___y_5005_ = v___y_5038_;
v___y_5006_ = v___y_5039_;
goto v___jp_5002_;
}
}
}
else
{
lean_dec(v___x_5042_);
lean_dec_ref(v_env_5041_);
v___y_5003_ = v_defn_5037_;
v_exportedInfo_x3f_5004_ = v___x_4921_;
v___y_5005_ = v___y_5038_;
v___y_5006_ = v___y_5039_;
goto v___jp_5002_;
}
}
}
}
}
else
{
goto v___jp_4625_;
}
v___jp_4799_:
{
lean_object* v___y_4811_; uint8_t v___y_4812_; 
lean_inc_ref(v___y_4807_);
{
struct lean_results_1 _res = l_Lean_Environment_AddConstAsyncResult_commitConst(v___y_4809_, v___y_4807_, v___y_4800_, v___y_4810_);
v___y_4811_ = _res.v0;
v___y_4812_ = _res.v1;
}
if (v___y_4812_ == 0)
{
lean_object* v___y_4813_; uint8_t v___y_4814_; lean_object* v___x_4815_; lean_object* v___x_4816_; uint8_t v___x_4817_; 
lean_dec(v___y_4811_);
lean_dec(v___y_4804_);
lean_inc_ref(v___y_4806_);
{
struct lean_results_1 _res = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_4806_, v___y_4803_);
v___y_4813_ = _res.v0;
v___y_4814_ = _res.v1;
}
lean_dec(v___y_4813_);
v___x_4815_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_4808_);
v___x_4816_ = l_Lean_Elab_async;
v___x_4817_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v___x_4815_, v___x_4816_);
lean_dec_ref(v___x_4815_);
if (v___x_4817_ == 0)
{
lean_object* v___y_4818_; uint8_t v___y_4819_; lean_object* v___y_4820_; uint8_t v___y_4821_; 
lean_dec_ref(v___y_4805_);
lean_dec_ref(v___y_4801_);
{
struct lean_results_1 _res = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_4807_, v___y_4803_);
v___y_4818_ = _res.v0;
v___y_4819_ = _res.v1;
}
lean_dec(v___y_4818_);
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_4165_, v___y_4808_, v___y_4803_);
v___y_4820_ = _res.v0;
v___y_4821_ = _res.v1;
}
if (v___y_4821_ == 0)
{
lean_object* v___x_4822_; lean_object* v___x_4823_; 
lean_inc(v___y_4820_);
v___x_4822_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4822_, 0, v___y_4820_);
v___x_4823_ = lean_apply_2(v___y_4802_, v___x_4822_, lean_box(0));
if (lean_ptr_tag(v___x_4823_) == 0)
{
lean_object* v___y_4824_; uint8_t v___y_4825_; uint8_t v_tag_4826_; 
lean_dec_ref_known(v___x_4823_, 1);
{
struct lean_results_1 _res = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_4806_, v___y_4803_);
v___y_4824_ = _res.v0;
v___y_4825_ = _res.v1;
}
lean_dec(v___y_4824_);
v_tag_4826_ = 0;
struct lean_results_1 _res = {v___y_4820_, v_tag_4826_};
return _res;
}
else
{
lean_object* v_a_4827_; 
lean_dec(v___y_4820_);
v_a_4827_ = lean_ctor_get(v___x_4823_, 0);
lean_inc(v_a_4827_);
lean_dec_ref_known(v___x_4823_, 1);
v___y_4171_ = v___y_4803_;
v___y_4172_ = v___y_4806_;
v_a_4173_ = v_a_4827_;
goto v___jp_4170_;
}
}
else
{
lean_object* v___x_4828_; lean_object* v___x_4829_; 
v___x_4828_ = lean_box(0);
v___x_4829_ = lean_apply_2(v___y_4802_, v___x_4828_, lean_box(0));
if (lean_ptr_tag(v___x_4829_) == 0)
{
lean_dec_ref_known(v___x_4829_, 1);
v___y_4171_ = v___y_4803_;
v___y_4172_ = v___y_4806_;
v_a_4173_ = v___y_4820_;
goto v___jp_4170_;
}
else
{
lean_object* v_a_4830_; 
lean_dec(v___y_4820_);
v_a_4830_ = lean_ctor_get(v___x_4829_, 0);
lean_inc(v_a_4830_);
lean_dec_ref_known(v___x_4829_, 1);
v___y_4171_ = v___y_4803_;
v___y_4172_ = v___y_4806_;
v_a_4173_ = v_a_4830_;
goto v___jp_4170_;
}
}
}
else
{
lean_object* v___x_4831_; lean_object* v___x_4832_; lean_object* v___x_4833_; lean_object* v___x_4834_; lean_object* v___x_4835_; lean_object* v___y_4836_; uint8_t v___y_4837_; 
lean_dec_ref(v___y_4807_);
lean_dec_ref(v___y_4806_);
lean_dec_ref(v___y_4802_);
lean_dec(v_decl_4165_);
v___x_4831_ = l_IO_CancelToken_new();
v___x_4832_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4832_, 0, v___x_4831_);
v___x_4833_ = lean_unsigned_to_nat(0u);
v___x_4834_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__1));
v___x_4835_ = l_Lean_Name_toString(v___x_4834_, v_hasTrace_4187_);
lean_inc_ref(v___x_4832_);
{
struct lean_results_1 _res = l_Lean_Core_wrapAsyncAsSnapshot___redArg(v___y_4801_, v___x_4832_, v___x_4835_, v___y_4808_, v___y_4803_);
v___y_4836_ = _res.v0;
v___y_4837_ = _res.v1;
}
if (v___y_4837_ == 0)
{
lean_object* v_checked_4838_; lean_object* v___x_4839_; lean_object* v___x_4840_; lean_object* v___x_4841_; lean_object* v___x_4842_; 
v_checked_4838_ = lean_ctor_get(v___y_4805_, 2);
lean_inc_ref(v_checked_4838_);
lean_dec_ref(v___y_4805_);
v___x_4839_ = lean_io_map_task(v___y_4836_, v_checked_4838_, v___x_4833_, v___x_4798_);
v___x_4840_ = lean_box(0);
v___x_4841_ = lean_box(2);
v___x_4842_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_4842_, 0, v___x_4840_);
lean_ctor_set(v___x_4842_, 1, v___x_4841_);
lean_ctor_set(v___x_4842_, 2, v___x_4832_);
lean_ctor_set(v___x_4842_, 3, v___x_4839_);
return l_Lean_Core_logSnapshotTask___redArg(v___x_4842_, v___y_4803_);
}
else
{
uint8_t v_tag_4845_; 
lean_dec_ref_known(v___x_4832_, 1);
lean_dec_ref(v___y_4805_);
v_tag_4845_ = 1;
struct lean_results_1 _res = {v___y_4836_, v_tag_4845_};
return _res;
}
}
}
else
{
lean_object* v___x_4846_; lean_object* v___x_4847_; lean_object* v___x_4848_; lean_object* v___x_4849_; uint8_t v_tag_4850_; 
lean_dec_ref(v___y_4807_);
lean_dec_ref(v___y_4806_);
lean_dec_ref(v___y_4805_);
lean_dec_ref(v___y_4802_);
lean_dec_ref(v___y_4801_);
lean_dec(v_decl_4165_);
v___x_4846_ = lean_io_error_to_string(v___y_4811_);
v___x_4847_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4847_, 0, v___x_4846_);
v___x_4848_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4848_, 0, v___x_4847_);
v___x_4849_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4849_, 0, v___y_4804_);
lean_ctor_set(v___x_4849_, 1, v___x_4848_);
v_tag_4850_ = 1;
struct lean_results_1 _res = {v___x_4849_, v_tag_4850_};
return _res;
}
}
v___jp_4851_:
{
lean_object* v_ref_4860_; lean_object* v___y_4861_; uint8_t v___y_4862_; 
v_ref_4860_ = lean_ctor_get(v___y_4857_, 2);
lean_inc_ref(v___y_4858_);
{
struct lean_results_1 _res = l_Lean_Environment_addConstAsync(v___y_4858_, v___y_4856_, v___y_4853_, v___y_4859_, v___x_4798_, v_hasTrace_4187_);
v___y_4861_ = _res.v0;
v___y_4862_ = _res.v1;
}
if (v___y_4862_ == 0)
{
lean_object* v_mainEnv_4863_; lean_object* v_asyncEnv_4864_; lean_object* v___f_4865_; lean_object* v___f_4866_; lean_object* v___x_4867_; 
v_mainEnv_4863_ = lean_ctor_get(v___y_4861_, 0);
lean_inc_ref(v_mainEnv_4863_);
v_asyncEnv_4864_ = lean_ctor_get(v___y_4861_, 1);
lean_inc_ref_n(v_asyncEnv_4864_, 2);
lean_inc(v_ref_4860_);
lean_inc_n(v___y_4861_, 2);
lean_inc(v___y_4854_);
v___f_4865_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__0___boxed), 5, 3);
lean_closure_set(v___f_4865_, 0, v___y_4854_);
lean_closure_set(v___f_4865_, 1, v___y_4861_);
lean_closure_set(v___f_4865_, 2, v_ref_4860_);
lean_inc(v_decl_4165_);
v___f_4866_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__2___boxed), 7, 3);
lean_closure_set(v___f_4866_, 0, v___y_4861_);
lean_closure_set(v___f_4866_, 1, v_asyncEnv_4864_);
lean_closure_set(v___f_4866_, 2, v_decl_4165_);
v___x_4867_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4867_, 0, v___y_4852_);
if (!lean_is_scalar(v___y_4855_))
{
lean_inc(v_ref_4860_);
v___y_4800_ = v___x_4867_;
v___y_4801_ = v___f_4866_;
v___y_4802_ = v___f_4865_;
v___y_4803_ = v___y_4854_;
v___y_4804_ = v_ref_4860_;
v___y_4805_ = v___y_4858_;
v___y_4806_ = v_mainEnv_4863_;
v___y_4807_ = v_asyncEnv_4864_;
v___y_4808_ = v___y_4857_;
v___y_4809_ = v___y_4861_;
v___y_4810_ = v___y_4855_;
goto v___jp_4799_;
}
else
{
lean_inc(v_ref_4860_);
lean_inc_ref(v___x_4867_);
v___y_4800_ = v___x_4867_;
v___y_4801_ = v___f_4866_;
v___y_4802_ = v___f_4865_;
v___y_4803_ = v___y_4854_;
v___y_4804_ = v_ref_4860_;
v___y_4805_ = v___y_4858_;
v___y_4806_ = v_mainEnv_4863_;
v___y_4807_ = v_asyncEnv_4864_;
v___y_4808_ = v___y_4857_;
v___y_4809_ = v___y_4861_;
v___y_4810_ = v___x_4867_;
goto v___jp_4799_;
}
}
else
{
lean_object* v___x_4868_; lean_object* v___x_4869_; lean_object* v___x_4870_; lean_object* v___x_4871_; uint8_t v_tag_4872_; 
lean_dec_ref(v___y_4858_);
lean_dec(v___y_4855_);
lean_dec_ref(v___y_4852_);
lean_dec(v_decl_4165_);
v___x_4868_ = lean_io_error_to_string(v___y_4861_);
v___x_4869_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4869_, 0, v___x_4868_);
v___x_4870_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4870_, 0, v___x_4869_);
lean_inc(v_ref_4860_);
v___x_4871_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4871_, 0, v_ref_4860_);
lean_ctor_set(v___x_4871_, 1, v___x_4870_);
v_tag_4872_ = 1;
struct lean_results_1 _res = {v___x_4871_, v_tag_4872_};
return _res;
}
}
v___jp_4873_:
{
lean_object* v___x_4880_; 
v___x_4880_ = lean_st_ref_get(v___y_4879_);
if (!lean_is_scalar(v_exportedInfo_x3f_4877_))
{
lean_object* v_env_4883_; lean_object* v_val_4884_; uint8_t v___x_4885_; lean_object* v___x_4886_; lean_object* v___x_4887_; 
v_env_4883_ = lean_ctor_get(v___x_4880_, 0);
lean_inc_ref(v_env_4883_);
lean_dec(v___x_4880_);
v_val_4884_ = lean_ctor_get(v_exportedInfo_x3f_4877_, 0);
v___x_4885_ = l_Lean_ConstantKind_ofConstantInfo(v_val_4884_);
v___x_4886_ = lean_box(v___x_4885_);
v___x_4887_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4887_, 0, v___x_4886_);
v___y_4852_ = v___y_4875_;
v___y_4853_ = v___y_4874_;
v___y_4854_ = v___y_4879_;
v___y_4855_ = v_exportedInfo_x3f_4877_;
v___y_4856_ = v___y_4876_;
v___y_4857_ = v___y_4878_;
v___y_4858_ = v_env_4883_;
v___y_4859_ = v___x_4887_;
goto v___jp_4851_;
}
else
{
lean_object* v_env_4881_; lean_object* v___x_4882_; 
v_env_4881_ = lean_ctor_get(v___x_4880_, 0);
lean_inc_ref(v_env_4881_);
lean_dec(v___x_4880_);
v___x_4882_ = lean_box(0);
v___y_4852_ = v___y_4875_;
v___y_4853_ = v___y_4874_;
v___y_4854_ = v___y_4879_;
v___y_4855_ = v_exportedInfo_x3f_4877_;
v___y_4856_ = v___y_4876_;
v___y_4857_ = v___y_4878_;
v___y_4858_ = v_env_4881_;
v___y_4859_ = v___x_4882_;
goto v___jp_4851_;
}
}
v___jp_4888_:
{
lean_object* v___x_4894_; 
lean_inc_ref(v___y_4890_);
v___x_4894_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4894_, 0, v___y_4890_);
v___y_4874_ = v___y_4889_;
v___y_4875_ = v___y_4890_;
v___y_4876_ = v___y_4891_;
v_exportedInfo_x3f_4877_ = v___x_4894_;
v___y_4878_ = v___y_4892_;
v___y_4879_ = v___y_4893_;
goto v___jp_4873_;
}
v___jp_4895_:
{
lean_object* v___x_4901_; 
lean_inc_ref(v___y_4897_);
v___x_4901_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4901_, 0, v___y_4897_);
v___y_4874_ = v___y_4896_;
v___y_4875_ = v___y_4897_;
v___y_4876_ = v___y_4898_;
v_exportedInfo_x3f_4877_ = v___x_4901_;
v___y_4878_ = v___y_4899_;
v___y_4879_ = v___y_4900_;
goto v___jp_4873_;
}
}
else
{
goto v___jp_4625_;
}
v___jp_4532_:
{
lean_object* v___x_4536_; double v___x_4537_; double v___x_4538_; double v___x_4539_; double v___x_4540_; double v___x_4541_; lean_object* v___x_4542_; lean_object* v___x_4543_; lean_object* v___x_4544_; lean_object* v___x_4545_; 
v___x_4536_ = lean_io_mono_nanos_now();
v___x_4537_ = lean_float_of_nat(v___y_4534_);
lean_dec(v___y_4534_);
v___x_4538_ = lean_float_of_bits(4741671816366391296ULL);
v___x_4539_ = lean_float_div(v___x_4537_, v___x_4538_);
v___x_4540_ = lean_float_of_nat(v___x_4536_);
lean_dec(v___x_4536_);
v___x_4541_ = lean_float_div(v___x_4540_, v___x_4538_);
v___x_4542_ = lean_box_float(v___x_4539_);
v___x_4543_ = lean_box_float(v___x_4541_);
v___x_4544_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4544_, 0, v___x_4542_);
lean_ctor_set(v___x_4544_, 1, v___x_4543_);
v___x_4545_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4545_, 0, v_a_4535_);
lean_ctor_set(v___x_4545_, 1, v___x_4544_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2(v_cls_4293_, v_hasTrace_4187_, v___x_4529_, v_options_4185_, v___x_4531_, v___y_4533_, v___f_4528_, v___x_4545_, v_a_4167_, v_a_4168_);
}
v___jp_4548_:
{
lean_object* v___x_4552_; 
v___x_4552_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4552_, 0, v_a_4551_);
v___y_4533_ = v___y_4550_;
v___y_4534_ = v___y_4549_;
v_a_4535_ = v___x_4552_;
goto v___jp_4532_;
}
v___jp_4553_:
{
if (lean_ptr_tag(v___y_4556_) == 0)
{
lean_object* v_a_4557_; lean_object* v___x_4559_; uint8_t v_isShared_4560_; uint8_t v_isSharedCheck_4564_; 
v_a_4557_ = lean_ctor_get(v___y_4556_, 0);
v_isSharedCheck_4564_ = !lean_is_exclusive(v___y_4556_);
if (v_isSharedCheck_4564_ == 0)
{
v___x_4559_ = v___y_4556_;
v_isShared_4560_ = v_isSharedCheck_4564_;
goto v_resetjp_4558_;
}
else
{
lean_inc(v_a_4557_);
lean_dec(v___y_4556_);
v___x_4559_ = lean_box(0);
v_isShared_4560_ = v_isSharedCheck_4564_;
goto v_resetjp_4558_;
}
v_resetjp_4558_:
{
lean_object* v___x_4562_; 
if (v_isShared_4560_ == 0)
{
lean_ctor_set_tag(v___x_4559_, 1);
v___x_4562_ = v___x_4559_;
goto v_reusejp_4561_;
}
else
{
lean_object* v_reuseFailAlloc_4563_; 
v_reuseFailAlloc_4563_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4563_, 0, v_a_4557_);
v___x_4562_ = v_reuseFailAlloc_4563_;
goto v_reusejp_4561_;
}
v_reusejp_4561_:
{
v___y_4533_ = v___y_4555_;
v___y_4534_ = v___y_4554_;
v_a_4535_ = v___x_4562_;
goto v___jp_4532_;
}
}
}
else
{
lean_object* v_a_4565_; 
v_a_4565_ = lean_ctor_get(v___y_4556_, 0);
lean_inc(v_a_4565_);
lean_dec_ref_known(v___y_4556_, 1);
v___y_4549_ = v___y_4554_;
v___y_4550_ = v___y_4555_;
v_a_4551_ = v_a_4565_;
goto v___jp_4548_;
}
}
v___jp_4566_:
{
lean_object* v___x_4571_; lean_object* v___x_4572_; 
v___x_4571_ = lean_box(0);
lean_inc(v_a_4168_);
lean_inc_ref(v_a_4167_);
v___x_4572_ = lean_apply_5(v___y_4567_, v___x_4571_, v___y_4570_, v_a_4167_, v_a_4168_, lean_box(0));
v___y_4554_ = v___y_4569_;
v___y_4555_ = v___y_4568_;
v___y_4556_ = v___x_4572_;
goto v___jp_4553_;
}
v___jp_4573_:
{
lean_object* v___x_4578_; lean_object* v___x_4579_; 
v___x_4578_ = lean_box(0);
lean_inc(v_a_4168_);
lean_inc_ref(v_a_4167_);
v___x_4579_ = lean_apply_5(v___y_4574_, v___x_4578_, v___y_4577_, v_a_4167_, v_a_4168_, lean_box(0));
v___y_4554_ = v___y_4576_;
v___y_4555_ = v___y_4575_;
v___y_4556_ = v___x_4579_;
goto v___jp_4553_;
}
v___jp_4580_:
{
lean_object* v___x_4584_; double v___x_4585_; double v___x_4586_; lean_object* v___x_4587_; lean_object* v___x_4588_; lean_object* v___x_4589_; lean_object* v___x_4590_; 
v___x_4584_ = lean_io_get_num_heartbeats();
v___x_4585_ = lean_float_of_nat(v___y_4581_);
lean_dec(v___y_4581_);
v___x_4586_ = lean_float_of_nat(v___x_4584_);
lean_dec(v___x_4584_);
v___x_4587_ = lean_box_float(v___x_4585_);
v___x_4588_ = lean_box_float(v___x_4586_);
v___x_4589_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4589_, 0, v___x_4587_);
lean_ctor_set(v___x_4589_, 1, v___x_4588_);
v___x_4590_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4590_, 0, v_a_4583_);
lean_ctor_set(v___x_4590_, 1, v___x_4589_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2(v_cls_4293_, v_hasTrace_4187_, v___x_4529_, v_options_4185_, v___x_4531_, v___y_4582_, v___f_4528_, v___x_4590_, v_a_4167_, v_a_4168_);
}
v___jp_4593_:
{
lean_object* v___x_4597_; 
v___x_4597_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4597_, 0, v_a_4596_);
v___y_4581_ = v___y_4594_;
v___y_4582_ = v___y_4595_;
v_a_4583_ = v___x_4597_;
goto v___jp_4580_;
}
v___jp_4598_:
{
if (lean_ptr_tag(v___y_4601_) == 0)
{
lean_object* v_a_4602_; lean_object* v___x_4604_; uint8_t v_isShared_4605_; uint8_t v_isSharedCheck_4609_; 
v_a_4602_ = lean_ctor_get(v___y_4601_, 0);
v_isSharedCheck_4609_ = !lean_is_exclusive(v___y_4601_);
if (v_isSharedCheck_4609_ == 0)
{
v___x_4604_ = v___y_4601_;
v_isShared_4605_ = v_isSharedCheck_4609_;
goto v_resetjp_4603_;
}
else
{
lean_inc(v_a_4602_);
lean_dec(v___y_4601_);
v___x_4604_ = lean_box(0);
v_isShared_4605_ = v_isSharedCheck_4609_;
goto v_resetjp_4603_;
}
v_resetjp_4603_:
{
lean_object* v___x_4607_; 
if (v_isShared_4605_ == 0)
{
lean_ctor_set_tag(v___x_4604_, 1);
v___x_4607_ = v___x_4604_;
goto v_reusejp_4606_;
}
else
{
lean_object* v_reuseFailAlloc_4608_; 
v_reuseFailAlloc_4608_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4608_, 0, v_a_4602_);
v___x_4607_ = v_reuseFailAlloc_4608_;
goto v_reusejp_4606_;
}
v_reusejp_4606_:
{
v___y_4581_ = v___y_4599_;
v___y_4582_ = v___y_4600_;
v_a_4583_ = v___x_4607_;
goto v___jp_4580_;
}
}
}
else
{
lean_object* v_a_4610_; 
v_a_4610_ = lean_ctor_get(v___y_4601_, 0);
lean_inc(v_a_4610_);
lean_dec_ref_known(v___y_4601_, 1);
v___y_4594_ = v___y_4599_;
v___y_4595_ = v___y_4600_;
v_a_4596_ = v_a_4610_;
goto v___jp_4593_;
}
}
v___jp_4611_:
{
lean_object* v___x_4616_; lean_object* v___x_4617_; 
v___x_4616_ = lean_box(0);
lean_inc(v_a_4168_);
lean_inc_ref(v_a_4167_);
v___x_4617_ = lean_apply_5(v___y_4613_, v___x_4616_, v___y_4614_, v_a_4167_, v_a_4168_, lean_box(0));
v___y_4599_ = v___y_4612_;
v___y_4600_ = v___y_4615_;
v___y_4601_ = v___x_4617_;
goto v___jp_4598_;
}
v___jp_4618_:
{
lean_object* v___x_4623_; lean_object* v___x_4624_; 
v___x_4623_ = lean_box(0);
lean_inc(v_a_4168_);
lean_inc_ref(v_a_4167_);
v___x_4624_ = lean_apply_5(v___y_4622_, v___x_4623_, v___y_4620_, v_a_4167_, v_a_4168_, lean_box(0));
v___y_4599_ = v___y_4619_;
v___y_4600_ = v___y_4621_;
v___y_4601_ = v___x_4624_;
goto v___jp_4598_;
}
v___jp_4625_:
{
lean_object* v___y_4626_; uint8_t v___y_4627_; lean_object* v___x_4628_; uint8_t v___x_4629_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg(v_a_4168_);
v___y_4626_ = _res.v0;
v___y_4627_ = _res.v1;
}
v___x_4628_ = l_Lean_trace_profiler_useHeartbeats;
v___x_4629_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v_options_4185_, v___x_4628_);
if (v___x_4629_ == 0)
{
lean_object* v___x_4630_; lean_object* v___x_4631_; lean_object* v_env_4632_; lean_object* v_nextMacroScope_4633_; lean_object* v_ngen_4634_; lean_object* v_auxDeclNGen_4635_; lean_object* v_traceState_4636_; lean_object* v_recordedDeps_4637_; lean_object* v_messages_4638_; lean_object* v_infoState_4639_; lean_object* v_snapshotTasks_4640_; lean_object* v___x_4642_; uint8_t v_isShared_4643_; uint8_t v_isSharedCheck_4712_; 
v___x_4630_ = lean_io_mono_nanos_now();
v___x_4631_ = lean_st_ref_take(v_a_4168_);
v_env_4632_ = lean_ctor_get(v___x_4631_, 0);
v_nextMacroScope_4633_ = lean_ctor_get(v___x_4631_, 1);
v_ngen_4634_ = lean_ctor_get(v___x_4631_, 2);
v_auxDeclNGen_4635_ = lean_ctor_get(v___x_4631_, 3);
v_traceState_4636_ = lean_ctor_get(v___x_4631_, 4);
v_recordedDeps_4637_ = lean_ctor_get(v___x_4631_, 6);
v_messages_4638_ = lean_ctor_get(v___x_4631_, 7);
v_infoState_4639_ = lean_ctor_get(v___x_4631_, 8);
v_snapshotTasks_4640_ = lean_ctor_get(v___x_4631_, 9);
v_isSharedCheck_4712_ = !lean_is_exclusive(v___x_4631_);
if (v_isSharedCheck_4712_ == 0)
{
lean_object* v_unused_4713_; 
v_unused_4713_ = lean_ctor_get(v___x_4631_, 5);
lean_dec(v_unused_4713_);
v___x_4642_ = v___x_4631_;
v_isShared_4643_ = v_isSharedCheck_4712_;
goto v_resetjp_4641_;
}
else
{
lean_inc(v_snapshotTasks_4640_);
lean_inc(v_infoState_4639_);
lean_inc(v_messages_4638_);
lean_inc(v_recordedDeps_4637_);
lean_inc(v_traceState_4636_);
lean_inc(v_auxDeclNGen_4635_);
lean_inc(v_ngen_4634_);
lean_inc(v_nextMacroScope_4633_);
lean_inc(v_env_4632_);
lean_dec(v___x_4631_);
v___x_4642_ = lean_box(0);
v_isShared_4643_ = v_isSharedCheck_4712_;
goto v_resetjp_4641_;
}
v_resetjp_4641_:
{
lean_object* v___x_4644_; lean_object* v___x_4645_; lean_object* v___x_4646_; lean_object* v___x_4648_; 
lean_inc(v_decl_4165_);
v___x_4644_ = l_Lean_Declaration_getNames(v_decl_4165_);
v___x_4645_ = l_List_foldl___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__1(v_env_4632_, v___x_4644_);
v___x_4646_ = lean_obj_once(&l_Lean_snapshotEnvLinterOptions___closed__2, &l_Lean_snapshotEnvLinterOptions___closed__2_once, _init_l_Lean_snapshotEnvLinterOptions___closed__2);
if (v_isShared_4643_ == 0)
{
lean_ctor_set(v___x_4642_, 5, v___x_4646_);
lean_ctor_set(v___x_4642_, 0, v___x_4645_);
v___x_4648_ = v___x_4642_;
goto v_reusejp_4647_;
}
else
{
lean_object* v_reuseFailAlloc_4711_; 
v_reuseFailAlloc_4711_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4711_, 0, v___x_4645_);
lean_ctor_set(v_reuseFailAlloc_4711_, 1, v_nextMacroScope_4633_);
lean_ctor_set(v_reuseFailAlloc_4711_, 2, v_ngen_4634_);
lean_ctor_set(v_reuseFailAlloc_4711_, 3, v_auxDeclNGen_4635_);
lean_ctor_set(v_reuseFailAlloc_4711_, 4, v_traceState_4636_);
lean_ctor_set(v_reuseFailAlloc_4711_, 5, v___x_4646_);
lean_ctor_set(v_reuseFailAlloc_4711_, 6, v_recordedDeps_4637_);
lean_ctor_set(v_reuseFailAlloc_4711_, 7, v_messages_4638_);
lean_ctor_set(v_reuseFailAlloc_4711_, 8, v_infoState_4639_);
lean_ctor_set(v_reuseFailAlloc_4711_, 9, v_snapshotTasks_4640_);
v___x_4648_ = v_reuseFailAlloc_4711_;
goto v_reusejp_4647_;
}
v_reusejp_4647_:
{
lean_object* v___x_4649_; lean_object* v___x_4650_; lean_object* v___x_4651_; lean_object* v___x_4652_; lean_object* v___f_4653_; 
v___x_4649_ = lean_st_ref_put(v_a_4168_, v___x_4648_);
v___x_4650_ = lean_box(0);
v___x_4651_ = lean_box(v_hasTrace_4187_);
v___x_4652_ = lean_box(v___x_4629_);
lean_inc(v_decl_4165_);
v___f_4653_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___boxed), 11, 6);
lean_closure_set(v___f_4653_, 0, v_decl_4165_);
lean_closure_set(v___f_4653_, 1, v___x_4651_);
lean_closure_set(v___f_4653_, 2, v___x_4652_);
lean_closure_set(v___f_4653_, 3, v_cls_4293_);
lean_closure_set(v___f_4653_, 4, v___x_4646_);
lean_closure_set(v___f_4653_, 5, v___x_4650_);
switch(lean_obj_tag(v_decl_4165_))
{
case 2:
{
lean_object* v_val_4654_; lean_object* v___f_4655_; lean_object* v___x_4656_; 
v_val_4654_ = lean_ctor_get(v_decl_4165_, 0);
lean_inc_ref_n(v_val_4654_, 2);
lean_dec_ref_known(v_decl_4165_, 1);
v___f_4655_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__6___boxed), 7, 2);
lean_closure_set(v___f_4655_, 0, v_val_4654_);
lean_closure_set(v___f_4655_, 1, v___f_4653_);
v___x_4656_ = lean_st_ref_get(v_a_4168_);
if (v_forceExpose_4166_ == 0)
{
lean_object* v_env_4657_; lean_object* v___x_4658_; uint8_t v_isModule_4659_; 
v_env_4657_ = lean_ctor_get(v___x_4656_, 0);
lean_inc_ref(v_env_4657_);
lean_dec(v___x_4656_);
v___x_4658_ = l_Lean_Environment_header(v_env_4657_);
lean_dec_ref(v_env_4657_);
v_isModule_4659_ = lean_ctor_get_uint8(v___x_4658_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_4658_);
if (v_isModule_4659_ == 0)
{
lean_dec_ref(v_val_4654_);
v___y_4567_ = v___f_4655_;
v___y_4568_ = v___y_4626_;
v___y_4569_ = v___x_4630_;
v___y_4570_ = v___x_4650_;
goto v___jp_4566_;
}
else
{
if (v___x_4531_ == 0)
{
lean_object* v___x_4660_; lean_object* v___x_4661_; 
v___x_4660_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__7(v_val_4654_, v___x_4629_, v___f_4655_, v___x_4660_, v_a_4167_, v_a_4168_);
v___x_4661_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4661_, 0, _res.v0);
}
lean_dec_ref(v_val_4654_);
v___y_4554_ = v___x_4630_;
v___y_4555_ = v___y_4626_;
v___y_4556_ = v___x_4661_;
goto v___jp_4553_;
}
else
{
lean_object* v_toConstantVal_4662_; lean_object* v_name_4663_; lean_object* v___x_4664_; lean_object* v___x_4665_; lean_object* v___x_4666_; lean_object* v___x_4667_; lean_object* v___x_4668_; lean_object* v___y_4669_; uint8_t v___y_4670_; 
v_toConstantVal_4662_ = lean_ctor_get(v_val_4654_, 0);
v_name_4663_ = lean_ctor_get(v_toConstantVal_4662_, 0);
v___x_4664_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__2, &l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__2_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__2);
lean_inc(v_name_4663_);
v___x_4665_ = l_Lean_MessageData_ofName(v_name_4663_);
v___x_4666_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4666_, 0, v___x_4664_);
lean_ctor_set(v___x_4666_, 1, v___x_4665_);
v___x_4667_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3);
v___x_4668_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4668_, 0, v___x_4666_);
lean_ctor_set(v___x_4668_, 1, v___x_4667_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4293_, v___x_4668_, v_a_4167_, v_a_4168_);
v___y_4669_ = _res.v0;
v___y_4670_ = _res.v1;
}
if (v___y_4670_ == 0)
{
lean_object* v___x_4671_; 
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__7(v_val_4654_, v___x_4629_, v___f_4655_, v___y_4669_, v_a_4167_, v_a_4168_);
v___x_4671_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4671_, 0, _res.v0);
}
lean_dec_ref(v_val_4654_);
v___y_4554_ = v___x_4630_;
v___y_4555_ = v___y_4626_;
v___y_4556_ = v___x_4671_;
goto v___jp_4553_;
}
else
{
lean_dec_ref(v___f_4655_);
lean_dec_ref(v_val_4654_);
v___y_4549_ = v___x_4630_;
v___y_4550_ = v___y_4626_;
v_a_4551_ = v___y_4669_;
goto v___jp_4548_;
}
}
}
}
else
{
lean_dec(v___x_4656_);
lean_dec_ref(v_val_4654_);
v___y_4567_ = v___f_4655_;
v___y_4568_ = v___y_4626_;
v___y_4569_ = v___x_4630_;
v___y_4570_ = v___x_4650_;
goto v___jp_4566_;
}
}
case 1:
{
lean_object* v_val_4672_; lean_object* v___x_4673_; 
v_val_4672_ = lean_ctor_get(v_decl_4165_, 0);
lean_inc_ref(v_val_4672_);
lean_dec_ref_known(v_decl_4165_, 1);
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5(v___f_4653_, v___x_4629_, v_forceExpose_4166_, v___x_4650_, v_cls_4293_, v_val_4672_, v_a_4167_, v_a_4168_);
v___x_4673_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4673_, 0, _res.v0);
}
v___y_4554_ = v___x_4630_;
v___y_4555_ = v___y_4626_;
v___y_4556_ = v___x_4673_;
goto v___jp_4553_;
}
case 5:
{
lean_object* v_defns_4674_; 
v_defns_4674_ = lean_ctor_get(v_decl_4165_, 0);
if (lean_obj_tag(v_defns_4674_) == 1)
{
lean_object* v_tail_4675_; 
v_tail_4675_ = lean_ctor_get(v_defns_4674_, 1);
if (lean_obj_tag(v_tail_4675_) == 0)
{
lean_object* v_head_4676_; lean_object* v___x_4677_; 
lean_inc_ref(v_defns_4674_);
lean_dec_ref_known(v_decl_4165_, 1);
v_head_4676_ = lean_ctor_get(v_defns_4674_, 0);
lean_inc(v_head_4676_);
lean_dec_ref_known(v_defns_4674_, 2);
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5(v___f_4653_, v___x_4629_, v_forceExpose_4166_, v___x_4650_, v_cls_4293_, v_head_4676_, v_a_4167_, v_a_4168_);
v___x_4677_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4677_, 0, _res.v0);
}
v___y_4554_ = v___x_4630_;
v___y_4555_ = v___y_4626_;
v___y_4556_ = v___x_4677_;
goto v___jp_4553_;
}
else
{
lean_object* v___x_4678_; 
lean_dec_ref(v___f_4653_);
lean_inc_ref(v_decl_4165_);
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4(v_decl_4165_, v_cls_4293_, v_decl_4165_, v_a_4167_, v_a_4168_);
v___x_4678_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4678_, 0, _res.v0);
}
lean_dec_ref_known(v_decl_4165_, 1);
v___y_4554_ = v___x_4630_;
v___y_4555_ = v___y_4626_;
v___y_4556_ = v___x_4678_;
goto v___jp_4553_;
}
}
else
{
lean_object* v___x_4679_; 
lean_dec_ref(v___f_4653_);
lean_inc_ref(v_decl_4165_);
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4(v_decl_4165_, v_cls_4293_, v_decl_4165_, v_a_4167_, v_a_4168_);
v___x_4679_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4679_, 0, _res.v0);
}
lean_dec_ref_known(v_decl_4165_, 1);
v___y_4554_ = v___x_4630_;
v___y_4555_ = v___y_4626_;
v___y_4556_ = v___x_4679_;
goto v___jp_4553_;
}
}
case 3:
{
lean_object* v_val_4680_; lean_object* v___f_4681_; lean_object* v___x_4682_; lean_object* v_env_4683_; lean_object* v___x_4684_; 
v_val_4680_ = lean_ctor_get(v_decl_4165_, 0);
lean_inc_ref_n(v_val_4680_, 2);
lean_dec_ref_known(v_decl_4165_, 1);
v___f_4681_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__8___boxed), 7, 2);
lean_closure_set(v___f_4681_, 0, v_val_4680_);
lean_closure_set(v___f_4681_, 1, v___f_4653_);
v___x_4682_ = lean_st_ref_get(v_a_4168_);
v_env_4683_ = lean_ctor_get(v___x_4682_, 0);
lean_inc_ref(v_env_4683_);
lean_dec(v___x_4682_);
v___x_4684_ = lean_st_ref_get(v_a_4168_);
if (v_forceExpose_4166_ == 0)
{
lean_object* v_env_4685_; lean_object* v___x_4686_; uint8_t v_isModule_4687_; 
v_env_4685_ = lean_ctor_get(v___x_4684_, 0);
lean_inc_ref(v_env_4685_);
lean_dec(v___x_4684_);
v___x_4686_ = l_Lean_Environment_header(v_env_4683_);
lean_dec_ref(v_env_4683_);
v_isModule_4687_ = lean_ctor_get_uint8(v___x_4686_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_4686_);
if (v_isModule_4687_ == 0)
{
lean_dec_ref(v_env_4685_);
lean_dec_ref(v_val_4680_);
v___y_4574_ = v___f_4681_;
v___y_4575_ = v___y_4626_;
v___y_4576_ = v___x_4630_;
v___y_4577_ = v___x_4650_;
goto v___jp_4573_;
}
else
{
uint8_t v_isExporting_4688_; 
v_isExporting_4688_ = lean_ctor_get_uint8(v_env_4685_, sizeof(void*)*13);
lean_dec_ref(v_env_4685_);
if (v_isExporting_4688_ == 0)
{
if (v___x_4531_ == 0)
{
lean_object* v___x_4689_; lean_object* v___x_4690_; 
v___x_4689_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__10(v_val_4680_, v___f_4681_, v___x_4689_, v_a_4167_, v_a_4168_);
v___x_4690_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4690_, 0, _res.v0);
}
lean_dec_ref(v_val_4680_);
v___y_4554_ = v___x_4630_;
v___y_4555_ = v___y_4626_;
v___y_4556_ = v___x_4690_;
goto v___jp_4553_;
}
else
{
lean_object* v_toConstantVal_4691_; lean_object* v_name_4692_; lean_object* v___x_4693_; lean_object* v___x_4694_; lean_object* v___x_4695_; lean_object* v___x_4696_; lean_object* v___x_4697_; lean_object* v___y_4698_; uint8_t v___y_4699_; 
v_toConstantVal_4691_ = lean_ctor_get(v_val_4680_, 0);
v_name_4692_ = lean_ctor_get(v_toConstantVal_4691_, 0);
v___x_4693_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__4, &l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__4_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__4);
lean_inc(v_name_4692_);
v___x_4694_ = l_Lean_MessageData_ofName(v_name_4692_);
v___x_4695_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4695_, 0, v___x_4693_);
lean_ctor_set(v___x_4695_, 1, v___x_4694_);
v___x_4696_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3);
v___x_4697_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4697_, 0, v___x_4695_);
lean_ctor_set(v___x_4697_, 1, v___x_4696_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4293_, v___x_4697_, v_a_4167_, v_a_4168_);
v___y_4698_ = _res.v0;
v___y_4699_ = _res.v1;
}
if (v___y_4699_ == 0)
{
lean_object* v___x_4700_; 
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__10(v_val_4680_, v___f_4681_, v___y_4698_, v_a_4167_, v_a_4168_);
v___x_4700_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4700_, 0, _res.v0);
}
lean_dec_ref(v_val_4680_);
v___y_4554_ = v___x_4630_;
v___y_4555_ = v___y_4626_;
v___y_4556_ = v___x_4700_;
goto v___jp_4553_;
}
else
{
lean_dec_ref(v___f_4681_);
lean_dec_ref(v_val_4680_);
v___y_4549_ = v___x_4630_;
v___y_4550_ = v___y_4626_;
v_a_4551_ = v___y_4698_;
goto v___jp_4548_;
}
}
}
else
{
lean_dec_ref(v_val_4680_);
v___y_4574_ = v___f_4681_;
v___y_4575_ = v___y_4626_;
v___y_4576_ = v___x_4630_;
v___y_4577_ = v___x_4650_;
goto v___jp_4573_;
}
}
}
else
{
lean_dec(v___x_4684_);
lean_dec_ref(v_env_4683_);
lean_dec_ref(v_val_4680_);
v___y_4574_ = v___f_4681_;
v___y_4575_ = v___y_4626_;
v___y_4576_ = v___x_4630_;
v___y_4577_ = v___x_4650_;
goto v___jp_4573_;
}
}
case 0:
{
lean_object* v_val_4701_; lean_object* v_toConstantVal_4702_; lean_object* v_name_4703_; lean_object* v___x_4704_; uint8_t v___x_4705_; lean_object* v___x_4706_; lean_object* v___x_4707_; lean_object* v___x_4708_; lean_object* v___x_4709_; 
lean_dec_ref(v___f_4653_);
v_val_4701_ = lean_ctor_get(v_decl_4165_, 0);
v_toConstantVal_4702_ = lean_ctor_get(v_val_4701_, 0);
v_name_4703_ = lean_ctor_get(v_toConstantVal_4702_, 0);
lean_inc_ref(v_val_4701_);
v___x_4704_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4704_, 0, v_val_4701_);
v___x_4705_ = 2;
v___x_4706_ = lean_box(v___x_4705_);
v___x_4707_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4707_, 0, v___x_4704_);
lean_ctor_set(v___x_4707_, 1, v___x_4706_);
lean_inc(v_name_4703_);
v___x_4708_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4708_, 0, v_name_4703_);
lean_ctor_set(v___x_4708_, 1, v___x_4707_);
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9(v_decl_4165_, v_hasTrace_4187_, v___x_4629_, v_cls_4293_, v___x_4646_, v___x_4650_, v___x_4708_, v___x_4650_, v_a_4167_, v_a_4168_);
v___x_4709_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4709_, 0, _res.v0);
}
v___y_4554_ = v___x_4630_;
v___y_4555_ = v___y_4626_;
v___y_4556_ = v___x_4709_;
goto v___jp_4553_;
}
default: 
{
lean_object* v___x_4710_; 
lean_dec_ref(v___f_4653_);
lean_inc(v_decl_4165_);
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4(v_decl_4165_, v_cls_4293_, v_decl_4165_, v_a_4167_, v_a_4168_);
v___x_4710_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4710_, 0, _res.v0);
}
lean_dec(v_decl_4165_);
v___y_4554_ = v___x_4630_;
v___y_4555_ = v___y_4626_;
v___y_4556_ = v___x_4710_;
goto v___jp_4553_;
}
}
}
}
}
else
{
lean_object* v___x_4714_; lean_object* v___x_4715_; lean_object* v_env_4716_; lean_object* v_nextMacroScope_4717_; lean_object* v_ngen_4718_; lean_object* v_auxDeclNGen_4719_; lean_object* v_traceState_4720_; lean_object* v_recordedDeps_4721_; lean_object* v_messages_4722_; lean_object* v_infoState_4723_; lean_object* v_snapshotTasks_4724_; lean_object* v___x_4726_; uint8_t v_isShared_4727_; uint8_t v_isSharedCheck_4795_; 
v___x_4714_ = lean_io_get_num_heartbeats();
v___x_4715_ = lean_st_ref_take(v_a_4168_);
v_env_4716_ = lean_ctor_get(v___x_4715_, 0);
v_nextMacroScope_4717_ = lean_ctor_get(v___x_4715_, 1);
v_ngen_4718_ = lean_ctor_get(v___x_4715_, 2);
v_auxDeclNGen_4719_ = lean_ctor_get(v___x_4715_, 3);
v_traceState_4720_ = lean_ctor_get(v___x_4715_, 4);
v_recordedDeps_4721_ = lean_ctor_get(v___x_4715_, 6);
v_messages_4722_ = lean_ctor_get(v___x_4715_, 7);
v_infoState_4723_ = lean_ctor_get(v___x_4715_, 8);
v_snapshotTasks_4724_ = lean_ctor_get(v___x_4715_, 9);
v_isSharedCheck_4795_ = !lean_is_exclusive(v___x_4715_);
if (v_isSharedCheck_4795_ == 0)
{
lean_object* v_unused_4796_; 
v_unused_4796_ = lean_ctor_get(v___x_4715_, 5);
lean_dec(v_unused_4796_);
v___x_4726_ = v___x_4715_;
v_isShared_4727_ = v_isSharedCheck_4795_;
goto v_resetjp_4725_;
}
else
{
lean_inc(v_snapshotTasks_4724_);
lean_inc(v_infoState_4723_);
lean_inc(v_messages_4722_);
lean_inc(v_recordedDeps_4721_);
lean_inc(v_traceState_4720_);
lean_inc(v_auxDeclNGen_4719_);
lean_inc(v_ngen_4718_);
lean_inc(v_nextMacroScope_4717_);
lean_inc(v_env_4716_);
lean_dec(v___x_4715_);
v___x_4726_ = lean_box(0);
v_isShared_4727_ = v_isSharedCheck_4795_;
goto v_resetjp_4725_;
}
v_resetjp_4725_:
{
lean_object* v___x_4728_; lean_object* v___x_4729_; lean_object* v___x_4730_; lean_object* v___x_4732_; 
lean_inc(v_decl_4165_);
v___x_4728_ = l_Lean_Declaration_getNames(v_decl_4165_);
v___x_4729_ = l_List_foldl___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__1(v_env_4716_, v___x_4728_);
v___x_4730_ = lean_obj_once(&l_Lean_snapshotEnvLinterOptions___closed__2, &l_Lean_snapshotEnvLinterOptions___closed__2_once, _init_l_Lean_snapshotEnvLinterOptions___closed__2);
if (v_isShared_4727_ == 0)
{
lean_ctor_set(v___x_4726_, 5, v___x_4730_);
lean_ctor_set(v___x_4726_, 0, v___x_4729_);
v___x_4732_ = v___x_4726_;
goto v_reusejp_4731_;
}
else
{
lean_object* v_reuseFailAlloc_4794_; 
v_reuseFailAlloc_4794_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4794_, 0, v___x_4729_);
lean_ctor_set(v_reuseFailAlloc_4794_, 1, v_nextMacroScope_4717_);
lean_ctor_set(v_reuseFailAlloc_4794_, 2, v_ngen_4718_);
lean_ctor_set(v_reuseFailAlloc_4794_, 3, v_auxDeclNGen_4719_);
lean_ctor_set(v_reuseFailAlloc_4794_, 4, v_traceState_4720_);
lean_ctor_set(v_reuseFailAlloc_4794_, 5, v___x_4730_);
lean_ctor_set(v_reuseFailAlloc_4794_, 6, v_recordedDeps_4721_);
lean_ctor_set(v_reuseFailAlloc_4794_, 7, v_messages_4722_);
lean_ctor_set(v_reuseFailAlloc_4794_, 8, v_infoState_4723_);
lean_ctor_set(v_reuseFailAlloc_4794_, 9, v_snapshotTasks_4724_);
v___x_4732_ = v_reuseFailAlloc_4794_;
goto v_reusejp_4731_;
}
v_reusejp_4731_:
{
lean_object* v___x_4733_; lean_object* v___x_4734_; lean_object* v___x_4735_; lean_object* v___f_4736_; 
v___x_4733_ = lean_st_ref_put(v_a_4168_, v___x_4732_);
v___x_4734_ = lean_box(0);
v___x_4735_ = lean_box(v___x_4629_);
lean_inc(v_decl_4165_);
v___f_4736_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__14___boxed), 10, 5);
lean_closure_set(v___f_4736_, 0, v_decl_4165_);
lean_closure_set(v___f_4736_, 1, v___x_4735_);
lean_closure_set(v___f_4736_, 2, v_cls_4293_);
lean_closure_set(v___f_4736_, 3, v___x_4730_);
lean_closure_set(v___f_4736_, 4, v___x_4734_);
switch(lean_obj_tag(v_decl_4165_))
{
case 2:
{
lean_object* v_val_4737_; lean_object* v___f_4738_; lean_object* v___x_4739_; 
v_val_4737_ = lean_ctor_get(v_decl_4165_, 0);
lean_inc_ref_n(v_val_4737_, 2);
lean_dec_ref_known(v_decl_4165_, 1);
v___f_4738_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__6___boxed), 7, 2);
lean_closure_set(v___f_4738_, 0, v_val_4737_);
lean_closure_set(v___f_4738_, 1, v___f_4736_);
v___x_4739_ = lean_st_ref_get(v_a_4168_);
if (v_forceExpose_4166_ == 0)
{
lean_object* v_env_4740_; lean_object* v___x_4741_; uint8_t v_isModule_4742_; 
v_env_4740_ = lean_ctor_get(v___x_4739_, 0);
lean_inc_ref(v_env_4740_);
lean_dec(v___x_4739_);
v___x_4741_ = l_Lean_Environment_header(v_env_4740_);
lean_dec_ref(v_env_4740_);
v_isModule_4742_ = lean_ctor_get_uint8(v___x_4741_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_4741_);
if (v_isModule_4742_ == 0)
{
lean_dec_ref(v_val_4737_);
v___y_4619_ = v___x_4714_;
v___y_4620_ = v___x_4734_;
v___y_4621_ = v___y_4626_;
v___y_4622_ = v___f_4738_;
goto v___jp_4618_;
}
else
{
if (v___x_4531_ == 0)
{
lean_object* v___x_4743_; lean_object* v___x_4744_; 
v___x_4743_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__13(v_val_4737_, v___f_4738_, v___x_4743_, v_a_4167_, v_a_4168_);
v___x_4744_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4744_, 0, _res.v0);
}
lean_dec_ref(v_val_4737_);
v___y_4599_ = v___x_4714_;
v___y_4600_ = v___y_4626_;
v___y_4601_ = v___x_4744_;
goto v___jp_4598_;
}
else
{
lean_object* v_toConstantVal_4745_; lean_object* v_name_4746_; lean_object* v___x_4747_; lean_object* v___x_4748_; lean_object* v___x_4749_; lean_object* v___x_4750_; lean_object* v___x_4751_; lean_object* v___y_4752_; uint8_t v___y_4753_; 
v_toConstantVal_4745_ = lean_ctor_get(v_val_4737_, 0);
v_name_4746_ = lean_ctor_get(v_toConstantVal_4745_, 0);
v___x_4747_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__2, &l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__2_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__2);
lean_inc(v_name_4746_);
v___x_4748_ = l_Lean_MessageData_ofName(v_name_4746_);
v___x_4749_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4749_, 0, v___x_4747_);
lean_ctor_set(v___x_4749_, 1, v___x_4748_);
v___x_4750_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3);
v___x_4751_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4751_, 0, v___x_4749_);
lean_ctor_set(v___x_4751_, 1, v___x_4750_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4293_, v___x_4751_, v_a_4167_, v_a_4168_);
v___y_4752_ = _res.v0;
v___y_4753_ = _res.v1;
}
if (v___y_4753_ == 0)
{
lean_object* v___x_4754_; 
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__13(v_val_4737_, v___f_4738_, v___y_4752_, v_a_4167_, v_a_4168_);
v___x_4754_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4754_, 0, _res.v0);
}
lean_dec_ref(v_val_4737_);
v___y_4599_ = v___x_4714_;
v___y_4600_ = v___y_4626_;
v___y_4601_ = v___x_4754_;
goto v___jp_4598_;
}
else
{
lean_dec_ref(v___f_4738_);
lean_dec_ref(v_val_4737_);
v___y_4594_ = v___x_4714_;
v___y_4595_ = v___y_4626_;
v_a_4596_ = v___y_4752_;
goto v___jp_4593_;
}
}
}
}
else
{
lean_dec(v___x_4739_);
lean_dec_ref(v_val_4737_);
v___y_4619_ = v___x_4714_;
v___y_4620_ = v___x_4734_;
v___y_4621_ = v___y_4626_;
v___y_4622_ = v___f_4738_;
goto v___jp_4618_;
}
}
case 1:
{
lean_object* v_val_4755_; lean_object* v___x_4756_; 
v_val_4755_ = lean_ctor_get(v_decl_4165_, 0);
lean_inc_ref(v_val_4755_);
lean_dec_ref_known(v_decl_4165_, 1);
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__11(v___f_4736_, v_forceExpose_4166_, v___x_4734_, v_cls_4293_, v_val_4755_, v_a_4167_, v_a_4168_);
v___x_4756_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4756_, 0, _res.v0);
}
v___y_4599_ = v___x_4714_;
v___y_4600_ = v___y_4626_;
v___y_4601_ = v___x_4756_;
goto v___jp_4598_;
}
case 5:
{
lean_object* v_defns_4757_; 
v_defns_4757_ = lean_ctor_get(v_decl_4165_, 0);
if (lean_obj_tag(v_defns_4757_) == 1)
{
lean_object* v_tail_4758_; 
v_tail_4758_ = lean_ctor_get(v_defns_4757_, 1);
if (lean_obj_tag(v_tail_4758_) == 0)
{
lean_object* v_head_4759_; lean_object* v___x_4760_; 
lean_inc_ref(v_defns_4757_);
lean_dec_ref_known(v_decl_4165_, 1);
v_head_4759_ = lean_ctor_get(v_defns_4757_, 0);
lean_inc(v_head_4759_);
lean_dec_ref_known(v_defns_4757_, 2);
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__11(v___f_4736_, v_forceExpose_4166_, v___x_4734_, v_cls_4293_, v_head_4759_, v_a_4167_, v_a_4168_);
v___x_4760_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4760_, 0, _res.v0);
}
v___y_4599_ = v___x_4714_;
v___y_4600_ = v___y_4626_;
v___y_4601_ = v___x_4760_;
goto v___jp_4598_;
}
else
{
lean_object* v___x_4761_; 
lean_dec_ref(v___f_4736_);
lean_inc_ref(v_decl_4165_);
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4(v_decl_4165_, v_cls_4293_, v_decl_4165_, v_a_4167_, v_a_4168_);
v___x_4761_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4761_, 0, _res.v0);
}
lean_dec_ref_known(v_decl_4165_, 1);
v___y_4599_ = v___x_4714_;
v___y_4600_ = v___y_4626_;
v___y_4601_ = v___x_4761_;
goto v___jp_4598_;
}
}
else
{
lean_object* v___x_4762_; 
lean_dec_ref(v___f_4736_);
lean_inc_ref(v_decl_4165_);
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4(v_decl_4165_, v_cls_4293_, v_decl_4165_, v_a_4167_, v_a_4168_);
v___x_4762_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4762_, 0, _res.v0);
}
lean_dec_ref_known(v_decl_4165_, 1);
v___y_4599_ = v___x_4714_;
v___y_4600_ = v___y_4626_;
v___y_4601_ = v___x_4762_;
goto v___jp_4598_;
}
}
case 3:
{
lean_object* v_val_4763_; lean_object* v___f_4764_; lean_object* v___x_4765_; lean_object* v_env_4766_; lean_object* v___x_4767_; 
v_val_4763_ = lean_ctor_get(v_decl_4165_, 0);
lean_inc_ref_n(v_val_4763_, 2);
lean_dec_ref_known(v_decl_4165_, 1);
v___f_4764_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__8___boxed), 7, 2);
lean_closure_set(v___f_4764_, 0, v_val_4763_);
lean_closure_set(v___f_4764_, 1, v___f_4736_);
v___x_4765_ = lean_st_ref_get(v_a_4168_);
v_env_4766_ = lean_ctor_get(v___x_4765_, 0);
lean_inc_ref(v_env_4766_);
lean_dec(v___x_4765_);
v___x_4767_ = lean_st_ref_get(v_a_4168_);
if (v_forceExpose_4166_ == 0)
{
lean_object* v_env_4768_; lean_object* v___x_4769_; uint8_t v_isModule_4770_; 
v_env_4768_ = lean_ctor_get(v___x_4767_, 0);
lean_inc_ref(v_env_4768_);
lean_dec(v___x_4767_);
v___x_4769_ = l_Lean_Environment_header(v_env_4766_);
lean_dec_ref(v_env_4766_);
v_isModule_4770_ = lean_ctor_get_uint8(v___x_4769_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_4769_);
if (v_isModule_4770_ == 0)
{
lean_dec_ref(v_env_4768_);
lean_dec_ref(v_val_4763_);
v___y_4612_ = v___x_4714_;
v___y_4613_ = v___f_4764_;
v___y_4614_ = v___x_4734_;
v___y_4615_ = v___y_4626_;
goto v___jp_4611_;
}
else
{
uint8_t v_isExporting_4771_; 
v_isExporting_4771_ = lean_ctor_get_uint8(v_env_4768_, sizeof(void*)*13);
lean_dec_ref(v_env_4768_);
if (v_isExporting_4771_ == 0)
{
if (v___x_4531_ == 0)
{
lean_object* v___x_4772_; lean_object* v___x_4773_; 
v___x_4772_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__10(v_val_4763_, v___f_4764_, v___x_4772_, v_a_4167_, v_a_4168_);
v___x_4773_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4773_, 0, _res.v0);
}
lean_dec_ref(v_val_4763_);
v___y_4599_ = v___x_4714_;
v___y_4600_ = v___y_4626_;
v___y_4601_ = v___x_4773_;
goto v___jp_4598_;
}
else
{
lean_object* v_toConstantVal_4774_; lean_object* v_name_4775_; lean_object* v___x_4776_; lean_object* v___x_4777_; lean_object* v___x_4778_; lean_object* v___x_4779_; lean_object* v___x_4780_; lean_object* v___y_4781_; uint8_t v___y_4782_; 
v_toConstantVal_4774_ = lean_ctor_get(v_val_4763_, 0);
v_name_4775_ = lean_ctor_get(v_toConstantVal_4774_, 0);
v___x_4776_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__4, &l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__4_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__4);
lean_inc(v_name_4775_);
v___x_4777_ = l_Lean_MessageData_ofName(v_name_4775_);
v___x_4778_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4778_, 0, v___x_4776_);
lean_ctor_set(v___x_4778_, 1, v___x_4777_);
v___x_4779_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3);
v___x_4780_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4780_, 0, v___x_4778_);
lean_ctor_set(v___x_4780_, 1, v___x_4779_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4293_, v___x_4780_, v_a_4167_, v_a_4168_);
v___y_4781_ = _res.v0;
v___y_4782_ = _res.v1;
}
if (v___y_4782_ == 0)
{
lean_object* v___x_4783_; 
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__10(v_val_4763_, v___f_4764_, v___y_4781_, v_a_4167_, v_a_4168_);
v___x_4783_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4783_, 0, _res.v0);
}
lean_dec_ref(v_val_4763_);
v___y_4599_ = v___x_4714_;
v___y_4600_ = v___y_4626_;
v___y_4601_ = v___x_4783_;
goto v___jp_4598_;
}
else
{
lean_dec_ref(v___f_4764_);
lean_dec_ref(v_val_4763_);
v___y_4594_ = v___x_4714_;
v___y_4595_ = v___y_4626_;
v_a_4596_ = v___y_4781_;
goto v___jp_4593_;
}
}
}
else
{
lean_dec_ref(v_val_4763_);
v___y_4612_ = v___x_4714_;
v___y_4613_ = v___f_4764_;
v___y_4614_ = v___x_4734_;
v___y_4615_ = v___y_4626_;
goto v___jp_4611_;
}
}
}
else
{
lean_dec(v___x_4767_);
lean_dec_ref(v_env_4766_);
lean_dec_ref(v_val_4763_);
v___y_4612_ = v___x_4714_;
v___y_4613_ = v___f_4764_;
v___y_4614_ = v___x_4734_;
v___y_4615_ = v___y_4626_;
goto v___jp_4611_;
}
}
case 0:
{
lean_object* v_val_4784_; lean_object* v_toConstantVal_4785_; lean_object* v_name_4786_; lean_object* v___x_4787_; uint8_t v___x_4788_; lean_object* v___x_4789_; lean_object* v___x_4790_; lean_object* v___x_4791_; lean_object* v___x_4792_; 
lean_dec_ref(v___f_4736_);
v_val_4784_ = lean_ctor_get(v_decl_4165_, 0);
v_toConstantVal_4785_ = lean_ctor_get(v_val_4784_, 0);
v_name_4786_ = lean_ctor_get(v_toConstantVal_4785_, 0);
lean_inc_ref(v_val_4784_);
v___x_4787_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4787_, 0, v_val_4784_);
v___x_4788_ = 2;
v___x_4789_ = lean_box(v___x_4788_);
v___x_4790_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4790_, 0, v___x_4787_);
lean_ctor_set(v___x_4790_, 1, v___x_4789_);
lean_inc(v_name_4786_);
v___x_4791_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4791_, 0, v_name_4786_);
lean_ctor_set(v___x_4791_, 1, v___x_4790_);
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__14(v_decl_4165_, v___x_4629_, v_cls_4293_, v___x_4730_, v___x_4734_, v___x_4791_, v___x_4734_, v_a_4167_, v_a_4168_);
v___x_4792_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4792_, 0, _res.v0);
}
v___y_4599_ = v___x_4714_;
v___y_4600_ = v___y_4626_;
v___y_4601_ = v___x_4792_;
goto v___jp_4598_;
}
default: 
{
lean_object* v___x_4793_; 
lean_dec_ref(v___f_4736_);
lean_inc(v_decl_4165_);
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4(v_decl_4165_, v_cls_4293_, v_decl_4165_, v_a_4167_, v_a_4168_);
v___x_4793_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4793_, 0, _res.v0);
}
lean_dec(v_decl_4165_);
v___y_4599_ = v___x_4714_;
v___y_4600_ = v___y_4626_;
v___y_4601_ = v___x_4793_;
goto v___jp_4598_;
}
}
}
}
}
}
}
v___jp_4170_:
{
lean_object* v___y_4174_; uint8_t v___y_4175_; uint8_t v_tag_4176_; 
{
struct lean_results_1 _res = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_4172_, v___y_4171_);
v___y_4174_ = _res.v0;
v___y_4175_ = _res.v1;
}
lean_dec(v___y_4174_);
v_tag_4176_ = 1;
struct lean_results_1 _res = {v_a_4173_, v_tag_4176_};
return _res;
}
v___jp_4177_:
{
lean_object* v___y_4181_; uint8_t v___y_4182_; uint8_t v_tag_4183_; 
{
struct lean_results_1 _res = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_4179_, v___y_4178_);
v___y_4181_ = _res.v0;
v___y_4182_ = _res.v1;
}
lean_dec(v___y_4181_);
v_tag_4183_ = 1;
struct lean_results_1 _res = {v_a_4180_, v_tag_4183_};
return _res;
}
v___jp_4188_:
{
lean_object* v___y_4201_; uint8_t v___y_4202_; 
lean_inc_ref(v___y_4194_);
{
struct lean_results_1 _res = l_Lean_Environment_AddConstAsyncResult_commitConst(v___y_4197_, v___y_4194_, v___y_4199_, v___y_4200_);
v___y_4201_ = _res.v0;
v___y_4202_ = _res.v1;
}
if (v___y_4202_ == 0)
{
lean_object* v___y_4203_; uint8_t v___y_4204_; lean_object* v___x_4205_; lean_object* v___x_4206_; uint8_t v___x_4207_; 
lean_dec(v___y_4201_);
lean_dec(v___y_4198_);
lean_inc_ref(v___y_4192_);
{
struct lean_results_1 _res = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_4192_, v___y_4191_);
v___y_4203_ = _res.v0;
v___y_4204_ = _res.v1;
}
lean_dec(v___y_4203_);
v___x_4205_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_4195_);
v___x_4206_ = l_Lean_Elab_async;
v___x_4207_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v___x_4205_, v___x_4206_);
lean_dec_ref(v___x_4205_);
if (v___x_4207_ == 0)
{
lean_object* v___y_4208_; uint8_t v___y_4209_; lean_object* v___y_4210_; uint8_t v___y_4211_; 
lean_dec_ref(v___y_4193_);
lean_dec_ref(v___y_4190_);
{
struct lean_results_1 _res = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_4194_, v___y_4191_);
v___y_4208_ = _res.v0;
v___y_4209_ = _res.v1;
}
lean_dec(v___y_4208_);
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_4165_, v___y_4195_, v___y_4191_);
v___y_4210_ = _res.v0;
v___y_4211_ = _res.v1;
}
if (v___y_4211_ == 0)
{
lean_object* v___x_4212_; lean_object* v___x_4213_; 
lean_inc(v___y_4210_);
v___x_4212_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4212_, 0, v___y_4210_);
v___x_4213_ = lean_apply_2(v___y_4196_, v___x_4212_, lean_box(0));
if (lean_ptr_tag(v___x_4213_) == 0)
{
lean_object* v___y_4214_; uint8_t v___y_4215_; uint8_t v_tag_4216_; 
lean_dec_ref_known(v___x_4213_, 1);
{
struct lean_results_1 _res = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_4192_, v___y_4191_);
v___y_4214_ = _res.v0;
v___y_4215_ = _res.v1;
}
lean_dec(v___y_4214_);
v_tag_4216_ = 0;
struct lean_results_1 _res = {v___y_4210_, v_tag_4216_};
return _res;
}
else
{
lean_object* v_a_4217_; 
lean_dec(v___y_4210_);
v_a_4217_ = lean_ctor_get(v___x_4213_, 0);
lean_inc(v_a_4217_);
lean_dec_ref_known(v___x_4213_, 1);
v___y_4178_ = v___y_4191_;
v___y_4179_ = v___y_4192_;
v_a_4180_ = v_a_4217_;
goto v___jp_4177_;
}
}
else
{
lean_object* v___x_4218_; lean_object* v___x_4219_; 
v___x_4218_ = lean_box(0);
v___x_4219_ = lean_apply_2(v___y_4196_, v___x_4218_, lean_box(0));
if (lean_ptr_tag(v___x_4219_) == 0)
{
lean_dec_ref_known(v___x_4219_, 1);
v___y_4178_ = v___y_4191_;
v___y_4179_ = v___y_4192_;
v_a_4180_ = v___y_4210_;
goto v___jp_4177_;
}
else
{
lean_object* v_a_4220_; 
lean_dec(v___y_4210_);
v_a_4220_ = lean_ctor_get(v___x_4219_, 0);
lean_inc(v_a_4220_);
lean_dec_ref_known(v___x_4219_, 1);
v___y_4178_ = v___y_4191_;
v___y_4179_ = v___y_4192_;
v_a_4180_ = v_a_4220_;
goto v___jp_4177_;
}
}
}
else
{
lean_object* v___x_4221_; lean_object* v___x_4222_; lean_object* v___x_4223_; lean_object* v___x_4224_; lean_object* v___x_4225_; lean_object* v___y_4226_; uint8_t v___y_4227_; 
lean_dec_ref(v___y_4196_);
lean_dec_ref(v___y_4194_);
lean_dec_ref(v___y_4192_);
lean_dec(v_decl_4165_);
v___x_4221_ = l_IO_CancelToken_new();
v___x_4222_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4222_, 0, v___x_4221_);
v___x_4223_ = lean_unsigned_to_nat(0u);
v___x_4224_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__1));
v___x_4225_ = l_Lean_Name_toString(v___x_4224_, v___y_4189_);
lean_inc_ref(v___x_4222_);
{
struct lean_results_1 _res = l_Lean_Core_wrapAsyncAsSnapshot___redArg(v___y_4190_, v___x_4222_, v___x_4225_, v___y_4195_, v___y_4191_);
v___y_4226_ = _res.v0;
v___y_4227_ = _res.v1;
}
if (v___y_4227_ == 0)
{
lean_object* v_checked_4228_; lean_object* v___x_4229_; lean_object* v___x_4230_; lean_object* v___x_4231_; lean_object* v___x_4232_; 
v_checked_4228_ = lean_ctor_get(v___y_4193_, 2);
lean_inc_ref(v_checked_4228_);
lean_dec_ref(v___y_4193_);
v___x_4229_ = lean_io_map_task(v___y_4226_, v_checked_4228_, v___x_4223_, v_hasTrace_4187_);
v___x_4230_ = lean_box(0);
v___x_4231_ = lean_box(2);
v___x_4232_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_4232_, 0, v___x_4230_);
lean_ctor_set(v___x_4232_, 1, v___x_4231_);
lean_ctor_set(v___x_4232_, 2, v___x_4222_);
lean_ctor_set(v___x_4232_, 3, v___x_4229_);
return l_Lean_Core_logSnapshotTask___redArg(v___x_4232_, v___y_4191_);
}
else
{
uint8_t v_tag_4235_; 
lean_dec_ref_known(v___x_4222_, 1);
lean_dec_ref(v___y_4193_);
v_tag_4235_ = 1;
struct lean_results_1 _res = {v___y_4226_, v_tag_4235_};
return _res;
}
}
}
else
{
lean_object* v___x_4236_; lean_object* v___x_4237_; lean_object* v___x_4238_; lean_object* v___x_4239_; uint8_t v_tag_4240_; 
lean_dec_ref(v___y_4196_);
lean_dec_ref(v___y_4194_);
lean_dec_ref(v___y_4193_);
lean_dec_ref(v___y_4192_);
lean_dec_ref(v___y_4190_);
lean_dec(v_decl_4165_);
v___x_4236_ = lean_io_error_to_string(v___y_4201_);
v___x_4237_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4237_, 0, v___x_4236_);
v___x_4238_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4238_, 0, v___x_4237_);
v___x_4239_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4239_, 0, v___y_4198_);
lean_ctor_set(v___x_4239_, 1, v___x_4238_);
v_tag_4240_ = 1;
struct lean_results_1 _res = {v___x_4239_, v_tag_4240_};
return _res;
}
}
v___jp_4241_:
{
lean_object* v_ref_4250_; uint8_t v___x_4251_; lean_object* v___y_4252_; uint8_t v___y_4253_; 
v_ref_4250_ = lean_ctor_get(v___y_4246_, 2);
v___x_4251_ = 1;
lean_inc_ref(v___y_4248_);
{
struct lean_results_1 _res = l_Lean_Environment_addConstAsync(v___y_4248_, v___y_4245_, v___y_4244_, v___y_4249_, v_hasTrace_4187_, v___x_4251_);
v___y_4252_ = _res.v0;
v___y_4253_ = _res.v1;
}
if (v___y_4253_ == 0)
{
lean_object* v_mainEnv_4254_; lean_object* v_asyncEnv_4255_; lean_object* v___f_4256_; lean_object* v___f_4257_; lean_object* v___x_4258_; 
v_mainEnv_4254_ = lean_ctor_get(v___y_4252_, 0);
lean_inc_ref(v_mainEnv_4254_);
v_asyncEnv_4255_ = lean_ctor_get(v___y_4252_, 1);
lean_inc_ref_n(v_asyncEnv_4255_, 2);
lean_inc(v_ref_4250_);
lean_inc_n(v___y_4252_, 2);
lean_inc(v___y_4242_);
v___f_4256_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__0___boxed), 5, 3);
lean_closure_set(v___f_4256_, 0, v___y_4242_);
lean_closure_set(v___f_4256_, 1, v___y_4252_);
lean_closure_set(v___f_4256_, 2, v_ref_4250_);
lean_inc(v_decl_4165_);
v___f_4257_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__2___boxed), 7, 3);
lean_closure_set(v___f_4257_, 0, v___y_4252_);
lean_closure_set(v___f_4257_, 1, v_asyncEnv_4255_);
lean_closure_set(v___f_4257_, 2, v_decl_4165_);
v___x_4258_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4258_, 0, v___y_4243_);
if (!lean_is_scalar(v___y_4247_))
{
lean_inc(v_ref_4250_);
v___y_4189_ = v___x_4251_;
v___y_4190_ = v___f_4257_;
v___y_4191_ = v___y_4242_;
v___y_4192_ = v_mainEnv_4254_;
v___y_4193_ = v___y_4248_;
v___y_4194_ = v_asyncEnv_4255_;
v___y_4195_ = v___y_4246_;
v___y_4196_ = v___f_4256_;
v___y_4197_ = v___y_4252_;
v___y_4198_ = v_ref_4250_;
v___y_4199_ = v___x_4258_;
v___y_4200_ = v___y_4247_;
goto v___jp_4188_;
}
else
{
lean_inc_ref(v___x_4258_);
lean_inc(v_ref_4250_);
v___y_4189_ = v___x_4251_;
v___y_4190_ = v___f_4257_;
v___y_4191_ = v___y_4242_;
v___y_4192_ = v_mainEnv_4254_;
v___y_4193_ = v___y_4248_;
v___y_4194_ = v_asyncEnv_4255_;
v___y_4195_ = v___y_4246_;
v___y_4196_ = v___f_4256_;
v___y_4197_ = v___y_4252_;
v___y_4198_ = v_ref_4250_;
v___y_4199_ = v___x_4258_;
v___y_4200_ = v___x_4258_;
goto v___jp_4188_;
}
}
else
{
lean_object* v___x_4259_; lean_object* v___x_4260_; lean_object* v___x_4261_; lean_object* v___x_4262_; uint8_t v_tag_4263_; 
lean_dec_ref(v___y_4248_);
lean_dec(v___y_4247_);
lean_dec_ref(v___y_4243_);
lean_dec(v_decl_4165_);
v___x_4259_ = lean_io_error_to_string(v___y_4252_);
v___x_4260_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4260_, 0, v___x_4259_);
v___x_4261_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4261_, 0, v___x_4260_);
lean_inc(v_ref_4250_);
v___x_4262_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4262_, 0, v_ref_4250_);
lean_ctor_set(v___x_4262_, 1, v___x_4261_);
v_tag_4263_ = 1;
struct lean_results_1 _res = {v___x_4262_, v_tag_4263_};
return _res;
}
}
v___jp_4264_:
{
lean_object* v___x_4271_; 
v___x_4271_ = lean_st_ref_get(v___y_4270_);
if (!lean_is_scalar(v_exportedInfo_x3f_4268_))
{
lean_object* v_env_4274_; lean_object* v_val_4275_; uint8_t v___x_4276_; lean_object* v___x_4277_; lean_object* v___x_4278_; 
v_env_4274_ = lean_ctor_get(v___x_4271_, 0);
lean_inc_ref(v_env_4274_);
lean_dec(v___x_4271_);
v_val_4275_ = lean_ctor_get(v_exportedInfo_x3f_4268_, 0);
v___x_4276_ = l_Lean_ConstantKind_ofConstantInfo(v_val_4275_);
v___x_4277_ = lean_box(v___x_4276_);
v___x_4278_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4278_, 0, v___x_4277_);
v___y_4242_ = v___y_4270_;
v___y_4243_ = v___y_4265_;
v___y_4244_ = v___y_4267_;
v___y_4245_ = v___y_4266_;
v___y_4246_ = v___y_4269_;
v___y_4247_ = v_exportedInfo_x3f_4268_;
v___y_4248_ = v_env_4274_;
v___y_4249_ = v___x_4278_;
goto v___jp_4241_;
}
else
{
lean_object* v_env_4272_; lean_object* v___x_4273_; 
v_env_4272_ = lean_ctor_get(v___x_4271_, 0);
lean_inc_ref(v_env_4272_);
lean_dec(v___x_4271_);
v___x_4273_ = lean_box(0);
v___y_4242_ = v___y_4270_;
v___y_4243_ = v___y_4265_;
v___y_4244_ = v___y_4267_;
v___y_4245_ = v___y_4266_;
v___y_4246_ = v___y_4269_;
v___y_4247_ = v_exportedInfo_x3f_4268_;
v___y_4248_ = v_env_4272_;
v___y_4249_ = v___x_4273_;
goto v___jp_4241_;
}
}
v___jp_4279_:
{
lean_object* v___x_4285_; 
lean_inc_ref(v___y_4280_);
v___x_4285_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4285_, 0, v___y_4280_);
v___y_4265_ = v___y_4280_;
v___y_4266_ = v___y_4281_;
v___y_4267_ = v___y_4282_;
v_exportedInfo_x3f_4268_ = v___x_4285_;
v___y_4269_ = v___y_4283_;
v___y_4270_ = v___y_4284_;
goto v___jp_4264_;
}
v___jp_4286_:
{
lean_object* v___x_4292_; 
lean_inc_ref(v___y_4287_);
v___x_4292_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4292_, 0, v___y_4287_);
v___y_4265_ = v___y_4287_;
v___y_4266_ = v___y_4288_;
v___y_4267_ = v___y_4289_;
v_exportedInfo_x3f_4268_ = v___x_4292_;
v___y_4269_ = v___y_4290_;
v___y_4270_ = v___y_4291_;
goto v___jp_4264_;
}
v___jp_4294_:
{
lean_object* v___x_4299_; uint8_t v___x_4300_; 
v___x_4299_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0, &l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0);
v___x_4300_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4297_, v_options_4296_, v___x_4299_);
if (v___x_4300_ == 0)
{
return l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_4165_, v___y_4295_, v___y_4298_);
}
else
{
lean_object* v___x_4303_; lean_object* v___y_4304_; uint8_t v___y_4305_; 
v___x_4303_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4___closed__1, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4___closed__1_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4___closed__1);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4293_, v___x_4303_, v___y_4295_, v___y_4298_);
v___y_4304_ = _res.v0;
v___y_4305_ = _res.v1;
}
if (v___y_4305_ == 0)
{
lean_dec(v___y_4304_);
return l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_4165_, v___y_4295_, v___y_4298_);
}
else
{
lean_dec(v_decl_4165_);
struct lean_results_1 _res = {v___y_4304_, v___y_4305_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___boxed(lean_object* v_decl_5136_, lean_object* v_forceExpose_5137_, lean_object* v_a_5138_, lean_object* v_a_5139_, lean_object* v_a_5140_){
_start:
{
uint8_t v_forceExpose_boxed_5141_; lean_object* v_res_5142_; 
v_forceExpose_boxed_5141_ = lean_unbox(v_forceExpose_5137_);
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_addDeclCore(v_decl_5136_, v_forceExpose_boxed_5141_, v_a_5138_, v_a_5139_);
v_res_5142_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5142_, 0, _res.v0);
}
lean_dec(v_a_5139_);
lean_dec_ref(v_a_5138_);
return v_res_5142_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3(lean_object* v_opt_5143_, lean_object* v___y_5144_, lean_object* v___y_5145_){
_start:
{
return l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3___redArg(v_opt_5143_, v___y_5144_);
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3___boxed(lean_object* v_opt_5149_, lean_object* v___y_5150_, lean_object* v___y_5151_, lean_object* v___y_5152_){
_start:
{
lean_object* v_res_5153_; 
{
struct lean_results_1 _res = l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3(v_opt_5149_, v___y_5150_, v___y_5151_);
v_res_5153_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5153_, 0, _res.v0);
}
lean_dec(v___y_5151_);
lean_dec_ref(v___y_5150_);
lean_dec_ref(v_opt_5149_);
return v_res_5153_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_addDecl_spec__0(lean_object* v_x_5154_, lean_object* v_x_5155_, lean_object* v___y_5156_, lean_object* v___y_5157_){
_start:
{
if (!lean_is_scalar(v_x_5154_))
{
lean_object* v_head_5161_; lean_object* v_tail_5162_; lean_object* v___x_5164_; uint8_t v_isShared_5165_; uint8_t v_isSharedCheck_5174_; 
v_head_5161_ = lean_ctor_get(v_x_5154_, 0);
v_tail_5162_ = lean_ctor_get(v_x_5154_, 1);
v_isSharedCheck_5174_ = !lean_is_exclusive(v_x_5154_);
if (v_isSharedCheck_5174_ == 0)
{
v___x_5164_ = v_x_5154_;
v_isShared_5165_ = v_isSharedCheck_5174_;
goto v_resetjp_5163_;
}
else
{
lean_inc(v_tail_5162_);
lean_inc(v_head_5161_);
lean_dec(v_x_5154_);
v___x_5164_ = lean_box(0);
v_isShared_5165_ = v_isSharedCheck_5174_;
goto v_resetjp_5163_;
}
v_resetjp_5163_:
{
lean_object* v___y_5166_; uint8_t v___y_5167_; 
{
struct lean_results_1 _res = l_Lean_snapshotEnvLinterOptions(v_head_5161_, v___y_5156_, v___y_5157_);
v___y_5166_ = _res.v0;
v___y_5167_ = _res.v1;
}
if (v___y_5167_ == 0)
{
lean_object* v___x_5169_; 
if (v_isShared_5165_ == 0)
{
lean_ctor_set(v___x_5164_, 1, v_x_5155_);
lean_ctor_set(v___x_5164_, 0, v___y_5166_);
v___x_5169_ = v___x_5164_;
goto v_reusejp_5168_;
}
else
{
lean_object* v_reuseFailAlloc_5172_; 
v_reuseFailAlloc_5172_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5172_, 0, v___y_5166_);
lean_ctor_set(v_reuseFailAlloc_5172_, 1, v_x_5155_);
v___x_5169_ = v_reuseFailAlloc_5172_;
goto v_reusejp_5168_;
}
v_reusejp_5168_:
{
v_x_5154_ = v_tail_5162_;
v_x_5155_ = v___x_5169_;
goto _start;
}
}
else
{
uint8_t v_tag_5173_; 
lean_del_object(v___x_5164_);
lean_dec(v_tail_5162_);
lean_dec(v_x_5155_);
v_tag_5173_ = 1;
struct lean_results_1 _res = {v___y_5166_, v_tag_5173_};
return _res;
}
}
}
else
{
lean_object* v___x_5159_; uint8_t v_tag_5160_; 
v___x_5159_ = l_List_reverse___redArg(v_x_5155_);
v_tag_5160_ = 0;
struct lean_results_1 _res = {v___x_5159_, v_tag_5160_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_addDecl_spec__0___boxed(lean_object* v_x_5175_, lean_object* v_x_5176_, lean_object* v___y_5177_, lean_object* v___y_5178_, lean_object* v___y_5179_){
_start:
{
lean_object* v_res_5180_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_addDecl_spec__0(v_x_5175_, v_x_5176_, v___y_5177_, v___y_5178_);
v_res_5180_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5180_, 0, _res.v0);
}
lean_dec(v___y_5178_);
lean_dec_ref(v___y_5177_);
return v_res_5180_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addDecl(lean_object* v_decl_5181_, uint8_t v_forceExpose_5182_, lean_object* v_a_5183_, lean_object* v_a_5184_){
_start:
{
lean_object* v___y_5186_; uint8_t v___y_5187_; 
lean_inc(v_decl_5181_);
{
struct lean_results_1 _res = l___private_Lean_AddDecl_0__Lean_addDeclCore(v_decl_5181_, v_forceExpose_5182_, v_a_5183_, v_a_5184_);
v___y_5186_ = _res.v0;
v___y_5187_ = _res.v1;
}
if (v___y_5187_ == 0)
{
lean_object* v___x_5188_; lean_object* v___x_5189_; lean_object* v___x_5190_; lean_object* v___y_5191_; uint8_t v___y_5192_; 
lean_dec(v___y_5186_);
v___x_5188_ = l_Lean_Declaration_getTopLevelNames(v_decl_5181_);
v___x_5189_ = lean_box(0);
v___x_5190_ = lean_box(0);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_addDecl_spec__0(v___x_5188_, v___x_5189_, v_a_5183_, v_a_5184_);
v___y_5191_ = _res.v0;
v___y_5192_ = _res.v1;
}
if (v___y_5192_ == 0)
{
uint8_t v_tag_5193_; 
lean_dec(v___y_5191_);
v_tag_5193_ = 0;
struct lean_results_1 _res = {v___x_5190_, v_tag_5193_};
return _res;
}
else
{
uint8_t v_tag_5194_; 
v_tag_5194_ = 1;
struct lean_results_1 _res = {v___y_5191_, v_tag_5194_};
return _res;
}
}
else
{
lean_dec(v_decl_5181_);
struct lean_results_1 _res = {v___y_5186_, v___y_5187_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_addDecl___boxed(lean_object* v_decl_5195_, lean_object* v_forceExpose_5196_, lean_object* v_a_5197_, lean_object* v_a_5198_, lean_object* v_a_5199_){
_start:
{
uint8_t v_forceExpose_boxed_5200_; lean_object* v_res_5201_; 
v_forceExpose_boxed_5200_ = lean_unbox(v_forceExpose_5196_);
{
struct lean_results_1 _res = l_Lean_addDecl(v_decl_5195_, v_forceExpose_boxed_5200_, v_a_5197_, v_a_5198_);
v_res_5201_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5201_, 0, _res.v0);
}
lean_dec(v_a_5198_);
lean_dec_ref(v_a_5197_);
return v_res_5201_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_addAndCompile_spec__0___redArg(lean_object* v_as_x27_5202_, lean_object* v_b_5203_, lean_object* v___y_5204_){
_start:
{
if (!lean_is_scalar(v_as_x27_5202_))
{
lean_object* v_head_5207_; lean_object* v_tail_5208_; lean_object* v___x_5209_; lean_object* v___x_5210_; lean_object* v_env_5211_; lean_object* v_nextMacroScope_5212_; lean_object* v_ngen_5213_; lean_object* v_auxDeclNGen_5214_; lean_object* v_traceState_5215_; lean_object* v_recordedDeps_5216_; lean_object* v_messages_5217_; lean_object* v_infoState_5218_; lean_object* v_snapshotTasks_5219_; lean_object* v___x_5221_; uint8_t v_isShared_5222_; uint8_t v_isSharedCheck_5231_; 
v_head_5207_ = lean_ctor_get(v_as_x27_5202_, 0);
v_tail_5208_ = lean_ctor_get(v_as_x27_5202_, 1);
v___x_5209_ = lean_box(0);
v___x_5210_ = lean_st_ref_take(v___y_5204_);
v_env_5211_ = lean_ctor_get(v___x_5210_, 0);
v_nextMacroScope_5212_ = lean_ctor_get(v___x_5210_, 1);
v_ngen_5213_ = lean_ctor_get(v___x_5210_, 2);
v_auxDeclNGen_5214_ = lean_ctor_get(v___x_5210_, 3);
v_traceState_5215_ = lean_ctor_get(v___x_5210_, 4);
v_recordedDeps_5216_ = lean_ctor_get(v___x_5210_, 6);
v_messages_5217_ = lean_ctor_get(v___x_5210_, 7);
v_infoState_5218_ = lean_ctor_get(v___x_5210_, 8);
v_snapshotTasks_5219_ = lean_ctor_get(v___x_5210_, 9);
v_isSharedCheck_5231_ = !lean_is_exclusive(v___x_5210_);
if (v_isSharedCheck_5231_ == 0)
{
lean_object* v_unused_5232_; 
v_unused_5232_ = lean_ctor_get(v___x_5210_, 5);
lean_dec(v_unused_5232_);
v___x_5221_ = v___x_5210_;
v_isShared_5222_ = v_isSharedCheck_5231_;
goto v_resetjp_5220_;
}
else
{
lean_inc(v_snapshotTasks_5219_);
lean_inc(v_infoState_5218_);
lean_inc(v_messages_5217_);
lean_inc(v_recordedDeps_5216_);
lean_inc(v_traceState_5215_);
lean_inc(v_auxDeclNGen_5214_);
lean_inc(v_ngen_5213_);
lean_inc(v_nextMacroScope_5212_);
lean_inc(v_env_5211_);
lean_dec(v___x_5210_);
v___x_5221_ = lean_box(0);
v_isShared_5222_ = v_isSharedCheck_5231_;
goto v_resetjp_5220_;
}
v_resetjp_5220_:
{
lean_object* v___x_5223_; lean_object* v___x_5224_; lean_object* v___x_5226_; 
lean_inc(v_head_5207_);
v___x_5223_ = l_Lean_markMeta(v_env_5211_, v_head_5207_);
v___x_5224_ = lean_obj_once(&l_Lean_snapshotEnvLinterOptions___closed__2, &l_Lean_snapshotEnvLinterOptions___closed__2_once, _init_l_Lean_snapshotEnvLinterOptions___closed__2);
if (v_isShared_5222_ == 0)
{
lean_ctor_set(v___x_5221_, 5, v___x_5224_);
lean_ctor_set(v___x_5221_, 0, v___x_5223_);
v___x_5226_ = v___x_5221_;
goto v_reusejp_5225_;
}
else
{
lean_object* v_reuseFailAlloc_5230_; 
v_reuseFailAlloc_5230_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_5230_, 0, v___x_5223_);
lean_ctor_set(v_reuseFailAlloc_5230_, 1, v_nextMacroScope_5212_);
lean_ctor_set(v_reuseFailAlloc_5230_, 2, v_ngen_5213_);
lean_ctor_set(v_reuseFailAlloc_5230_, 3, v_auxDeclNGen_5214_);
lean_ctor_set(v_reuseFailAlloc_5230_, 4, v_traceState_5215_);
lean_ctor_set(v_reuseFailAlloc_5230_, 5, v___x_5224_);
lean_ctor_set(v_reuseFailAlloc_5230_, 6, v_recordedDeps_5216_);
lean_ctor_set(v_reuseFailAlloc_5230_, 7, v_messages_5217_);
lean_ctor_set(v_reuseFailAlloc_5230_, 8, v_infoState_5218_);
lean_ctor_set(v_reuseFailAlloc_5230_, 9, v_snapshotTasks_5219_);
v___x_5226_ = v_reuseFailAlloc_5230_;
goto v_reusejp_5225_;
}
v_reusejp_5225_:
{
lean_object* v___x_5227_; 
v___x_5227_ = lean_st_ref_put(v___y_5204_, v___x_5226_);
v_as_x27_5202_ = v_tail_5208_;
v_b_5203_ = v___x_5209_;
goto _start;
}
}
}
else
{
uint8_t v_tag_5206_; 
v_tag_5206_ = 0;
struct lean_results_1 _res = {v_b_5203_, v_tag_5206_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_addAndCompile_spec__0___redArg___boxed(lean_object* v_as_x27_5233_, lean_object* v_b_5234_, lean_object* v___y_5235_, lean_object* v___y_5236_){
_start:
{
lean_object* v_res_5237_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_addAndCompile_spec__0___redArg(v_as_x27_5233_, v_b_5234_, v___y_5235_);
v_res_5237_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5237_, 0, _res.v0);
}
lean_dec(v___y_5235_);
lean_dec(v_as_x27_5233_);
return v_res_5237_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addAndCompile(lean_object* v_decl_5238_, uint8_t v_logCompileErrors_5239_, uint8_t v_markMeta_5240_, lean_object* v_a_5241_, lean_object* v_a_5242_){
_start:
{
uint8_t v___x_5244_; lean_object* v___y_5245_; uint8_t v___y_5246_; 
v___x_5244_ = 0;
lean_inc(v_decl_5238_);
{
struct lean_results_1 _res = l_Lean_addDecl(v_decl_5238_, v___x_5244_, v_a_5241_, v_a_5242_);
v___y_5245_ = _res.v0;
v___y_5246_ = _res.v1;
}
if (v___y_5246_ == 0)
{
lean_dec(v___y_5245_);
if (v_markMeta_5240_ == 0)
{
return l_Lean_compileDecl(v_decl_5238_, v_logCompileErrors_5239_, v_a_5241_, v_a_5242_);
}
else
{
lean_object* v___x_5249_; lean_object* v___x_5250_; lean_object* v___y_5251_; uint8_t v___y_5252_; 
lean_inc(v_decl_5238_);
v___x_5249_ = l_Lean_Declaration_getNames(v_decl_5238_);
v___x_5250_ = lean_box(0);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_addAndCompile_spec__0___redArg(v___x_5249_, v___x_5250_, v_a_5242_);
v___y_5251_ = _res.v0;
v___y_5252_ = _res.v1;
}
lean_dec(v___x_5249_);
lean_dec(v___y_5251_);
return l_Lean_compileDecl(v_decl_5238_, v_logCompileErrors_5239_, v_a_5241_, v_a_5242_);
}
}
else
{
lean_dec(v_decl_5238_);
struct lean_results_1 _res = {v___y_5245_, v___y_5246_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_addAndCompile___boxed(lean_object* v_decl_5255_, lean_object* v_logCompileErrors_5256_, lean_object* v_markMeta_5257_, lean_object* v_a_5258_, lean_object* v_a_5259_, lean_object* v_a_5260_){
_start:
{
uint8_t v_logCompileErrors_boxed_5261_; uint8_t v_markMeta_boxed_5262_; lean_object* v_res_5263_; 
v_logCompileErrors_boxed_5261_ = lean_unbox(v_logCompileErrors_5256_);
v_markMeta_boxed_5262_ = lean_unbox(v_markMeta_5257_);
{
struct lean_results_1 _res = l_Lean_addAndCompile(v_decl_5255_, v_logCompileErrors_boxed_5261_, v_markMeta_boxed_5262_, v_a_5258_, v_a_5259_);
v_res_5263_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5263_, 0, _res.v0);
}
lean_dec(v_a_5259_);
lean_dec_ref(v_a_5258_);
return v_res_5263_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_addAndCompile_spec__0(lean_object* v_as_5264_, lean_object* v_as_x27_5265_, lean_object* v_b_5266_, lean_object* v_a_5267_, lean_object* v___y_5268_, lean_object* v___y_5269_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_addAndCompile_spec__0___redArg(v_as_x27_5265_, v_b_5266_, v___y_5269_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_addAndCompile_spec__0___boxed(lean_object* v_as_5273_, lean_object* v_as_x27_5274_, lean_object* v_b_5275_, lean_object* v_a_5276_, lean_object* v___y_5277_, lean_object* v___y_5278_, lean_object* v___y_5279_){
_start:
{
lean_object* v_res_5280_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_addAndCompile_spec__0(v_as_5273_, v_as_x27_5274_, v_b_5275_, v_a_5276_, v___y_5277_, v___y_5278_);
v_res_5280_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5280_, 0, _res.v0);
}
lean_dec(v___y_5278_);
lean_dec_ref(v___y_5277_);
lean_dec(v_as_x27_5274_);
lean_dec(v_as_5273_);
return v_res_5280_;
}
}
lean_object* runtime_initialize_Lean_Meta_Sorry(uint8_t builtin);
lean_object* runtime_initialize_Lean_Util_CollectAxioms(uint8_t builtin);
lean_object* runtime_initialize_Lean_OriginalConstKind(uint8_t builtin);
lean_object* runtime_initialize_Lean_AutoDecl(uint8_t builtin);
lean_object* runtime_initialize_Lean_Linter_Init(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_MetaAttr(uint8_t builtin);
lean_object* runtime_initialize_Lean_Util_RecDepth(uint8_t builtin);
lean_object* runtime_initialize_Lean_Util_FoldConsts(uint8_t builtin);
lean_object* runtime_initialize_Lean_OriginalConstKind(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_AddDecl(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Sorry(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_CollectAxioms(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_OriginalConstKind(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_AutoDecl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Linter_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_MetaAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_RecDepth(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_FoldConsts(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_OriginalConstKind(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_warn_sorry = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_warn_sorry);
lean_dec_ref(res);
res = l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_2905870216____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_trustEvalAsAxioms = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_trustEvalAsAxioms);
lean_dec_ref(res);
res = l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_nativeComputationRefExt = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_nativeComputationRefExt);
lean_dec_ref(res);
res = l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_AddDecl(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Sorry(uint8_t builtin);
lean_object* initialize_Lean_Util_CollectAxioms(uint8_t builtin);
lean_object* initialize_Lean_OriginalConstKind(uint8_t builtin);
lean_object* initialize_Lean_AutoDecl(uint8_t builtin);
lean_object* initialize_Lean_Linter_Init(uint8_t builtin);
lean_object* initialize_Lean_Compiler_MetaAttr(uint8_t builtin);
lean_object* initialize_Lean_Util_RecDepth(uint8_t builtin);
lean_object* initialize_Lean_Util_FoldConsts(uint8_t builtin);
lean_object* initialize_Lean_OriginalConstKind(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_AddDecl(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Sorry(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Util_CollectAxioms(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_OriginalConstKind(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_AutoDecl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Linter_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_MetaAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Util_RecDepth(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Util_FoldConsts(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_OriginalConstKind(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_AddDecl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_AddDecl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_AddDecl(builtin);
}
#ifdef __cplusplus
}
#endif
