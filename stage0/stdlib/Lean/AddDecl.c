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
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Environment_addDeclCore(lean_object*, size_t, size_t, lean_object*, lean_object*, uint8_t);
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
lean_object* l_Lean_registerEnvExtension___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_privateToUserName(lean_object*);
uint8_t l_Lean_Name_isPrefixOf(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* l_Lean_MessageData_ofSyntax(lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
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
lean_object* l_Lean_profileitIOUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Environment_AddConstAsyncResult_commitCheckEnv(lean_object*, lean_object*);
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
lean_object* l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
extern lean_object* l_Lean_Linter_linterSetsExt;
uint8_t l_Lean_Linter_getLinterValue(lean_object*, lean_object*);
lean_object* l_Lean_Environment_AddConstAsyncResult_commitConst(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_async;
lean_object* l_IO_CancelToken_new();
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
lean_object* l_Lean_Core_wrapAsyncAsSnapshot___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_io_map_task(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Core_logSnapshotTask___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Environment_addConstAsync(lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, uint8_t);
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
lean_object* l_Lean_isAutoDeclOrPrivate__Internal___redArg(lean_object*, lean_object*);
extern lean_object* l_Lean_Linter_envLinterSnapshotExt;
lean_object* l_Lean_markMeta(lean_object*, lean_object*);
lean_object* l_Lean_compileDecl(lean_object*, uint8_t, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Kernel_Environment_addDecl(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Kernel_Environment_addDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_Environment_addDeclAux(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_Environment_addDeclAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_snapshotEnvLinterOptions_spec__1___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_snapshotEnvLinterOptions_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_snapshotEnvLinterOptions_spec__0_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_snapshotEnvLinterOptions_spec__0_spec__0___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_snapshotEnvLinterOptions_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_snapshotEnvLinterOptions_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00Lean_snapshotEnvLinterOptions_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00Lean_snapshotEnvLinterOptions_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_snapshotEnvLinterOptions___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_snapshotEnvLinterOptions___closed__0;
static lean_once_cell_t l_Lean_snapshotEnvLinterOptions___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_snapshotEnvLinterOptions___closed__1;
static lean_once_cell_t l_Lean_snapshotEnvLinterOptions___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_snapshotEnvLinterOptions___closed__2;
LEAN_EXPORT lean_object* l_Lean_snapshotEnvLinterOptions(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_snapshotEnvLinterOptions___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_snapshotEnvLinterOptions_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_snapshotEnvLinterOptions_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_snapshotEnvLinterOptions_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_snapshotEnvLinterOptions_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_AddDecl_0__Lean_isNamespaceName(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_isNamespaceName___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_registerNamePrefixes_go(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_registerNamePrefixes(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_warn_sorry;
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_warnIfUsesSorry_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_warnIfUsesSorry_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_Lean_warnIfUsesSorry___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_warnIfUsesSorry_spec__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_warnIfUsesSorry_spec__5___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_warnIfUsesSorry_spec__5___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_warnIfUsesSorry_spec__5(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_warnIfUsesSorry_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11_spec__17___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11_spec__17___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23_spec__25___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23_spec__25___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23_spec__25___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23_spec__25___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27_spec__30___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14_spec__25___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14_spec__25___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14_spec__25(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14_spec__25___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___closed__0;
static lean_once_cell_t l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___closed__1;
static lean_once_cell_t l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___closed__2;
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_warnIfUsesSorry(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23_spec__25(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23_spec__25___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27_spec__30(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_2905870216____hygCtx___hyg_4_();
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
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_initFn___lam__0_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2_(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_initFn___lam__0_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2____boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_AddDecl_0__Lean_initFn___closed__0_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_AddDecl_0__Lean_initFn___lam__0_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2____boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))} };
static const lean_object* l___private_Lean_AddDecl_0__Lean_initFn___closed__0_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__0_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_AddDecl_0__Lean_initFn___closed__1_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "nativeComputationRefExt"};
static const lean_object* l___private_Lean_AddDecl_0__Lean_initFn___closed__1_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__1_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_AddDecl_0__Lean_initFn___closed__2_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__5_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_AddDecl_0__Lean_initFn___closed__2_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__2_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__1_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(106, 85, 4, 206, 214, 217, 253, 82)}};
static const lean_object* l___private_Lean_AddDecl_0__Lean_initFn___closed__2_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_initFn___closed__2_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2__value;
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2_();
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
LEAN_EXPORT lean_object* l_Lean_logErrorAt___at___00Lean_checkTrustEvalAsAxioms_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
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
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__6;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "the axioms "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__7 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__7_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__8;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "the axiom "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__9 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__9_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__10;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00Lean_checkTrustEvalAsAxioms_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00Lean_checkTrustEvalAsAxioms_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_any___at___00Lean_checkTrustEvalAsAxioms_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_any___at___00Lean_checkTrustEvalAsAxioms_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_checkTrustEvalAsAxioms_spec__0(lean_object*, lean_object*);
static const lean_array_object l_Lean_checkTrustEvalAsAxioms___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_checkTrustEvalAsAxioms___closed__0 = (const lean_object*)&l_Lean_checkTrustEvalAsAxioms___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_checkTrustEvalAsAxioms(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_checkTrustEvalAsAxioms___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_recordOriginalConstKind(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_recordOriginalConstKind___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3___redArg();
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___redArg(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__0(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "typechecking declarations "};
static const lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__0___closed__0 = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__0___closed__0_value;
static lean_once_cell_t l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__0___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__2_spec__4(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__3___redArg(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__4(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__4___boxed(lean_object*);
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "<exception thrown while producing trace node message>"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__0 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__0_value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0___closed__7_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0 = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "type checking"};
static const lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___closed__0 = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___closed__0_value;
static const lean_string_object l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Kernel"};
static const lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___closed__1 = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___closed__1_value;
static const lean_ctor_object l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___closed__1_value),LEAN_SCALAR_PTR_LITERAL(213, 59, 86, 63, 192, 192, 9, 44)}};
static const lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___closed__2 = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___closed__2_value;
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "adding declarations "};
static const lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__3___closed__0 = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__3___closed__0_value;
static lean_once_cell_t l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__3___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 53, .m_capacity = 53, .m_length = 52, .m_data = "no matching async adding rules, adding synchronously"};
static const lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4___closed__0 = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4___closed__0_value;
static lean_once_cell_t l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3___redArg(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "exporting definition "};
static const lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__0 = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__0_value;
static lean_once_cell_t l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1;
static const lean_string_object l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = " as axiom"};
static const lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__2 = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__2_value;
static lean_once_cell_t l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__7(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__14(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__11(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_addDecl_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_addDecl_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addDecl(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_addAndCompile_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_addAndCompile_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addAndCompile(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addAndCompile___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_addAndCompile_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Kernel_Environment_addDecl(lean_object* v_env_39_, lean_object* v_opts_40_, lean_object* v_decl_41_, lean_object* v_cancelTk_x3f_42_){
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
return v___x_48_;
}
else
{
lean_object* v___x_49_; 
v___x_49_ = lean_add_decl_without_checking(v_env_39_, v_decl_41_);
return v___x_49_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Kernel_Environment_addDecl___boxed(lean_object* v_env_50_, lean_object* v_opts_51_, lean_object* v_decl_52_, lean_object* v_cancelTk_x3f_53_){
_start:
{
lean_object* v_res_54_; 
v_res_54_ = l_Lean_Kernel_Environment_addDecl(v_env_50_, v_opts_51_, v_decl_52_, v_cancelTk_x3f_53_);
lean_dec(v_cancelTk_x3f_53_);
lean_dec(v_decl_52_);
lean_dec_ref(v_opts_51_);
return v_res_54_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_Environment_addDeclAux(lean_object* v_env_55_, lean_object* v_opts_56_, lean_object* v_decl_57_, lean_object* v_cancelTk_x3f_58_){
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
uint8_t v___x_64_; lean_object* v___x_65_; 
v___x_64_ = 1;
v___x_65_ = l_Lean_Environment_addDeclCore(v_env_55_, v___x_60_, v___x_61_, v_decl_57_, v_cancelTk_x3f_58_, v___x_64_);
return v___x_65_;
}
else
{
uint8_t v___x_66_; lean_object* v___x_67_; 
v___x_66_ = 0;
v___x_67_ = l_Lean_Environment_addDeclCore(v_env_55_, v___x_60_, v___x_61_, v_decl_57_, v_cancelTk_x3f_58_, v___x_66_);
return v___x_67_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_Environment_addDeclAux___boxed(lean_object* v_env_68_, lean_object* v_opts_69_, lean_object* v_decl_70_, lean_object* v_cancelTk_x3f_71_){
_start:
{
lean_object* v_res_72_; 
v_res_72_ = l___private_Lean_AddDecl_0__Lean_Environment_addDeclAux(v_env_68_, v_opts_69_, v_decl_70_, v_cancelTk_x3f_71_);
lean_dec(v_cancelTk_x3f_71_);
lean_dec(v_decl_70_);
lean_dec_ref(v_opts_69_);
return v_res_72_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_snapshotEnvLinterOptions_spec__1___redArg(lean_object* v_a_73_, lean_object* v_as_74_, size_t v_sz_75_, size_t v_i_76_, lean_object* v_b_77_){
_start:
{
uint8_t v___x_79_; 
v___x_79_ = lean_usize_dec_lt(v_i_76_, v_sz_75_);
if (v___x_79_ == 0)
{
lean_object* v___x_80_; 
v___x_80_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_80_, 0, v_b_77_);
return v___x_80_;
}
else
{
lean_object* v_a_81_; lean_object* v_name_82_; uint8_t v___x_83_; lean_object* v___x_84_; lean_object* v___x_85_; size_t v___x_86_; size_t v___x_87_; 
v_a_81_ = lean_array_uget_borrowed(v_as_74_, v_i_76_);
v_name_82_ = lean_ctor_get(v_a_81_, 0);
v___x_83_ = l_Lean_Linter_getLinterValue(v_a_81_, v_a_73_);
v___x_84_ = lean_box(v___x_83_);
lean_inc(v_name_82_);
v___x_85_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_name_82_, v___x_84_, v_b_77_);
v___x_86_ = ((size_t)1ULL);
v___x_87_ = lean_usize_add(v_i_76_, v___x_86_);
v_i_76_ = v___x_87_;
v_b_77_ = v___x_85_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_snapshotEnvLinterOptions_spec__1___redArg___boxed(lean_object* v_a_89_, lean_object* v_as_90_, lean_object* v_sz_91_, lean_object* v_i_92_, lean_object* v_b_93_, lean_object* v___y_94_){
_start:
{
size_t v_sz_boxed_95_; size_t v_i_boxed_96_; lean_object* v_res_97_; 
v_sz_boxed_95_ = lean_unbox_usize(v_sz_91_);
lean_dec(v_sz_91_);
v_i_boxed_96_ = lean_unbox_usize(v_i_92_);
lean_dec(v_i_92_);
v_res_97_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_snapshotEnvLinterOptions_spec__1___redArg(v_a_89_, v_as_90_, v_sz_boxed_95_, v_i_boxed_96_, v_b_93_);
lean_dec_ref(v_as_90_);
lean_dec_ref(v_a_89_);
return v_res_97_;
}
}
static lean_object* _init_l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_snapshotEnvLinterOptions_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_98_; lean_object* v___x_99_; 
v___x_98_ = l_Lean_Linter_instInhabitedLinterSetsState_default;
v___x_99_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_98_);
return v___x_99_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_snapshotEnvLinterOptions_spec__0_spec__0___redArg(lean_object* v_o_100_, lean_object* v___y_101_){
_start:
{
lean_object* v___x_103_; lean_object* v_env_104_; lean_object* v___x_105_; lean_object* v_toEnvExtension_106_; lean_object* v_asyncMode_107_; lean_object* v___x_108_; uint8_t v___x_109_; lean_object* v___x_110_; lean_object* v___x_111_; lean_object* v_state_112_; lean_object* v_merged_113_; lean_object* v___x_115_; uint8_t v_isShared_116_; uint8_t v_isSharedCheck_121_; 
v___x_103_ = lean_st_ref_get(v___y_101_);
v_env_104_ = lean_ctor_get(v___x_103_, 0);
lean_inc_ref(v_env_104_);
lean_dec(v___x_103_);
v___x_105_ = l_Lean_Linter_linterSetsExt;
v_toEnvExtension_106_ = lean_ctor_get(v___x_105_, 0);
v_asyncMode_107_ = lean_ctor_get(v_toEnvExtension_106_, 2);
v___x_108_ = lean_box(0);
v___x_109_ = 0;
v___x_110_ = lean_obj_once(&l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_snapshotEnvLinterOptions_spec__0_spec__0___redArg___closed__0, &l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_snapshotEnvLinterOptions_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_snapshotEnvLinterOptions_spec__0_spec__0___redArg___closed__0);
v___x_111_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_110_, v_toEnvExtension_106_, v_env_104_, v_asyncMode_107_, v___x_108_, v___x_109_);
lean_dec_ref(v_env_104_);
v_state_112_ = lean_ctor_get(v___x_111_, 1);
lean_inc(v_state_112_);
lean_dec(v___x_111_);
v_merged_113_ = lean_ctor_get(v_state_112_, 0);
v_isSharedCheck_121_ = !lean_is_exclusive(v_state_112_);
if (v_isSharedCheck_121_ == 0)
{
lean_object* v_unused_122_; 
v_unused_122_ = lean_ctor_get(v_state_112_, 1);
lean_dec(v_unused_122_);
v___x_115_ = v_state_112_;
v_isShared_116_ = v_isSharedCheck_121_;
goto v_resetjp_114_;
}
else
{
lean_inc(v_merged_113_);
lean_dec(v_state_112_);
v___x_115_ = lean_box(0);
v_isShared_116_ = v_isSharedCheck_121_;
goto v_resetjp_114_;
}
v_resetjp_114_:
{
lean_object* v___x_118_; 
if (v_isShared_116_ == 0)
{
lean_ctor_set(v___x_115_, 1, v_merged_113_);
lean_ctor_set(v___x_115_, 0, v_o_100_);
v___x_118_ = v___x_115_;
goto v_reusejp_117_;
}
else
{
lean_object* v_reuseFailAlloc_120_; 
v_reuseFailAlloc_120_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_120_, 0, v_o_100_);
lean_ctor_set(v_reuseFailAlloc_120_, 1, v_merged_113_);
v___x_118_ = v_reuseFailAlloc_120_;
goto v_reusejp_117_;
}
v_reusejp_117_:
{
lean_object* v___x_119_; 
v___x_119_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_119_, 0, v___x_118_);
return v___x_119_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_snapshotEnvLinterOptions_spec__0_spec__0___redArg___boxed(lean_object* v_o_123_, lean_object* v___y_124_, lean_object* v___y_125_){
_start:
{
lean_object* v_res_126_; 
v_res_126_ = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_snapshotEnvLinterOptions_spec__0_spec__0___redArg(v_o_123_, v___y_124_);
lean_dec(v___y_124_);
return v_res_126_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00Lean_snapshotEnvLinterOptions_spec__0(lean_object* v___y_127_, lean_object* v___y_128_){
_start:
{
lean_object* v___x_130_; lean_object* v___x_131_; 
v___x_130_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_127_);
v___x_131_ = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_snapshotEnvLinterOptions_spec__0_spec__0___redArg(v___x_130_, v___y_128_);
return v___x_131_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00Lean_snapshotEnvLinterOptions_spec__0___boxed(lean_object* v___y_132_, lean_object* v___y_133_, lean_object* v___y_134_){
_start:
{
lean_object* v_res_135_; 
v_res_135_ = l_Lean_Linter_getLinterOptions___at___00Lean_snapshotEnvLinterOptions_spec__0(v___y_132_, v___y_133_);
lean_dec(v___y_133_);
lean_dec_ref(v___y_132_);
return v_res_135_;
}
}
static lean_object* _init_l_Lean_snapshotEnvLinterOptions___closed__0(void){
_start:
{
lean_object* v___x_136_; 
v___x_136_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_136_;
}
}
static lean_object* _init_l_Lean_snapshotEnvLinterOptions___closed__1(void){
_start:
{
lean_object* v___x_137_; lean_object* v___x_138_; 
v___x_137_ = lean_obj_once(&l_Lean_snapshotEnvLinterOptions___closed__0, &l_Lean_snapshotEnvLinterOptions___closed__0_once, _init_l_Lean_snapshotEnvLinterOptions___closed__0);
v___x_138_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_138_, 0, v___x_137_);
return v___x_138_;
}
}
static lean_object* _init_l_Lean_snapshotEnvLinterOptions___closed__2(void){
_start:
{
lean_object* v___x_139_; lean_object* v___x_140_; 
v___x_139_ = lean_obj_once(&l_Lean_snapshotEnvLinterOptions___closed__1, &l_Lean_snapshotEnvLinterOptions___closed__1_once, _init_l_Lean_snapshotEnvLinterOptions___closed__1);
v___x_140_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_140_, 0, v___x_139_);
lean_ctor_set(v___x_140_, 1, v___x_139_);
return v___x_140_;
}
}
LEAN_EXPORT lean_object* l_Lean_snapshotEnvLinterOptions(lean_object* v_declName_141_, lean_object* v_a_142_, lean_object* v_a_143_){
_start:
{
lean_object* v___x_145_; lean_object* v___x_146_; lean_object* v___x_147_; lean_object* v___x_148_; uint8_t v___x_149_; 
v___x_145_ = l_Lean_Linter_envLinterOptionsRef;
v___x_146_ = lean_st_ref_get(v___x_145_);
v___x_147_ = lean_array_get_size(v___x_146_);
v___x_148_ = lean_unsigned_to_nat(0u);
v___x_149_ = lean_nat_dec_eq(v___x_147_, v___x_148_);
if (v___x_149_ == 0)
{
lean_object* v___x_150_; lean_object* v_a_151_; lean_object* v___x_152_; 
v___x_150_ = l_Lean_Linter_getLinterOptions___at___00Lean_snapshotEnvLinterOptions_spec__0(v_a_142_, v_a_143_);
v_a_151_ = lean_ctor_get(v___x_150_, 0);
lean_inc(v_a_151_);
lean_dec_ref(v___x_150_);
lean_inc(v_declName_141_);
v___x_152_ = l_Lean_isAutoDeclOrPrivate__Internal___redArg(v_declName_141_, v_a_143_);
if (lean_ptr_tag(v___x_152_) == 0)
{
lean_object* v_a_153_; lean_object* v___x_155_; uint8_t v_isShared_156_; uint8_t v_isSharedCheck_206_; 
v_a_153_ = lean_ctor_get(v___x_152_, 0);
v_isSharedCheck_206_ = !lean_is_exclusive(v___x_152_);
if (v_isSharedCheck_206_ == 0)
{
v___x_155_ = v___x_152_;
v_isShared_156_ = v_isSharedCheck_206_;
goto v_resetjp_154_;
}
else
{
lean_inc(v_a_153_);
lean_dec(v___x_152_);
v___x_155_ = lean_box(0);
v_isShared_156_ = v_isSharedCheck_206_;
goto v_resetjp_154_;
}
v_resetjp_154_:
{
uint8_t v___x_157_; 
v___x_157_ = lean_unbox(v_a_153_);
if (v___x_157_ == 0)
{
lean_object* v___x_158_; size_t v_sz_159_; size_t v___x_160_; lean_object* v___x_161_; 
lean_del_object(v___x_155_);
v___x_158_ = lean_box(1);
v_sz_159_ = lean_array_size(v___x_146_);
v___x_160_ = ((size_t)0ULL);
v___x_161_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_snapshotEnvLinterOptions_spec__1___redArg(v_a_151_, v___x_146_, v_sz_159_, v___x_160_, v___x_158_);
lean_dec(v___x_146_);
lean_dec(v_a_151_);
if (lean_ptr_tag(v___x_161_) == 0)
{
lean_object* v_a_162_; lean_object* v___x_164_; uint8_t v_isShared_165_; uint8_t v_isSharedCheck_193_; 
v_a_162_ = lean_ctor_get(v___x_161_, 0);
v_isSharedCheck_193_ = !lean_is_exclusive(v___x_161_);
if (v_isSharedCheck_193_ == 0)
{
v___x_164_ = v___x_161_;
v_isShared_165_ = v_isSharedCheck_193_;
goto v_resetjp_163_;
}
else
{
lean_inc(v_a_162_);
lean_dec(v___x_161_);
v___x_164_ = lean_box(0);
v_isShared_165_ = v_isSharedCheck_193_;
goto v_resetjp_163_;
}
v_resetjp_163_:
{
lean_object* v___x_166_; lean_object* v_env_167_; lean_object* v_nextMacroScope_168_; lean_object* v_ngen_169_; lean_object* v_auxDeclNGen_170_; lean_object* v_traceState_171_; lean_object* v_recordedDeps_172_; lean_object* v_messages_173_; lean_object* v_infoState_174_; lean_object* v_snapshotTasks_175_; lean_object* v___x_177_; uint8_t v_isShared_178_; uint8_t v_isSharedCheck_191_; 
v___x_166_ = lean_st_ref_take(v_a_143_);
v_env_167_ = lean_ctor_get(v___x_166_, 0);
v_nextMacroScope_168_ = lean_ctor_get(v___x_166_, 1);
v_ngen_169_ = lean_ctor_get(v___x_166_, 2);
v_auxDeclNGen_170_ = lean_ctor_get(v___x_166_, 3);
v_traceState_171_ = lean_ctor_get(v___x_166_, 4);
v_recordedDeps_172_ = lean_ctor_get(v___x_166_, 6);
v_messages_173_ = lean_ctor_get(v___x_166_, 7);
v_infoState_174_ = lean_ctor_get(v___x_166_, 8);
v_snapshotTasks_175_ = lean_ctor_get(v___x_166_, 9);
v_isSharedCheck_191_ = !lean_is_exclusive(v___x_166_);
if (v_isSharedCheck_191_ == 0)
{
lean_object* v_unused_192_; 
v_unused_192_ = lean_ctor_get(v___x_166_, 5);
lean_dec(v_unused_192_);
v___x_177_ = v___x_166_;
v_isShared_178_ = v_isSharedCheck_191_;
goto v_resetjp_176_;
}
else
{
lean_inc(v_snapshotTasks_175_);
lean_inc(v_infoState_174_);
lean_inc(v_messages_173_);
lean_inc(v_recordedDeps_172_);
lean_inc(v_traceState_171_);
lean_inc(v_auxDeclNGen_170_);
lean_inc(v_ngen_169_);
lean_inc(v_nextMacroScope_168_);
lean_inc(v_env_167_);
lean_dec(v___x_166_);
v___x_177_ = lean_box(0);
v_isShared_178_ = v_isSharedCheck_191_;
goto v_resetjp_176_;
}
v_resetjp_176_:
{
lean_object* v___x_179_; lean_object* v___x_180_; uint8_t v___x_181_; lean_object* v___x_182_; lean_object* v___x_183_; lean_object* v___x_185_; 
v___x_179_ = lean_box(0);
v___x_180_ = l_Lean_Linter_envLinterSnapshotExt;
v___x_181_ = lean_unbox(v_a_153_);
lean_dec(v_a_153_);
v___x_182_ = l_Lean_MapDeclarationExtension_insert___redArg(v___x_180_, v_env_167_, v_declName_141_, v_a_162_, v___x_181_);
v___x_183_ = lean_obj_once(&l_Lean_snapshotEnvLinterOptions___closed__2, &l_Lean_snapshotEnvLinterOptions___closed__2_once, _init_l_Lean_snapshotEnvLinterOptions___closed__2);
if (v_isShared_178_ == 0)
{
lean_ctor_set(v___x_177_, 5, v___x_183_);
lean_ctor_set(v___x_177_, 0, v___x_182_);
v___x_185_ = v___x_177_;
goto v_reusejp_184_;
}
else
{
lean_object* v_reuseFailAlloc_190_; 
v_reuseFailAlloc_190_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_190_, 0, v___x_182_);
lean_ctor_set(v_reuseFailAlloc_190_, 1, v_nextMacroScope_168_);
lean_ctor_set(v_reuseFailAlloc_190_, 2, v_ngen_169_);
lean_ctor_set(v_reuseFailAlloc_190_, 3, v_auxDeclNGen_170_);
lean_ctor_set(v_reuseFailAlloc_190_, 4, v_traceState_171_);
lean_ctor_set(v_reuseFailAlloc_190_, 5, v___x_183_);
lean_ctor_set(v_reuseFailAlloc_190_, 6, v_recordedDeps_172_);
lean_ctor_set(v_reuseFailAlloc_190_, 7, v_messages_173_);
lean_ctor_set(v_reuseFailAlloc_190_, 8, v_infoState_174_);
lean_ctor_set(v_reuseFailAlloc_190_, 9, v_snapshotTasks_175_);
v___x_185_ = v_reuseFailAlloc_190_;
goto v_reusejp_184_;
}
v_reusejp_184_:
{
lean_object* v___x_186_; lean_object* v___x_188_; 
v___x_186_ = lean_st_ref_put(v_a_143_, v___x_185_);
if (v_isShared_165_ == 0)
{
lean_ctor_set(v___x_164_, 0, v___x_179_);
v___x_188_ = v___x_164_;
goto v_reusejp_187_;
}
else
{
lean_object* v_reuseFailAlloc_189_; 
v_reuseFailAlloc_189_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_189_, 0, v___x_179_);
v___x_188_ = v_reuseFailAlloc_189_;
goto v_reusejp_187_;
}
v_reusejp_187_:
{
return v___x_188_;
}
}
}
}
}
else
{
lean_object* v_a_194_; lean_object* v___x_196_; uint8_t v_isShared_197_; uint8_t v_isSharedCheck_201_; 
lean_dec(v_a_153_);
lean_dec(v_declName_141_);
v_a_194_ = lean_ctor_get(v___x_161_, 0);
v_isSharedCheck_201_ = !lean_is_exclusive(v___x_161_);
if (v_isSharedCheck_201_ == 0)
{
v___x_196_ = v___x_161_;
v_isShared_197_ = v_isSharedCheck_201_;
goto v_resetjp_195_;
}
else
{
lean_inc(v_a_194_);
lean_dec(v___x_161_);
v___x_196_ = lean_box(0);
v_isShared_197_ = v_isSharedCheck_201_;
goto v_resetjp_195_;
}
v_resetjp_195_:
{
lean_object* v___x_199_; 
if (v_isShared_197_ == 0)
{
v___x_199_ = v___x_196_;
goto v_reusejp_198_;
}
else
{
lean_object* v_reuseFailAlloc_200_; 
v_reuseFailAlloc_200_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_200_, 0, v_a_194_);
v___x_199_ = v_reuseFailAlloc_200_;
goto v_reusejp_198_;
}
v_reusejp_198_:
{
return v___x_199_;
}
}
}
}
else
{
lean_object* v___x_202_; lean_object* v___x_204_; 
lean_dec(v_a_153_);
lean_dec(v_a_151_);
lean_dec(v___x_146_);
lean_dec(v_declName_141_);
v___x_202_ = lean_box(0);
if (v_isShared_156_ == 0)
{
lean_ctor_set(v___x_155_, 0, v___x_202_);
v___x_204_ = v___x_155_;
goto v_reusejp_203_;
}
else
{
lean_object* v_reuseFailAlloc_205_; 
v_reuseFailAlloc_205_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_205_, 0, v___x_202_);
v___x_204_ = v_reuseFailAlloc_205_;
goto v_reusejp_203_;
}
v_reusejp_203_:
{
return v___x_204_;
}
}
}
}
else
{
lean_object* v_a_207_; lean_object* v___x_209_; uint8_t v_isShared_210_; uint8_t v_isSharedCheck_214_; 
lean_dec(v_a_151_);
lean_dec(v___x_146_);
lean_dec(v_declName_141_);
v_a_207_ = lean_ctor_get(v___x_152_, 0);
v_isSharedCheck_214_ = !lean_is_exclusive(v___x_152_);
if (v_isSharedCheck_214_ == 0)
{
v___x_209_ = v___x_152_;
v_isShared_210_ = v_isSharedCheck_214_;
goto v_resetjp_208_;
}
else
{
lean_inc(v_a_207_);
lean_dec(v___x_152_);
v___x_209_ = lean_box(0);
v_isShared_210_ = v_isSharedCheck_214_;
goto v_resetjp_208_;
}
v_resetjp_208_:
{
lean_object* v___x_212_; 
if (v_isShared_210_ == 0)
{
v___x_212_ = v___x_209_;
goto v_reusejp_211_;
}
else
{
lean_object* v_reuseFailAlloc_213_; 
v_reuseFailAlloc_213_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_213_, 0, v_a_207_);
v___x_212_ = v_reuseFailAlloc_213_;
goto v_reusejp_211_;
}
v_reusejp_211_:
{
return v___x_212_;
}
}
}
}
else
{
lean_object* v___x_215_; lean_object* v___x_216_; 
lean_dec(v___x_146_);
lean_dec(v_declName_141_);
v___x_215_ = lean_box(0);
v___x_216_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_216_, 0, v___x_215_);
return v___x_216_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_snapshotEnvLinterOptions___boxed(lean_object* v_declName_217_, lean_object* v_a_218_, lean_object* v_a_219_, lean_object* v_a_220_){
_start:
{
lean_object* v_res_221_; 
v_res_221_ = l_Lean_snapshotEnvLinterOptions(v_declName_217_, v_a_218_, v_a_219_);
lean_dec(v_a_219_);
lean_dec_ref(v_a_218_);
return v_res_221_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_snapshotEnvLinterOptions_spec__0_spec__0(lean_object* v_o_222_, lean_object* v___y_223_, lean_object* v___y_224_){
_start:
{
lean_object* v___x_226_; 
v___x_226_ = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_snapshotEnvLinterOptions_spec__0_spec__0___redArg(v_o_222_, v___y_224_);
return v___x_226_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_snapshotEnvLinterOptions_spec__0_spec__0___boxed(lean_object* v_o_227_, lean_object* v___y_228_, lean_object* v___y_229_, lean_object* v___y_230_){
_start:
{
lean_object* v_res_231_; 
v_res_231_ = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_snapshotEnvLinterOptions_spec__0_spec__0(v_o_227_, v___y_228_, v___y_229_);
lean_dec(v___y_229_);
lean_dec_ref(v___y_228_);
return v_res_231_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_snapshotEnvLinterOptions_spec__1(lean_object* v_a_232_, lean_object* v_as_233_, size_t v_sz_234_, size_t v_i_235_, lean_object* v_b_236_, lean_object* v___y_237_, lean_object* v___y_238_){
_start:
{
lean_object* v___x_240_; 
v___x_240_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_snapshotEnvLinterOptions_spec__1___redArg(v_a_232_, v_as_233_, v_sz_234_, v_i_235_, v_b_236_);
return v___x_240_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_snapshotEnvLinterOptions_spec__1___boxed(lean_object* v_a_241_, lean_object* v_as_242_, lean_object* v_sz_243_, lean_object* v_i_244_, lean_object* v_b_245_, lean_object* v___y_246_, lean_object* v___y_247_, lean_object* v___y_248_){
_start:
{
size_t v_sz_boxed_249_; size_t v_i_boxed_250_; lean_object* v_res_251_; 
v_sz_boxed_249_ = lean_unbox_usize(v_sz_243_);
lean_dec(v_sz_243_);
v_i_boxed_250_ = lean_unbox_usize(v_i_244_);
lean_dec(v_i_244_);
v_res_251_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_snapshotEnvLinterOptions_spec__1(v_a_241_, v_as_242_, v_sz_boxed_249_, v_i_boxed_250_, v_b_245_, v___y_246_, v___y_247_);
lean_dec(v___y_247_);
lean_dec_ref(v___y_246_);
lean_dec_ref(v_as_242_);
lean_dec_ref(v_a_241_);
return v_res_251_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_AddDecl_0__Lean_isNamespaceName(lean_object* v_x_252_){
_start:
{
if (lean_obj_tag(v_x_252_) == 1)
{
lean_object* v_pre_253_; 
v_pre_253_ = lean_ctor_get(v_x_252_, 0);
if (lean_obj_tag(v_pre_253_) == 0)
{
uint8_t v___x_254_; 
v___x_254_ = 1;
return v___x_254_;
}
else
{
v_x_252_ = v_pre_253_;
goto _start;
}
}
else
{
uint8_t v___x_256_; 
v___x_256_ = 0;
return v___x_256_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_isNamespaceName___boxed(lean_object* v_x_257_){
_start:
{
uint8_t v_res_258_; lean_object* v_r_259_; 
v_res_258_ = l___private_Lean_AddDecl_0__Lean_isNamespaceName(v_x_257_);
lean_dec(v_x_257_);
v_r_259_ = lean_box(v_res_258_);
return v_r_259_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_registerNamePrefixes_go(lean_object* v_env_260_, lean_object* v_x_261_){
_start:
{
if (lean_obj_tag(v_x_261_) == 1)
{
lean_object* v_pre_262_; uint8_t v___x_263_; 
v_pre_262_ = lean_ctor_get(v_x_261_, 0);
lean_inc(v_pre_262_);
lean_dec_ref_known(v_x_261_, 2);
v___x_263_ = l___private_Lean_AddDecl_0__Lean_isNamespaceName(v_pre_262_);
if (v___x_263_ == 0)
{
lean_dec(v_pre_262_);
return v_env_260_;
}
else
{
lean_object* v___x_264_; 
lean_inc(v_pre_262_);
v___x_264_ = l_Lean_Environment_registerNamespace(v_env_260_, v_pre_262_);
v_env_260_ = v___x_264_;
v_x_261_ = v_pre_262_;
goto _start;
}
}
else
{
lean_dec(v_x_261_);
return v_env_260_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_registerNamePrefixes(lean_object* v_env_266_, lean_object* v_name_267_){
_start:
{
lean_object* v_name_268_; uint32_t v___y_270_; 
v_name_268_ = l_Lean_privateToUserName(v_name_267_);
if (lean_obj_tag(v_name_268_) == 1)
{
lean_object* v_str_274_; lean_object* v___x_275_; lean_object* v___x_276_; uint8_t v_decide_277_; 
v_str_274_ = lean_ctor_get(v_name_268_, 1);
v___x_275_ = lean_unsigned_to_nat(0u);
v___x_276_ = lean_string_utf8_byte_size(v_str_274_);
v_decide_277_ = lean_nat_dec_eq(v___x_275_, v___x_276_);
if (v_decide_277_ == 0)
{
uint32_t v___x_278_; 
v___x_278_ = lean_string_utf8_get_fast(v_str_274_, v___x_275_);
v___y_270_ = v___x_278_;
goto v___jp_269_;
}
else
{
uint32_t v___x_279_; 
v___x_279_ = 65;
v___y_270_ = v___x_279_;
goto v___jp_269_;
}
}
else
{
lean_dec(v_name_268_);
return v_env_266_;
}
v___jp_269_:
{
uint32_t v___x_271_; uint8_t v___x_272_; 
v___x_271_ = 95;
v___x_272_ = lean_uint32_dec_eq(v___y_270_, v___x_271_);
if (v___x_272_ == 0)
{
lean_object* v___x_273_; 
v___x_273_ = l___private_Lean_AddDecl_0__Lean_registerNamePrefixes_go(v_env_266_, v_name_268_);
return v___x_273_;
}
else
{
lean_dec(v_name_268_);
return v_env_266_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4__spec__0(lean_object* v_name_280_, lean_object* v_decl_281_, lean_object* v_ref_282_){
_start:
{
lean_object* v_defValue_284_; lean_object* v_descr_285_; lean_object* v_deprecation_x3f_286_; lean_object* v___x_287_; uint8_t v___x_288_; lean_object* v___x_289_; lean_object* v___x_290_; 
v_defValue_284_ = lean_ctor_get(v_decl_281_, 0);
v_descr_285_ = lean_ctor_get(v_decl_281_, 1);
v_deprecation_x3f_286_ = lean_ctor_get(v_decl_281_, 2);
v___x_287_ = lean_alloc_ctor(1, 0, 1);
v___x_288_ = lean_unbox(v_defValue_284_);
lean_ctor_set_uint8(v___x_287_, 0, v___x_288_);
lean_inc(v_deprecation_x3f_286_);
lean_inc_ref(v_descr_285_);
lean_inc_n(v_name_280_, 2);
v___x_289_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_289_, 0, v_name_280_);
lean_ctor_set(v___x_289_, 1, v_ref_282_);
lean_ctor_set(v___x_289_, 2, v___x_287_);
lean_ctor_set(v___x_289_, 3, v_descr_285_);
lean_ctor_set(v___x_289_, 4, v_deprecation_x3f_286_);
v___x_290_ = lean_register_option(v_name_280_, v___x_289_);
if (lean_ptr_tag(v___x_290_) == 0)
{
lean_object* v___x_292_; uint8_t v_isShared_293_; uint8_t v_isSharedCheck_298_; 
v_isSharedCheck_298_ = !lean_is_exclusive(v___x_290_);
if (v_isSharedCheck_298_ == 0)
{
lean_object* v_unused_299_; 
v_unused_299_ = lean_ctor_get(v___x_290_, 0);
lean_dec(v_unused_299_);
v___x_292_ = v___x_290_;
v_isShared_293_ = v_isSharedCheck_298_;
goto v_resetjp_291_;
}
else
{
lean_dec(v___x_290_);
v___x_292_ = lean_box(0);
v_isShared_293_ = v_isSharedCheck_298_;
goto v_resetjp_291_;
}
v_resetjp_291_:
{
lean_object* v___x_294_; lean_object* v___x_296_; 
lean_inc(v_defValue_284_);
v___x_294_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_294_, 0, v_name_280_);
lean_ctor_set(v___x_294_, 1, v_defValue_284_);
if (v_isShared_293_ == 0)
{
lean_ctor_set(v___x_292_, 0, v___x_294_);
v___x_296_ = v___x_292_;
goto v_reusejp_295_;
}
else
{
lean_object* v_reuseFailAlloc_297_; 
v_reuseFailAlloc_297_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_297_, 0, v___x_294_);
v___x_296_ = v_reuseFailAlloc_297_;
goto v_reusejp_295_;
}
v_reusejp_295_:
{
return v___x_296_;
}
}
}
else
{
lean_object* v_a_300_; lean_object* v___x_302_; uint8_t v_isShared_303_; uint8_t v_isSharedCheck_307_; 
lean_dec(v_name_280_);
v_a_300_ = lean_ctor_get(v___x_290_, 0);
v_isSharedCheck_307_ = !lean_is_exclusive(v___x_290_);
if (v_isSharedCheck_307_ == 0)
{
v___x_302_ = v___x_290_;
v_isShared_303_ = v_isSharedCheck_307_;
goto v_resetjp_301_;
}
else
{
lean_inc(v_a_300_);
lean_dec(v___x_290_);
v___x_302_ = lean_box(0);
v_isShared_303_ = v_isSharedCheck_307_;
goto v_resetjp_301_;
}
v_resetjp_301_:
{
lean_object* v___x_305_; 
if (v_isShared_303_ == 0)
{
v___x_305_ = v___x_302_;
goto v_reusejp_304_;
}
else
{
lean_object* v_reuseFailAlloc_306_; 
v_reuseFailAlloc_306_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_306_, 0, v_a_300_);
v___x_305_ = v_reuseFailAlloc_306_;
goto v_reusejp_304_;
}
v_reusejp_304_:
{
return v___x_305_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_308_, lean_object* v_decl_309_, lean_object* v_ref_310_, lean_object* v_a_311_){
_start:
{
lean_object* v_res_312_; 
v_res_312_ = l_Lean_Option_register___at___00__private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4__spec__0(v_name_308_, v_decl_309_, v_ref_310_);
lean_dec_ref(v_decl_309_);
return v_res_312_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_330_; lean_object* v___x_331_; lean_object* v___x_332_; lean_object* v___x_333_; 
v___x_330_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_initFn___closed__2_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4_));
v___x_331_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_initFn___closed__4_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4_));
v___x_332_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_initFn___closed__6_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4_));
v___x_333_ = l_Lean_Option_register___at___00__private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4__spec__0(v___x_330_, v___x_331_, v___x_332_);
return v___x_333_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4____boxed(lean_object* v_a_334_){
_start:
{
lean_object* v_res_335_; 
v_res_335_ = l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4_();
return v_res_335_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_warnIfUsesSorry_spec__0(lean_object* v_msgData_336_, lean_object* v___y_337_, lean_object* v___y_338_, lean_object* v___y_339_, lean_object* v___y_340_){
_start:
{
lean_object* v___x_342_; lean_object* v_env_343_; uint8_t v___x_344_; lean_object* v_env_345_; lean_object* v___x_346_; lean_object* v_toCold_347_; lean_object* v_mctx_348_; lean_object* v_lctx_349_; lean_object* v_options_350_; lean_object* v___x_351_; lean_object* v___x_352_; lean_object* v___x_353_; 
v___x_342_ = lean_st_ref_get(v___y_340_);
v_env_343_ = lean_ctor_get(v___x_342_, 0);
lean_inc_ref(v_env_343_);
lean_dec(v___x_342_);
v___x_344_ = 0;
v_env_345_ = l_Lean_Environment_setRecordingDeps(v_env_343_, v___x_344_);
v___x_346_ = lean_st_ref_get(v___y_338_);
v_toCold_347_ = lean_ctor_get(v___y_339_, 0);
v_mctx_348_ = lean_ctor_get(v___x_346_, 0);
lean_inc_ref(v_mctx_348_);
lean_dec(v___x_346_);
v_lctx_349_ = lean_ctor_get(v___y_337_, 2);
v_options_350_ = lean_ctor_get(v_toCold_347_, 2);
lean_inc_ref(v_options_350_);
lean_inc_ref(v_lctx_349_);
v___x_351_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_351_, 0, v_env_345_);
lean_ctor_set(v___x_351_, 1, v_mctx_348_);
lean_ctor_set(v___x_351_, 2, v_lctx_349_);
lean_ctor_set(v___x_351_, 3, v_options_350_);
v___x_352_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_352_, 0, v___x_351_);
lean_ctor_set(v___x_352_, 1, v_msgData_336_);
v___x_353_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_353_, 0, v___x_352_);
return v___x_353_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_warnIfUsesSorry_spec__0___boxed(lean_object* v_msgData_354_, lean_object* v___y_355_, lean_object* v___y_356_, lean_object* v___y_357_, lean_object* v___y_358_, lean_object* v___y_359_){
_start:
{
lean_object* v_res_360_; 
v_res_360_ = l_Lean_addMessageContextFull___at___00Lean_warnIfUsesSorry_spec__0(v_msgData_354_, v___y_355_, v___y_356_, v___y_357_, v___y_358_);
lean_dec(v___y_358_);
lean_dec_ref(v___y_357_);
lean_dec(v___y_356_);
lean_dec_ref(v___y_355_);
return v_res_360_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_361_; lean_object* v___x_362_; 
v___x_361_ = lean_obj_once(&l_Lean_snapshotEnvLinterOptions___closed__0, &l_Lean_snapshotEnvLinterOptions___closed__0_once, _init_l_Lean_snapshotEnvLinterOptions___closed__0);
v___x_362_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_362_, 0, v___x_361_);
return v___x_362_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___redArg(){
_start:
{
lean_object* v___x_364_; 
v___x_364_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___redArg___closed__0);
return v___x_364_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___redArg___boxed(lean_object* v___dummy_365_){
_start:
{
lean_object* v_res_366_; 
v_res_366_ = l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___redArg();
return v_res_366_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___closed__0(void){
_start:
{
lean_object* v___x_367_; 
v___x_367_ = l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___redArg();
return v___x_367_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2(lean_object* v_00_u03b2_368_){
_start:
{
lean_object* v___x_369_; 
v___x_369_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___closed__0);
return v___x_369_;
}
}
LEAN_EXPORT lean_object* l_Lean_warnIfUsesSorry___lam__0(lean_object* v_s_370_, lean_object* v___y_371_, lean_object* v___y_372_, lean_object* v___y_373_, lean_object* v___y_374_, lean_object* v___y_375_){
_start:
{
lean_object* v___x_377_; lean_object* v___x_378_; lean_object* v_a_379_; lean_object* v___x_381_; uint8_t v_isShared_382_; uint8_t v_isSharedCheck_393_; 
lean_inc_ref(v_s_370_);
v___x_377_ = l_Lean_MessageData_ofExpr(v_s_370_);
v___x_378_ = l_Lean_addMessageContextFull___at___00Lean_warnIfUsesSorry_spec__0(v___x_377_, v___y_372_, v___y_373_, v___y_374_, v___y_375_);
v_a_379_ = lean_ctor_get(v___x_378_, 0);
v_isSharedCheck_393_ = !lean_is_exclusive(v___x_378_);
if (v_isSharedCheck_393_ == 0)
{
v___x_381_ = v___x_378_;
v_isShared_382_ = v_isSharedCheck_393_;
goto v_resetjp_380_;
}
else
{
lean_inc(v_a_379_);
lean_dec(v___x_378_);
v___x_381_ = lean_box(0);
v_isShared_382_ = v_isSharedCheck_393_;
goto v_resetjp_380_;
}
v_resetjp_380_:
{
lean_object* v___x_383_; lean_object* v___x_384_; uint8_t v___x_385_; lean_object* v___x_386_; lean_object* v___x_387_; lean_object* v___x_388_; lean_object* v___x_389_; lean_object* v___x_391_; 
v___x_383_ = lean_st_ref_take(v___y_371_);
v___x_384_ = lean_box(0);
v___x_385_ = l_Lean_Expr_isSyntheticSorry(v_s_370_);
lean_dec_ref(v_s_370_);
v___x_386_ = lean_box(v___x_385_);
v___x_387_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_387_, 0, v___x_386_);
lean_ctor_set(v___x_387_, 1, v_a_379_);
v___x_388_ = lean_array_push(v___x_383_, v___x_387_);
v___x_389_ = lean_st_ref_put(v___y_371_, v___x_388_);
if (v_isShared_382_ == 0)
{
lean_ctor_set(v___x_381_, 0, v___x_384_);
v___x_391_ = v___x_381_;
goto v_reusejp_390_;
}
else
{
lean_object* v_reuseFailAlloc_392_; 
v_reuseFailAlloc_392_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_392_, 0, v___x_384_);
v___x_391_ = v_reuseFailAlloc_392_;
goto v_reusejp_390_;
}
v_reusejp_390_:
{
return v___x_391_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_warnIfUsesSorry___lam__0___boxed(lean_object* v_s_394_, lean_object* v___y_395_, lean_object* v___y_396_, lean_object* v___y_397_, lean_object* v___y_398_, lean_object* v___y_399_, lean_object* v___y_400_){
_start:
{
lean_object* v_res_401_; 
v_res_401_ = l_Lean_warnIfUsesSorry___lam__0(v_s_394_, v___y_395_, v___y_396_, v___y_397_, v___y_398_, v___y_399_);
lean_dec(v___y_399_);
lean_dec_ref(v___y_398_);
lean_dec(v___y_397_);
lean_dec_ref(v___y_396_);
lean_dec(v___y_395_);
return v_res_401_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_402_; lean_object* v___x_403_; 
v___x_402_ = lean_obj_once(&l_Lean_snapshotEnvLinterOptions___closed__0, &l_Lean_snapshotEnvLinterOptions___closed__0_once, _init_l_Lean_snapshotEnvLinterOptions___closed__0);
v___x_403_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_403_, 0, v___x_402_);
return v___x_403_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1_spec__1___redArg(){
_start:
{
lean_object* v___x_405_; 
v___x_405_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1_spec__1___redArg___closed__0);
return v___x_405_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1_spec__1___redArg___boxed(lean_object* v___dummy_406_){
_start:
{
lean_object* v_res_407_; 
v_res_407_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1_spec__1___redArg();
return v_res_407_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__0(void){
_start:
{
lean_object* v___x_408_; lean_object* v___x_409_; 
v___x_408_ = lean_obj_once(&l_Lean_snapshotEnvLinterOptions___closed__0, &l_Lean_snapshotEnvLinterOptions___closed__0_once, _init_l_Lean_snapshotEnvLinterOptions___closed__0);
v___x_409_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_409_, 0, v___x_408_);
return v___x_409_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__1(void){
_start:
{
lean_object* v___x_410_; lean_object* v___x_411_; lean_object* v___x_412_; 
v___x_410_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__0);
v___x_411_ = lean_unsigned_to_nat(0u);
v___x_412_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_412_, 0, v___x_411_);
lean_ctor_set(v___x_412_, 1, v___x_411_);
lean_ctor_set(v___x_412_, 2, v___x_411_);
lean_ctor_set(v___x_412_, 3, v___x_411_);
lean_ctor_set(v___x_412_, 4, v___x_410_);
lean_ctor_set(v___x_412_, 5, v___x_410_);
lean_ctor_set(v___x_412_, 6, v___x_410_);
lean_ctor_set(v___x_412_, 7, v___x_410_);
lean_ctor_set(v___x_412_, 8, v___x_410_);
lean_ctor_set(v___x_412_, 9, v___x_410_);
lean_ctor_set(v___x_412_, 10, v___x_410_);
return v___x_412_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__2(void){
_start:
{
lean_object* v___x_413_; lean_object* v___x_414_; lean_object* v___x_415_; 
v___x_413_ = lean_unsigned_to_nat(32u);
v___x_414_ = lean_mk_empty_array_with_capacity(v___x_413_);
v___x_415_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_415_, 0, v___x_414_);
return v___x_415_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__3(void){
_start:
{
size_t v___x_416_; lean_object* v___x_417_; lean_object* v___x_418_; lean_object* v___x_419_; lean_object* v___x_420_; lean_object* v___x_421_; 
v___x_416_ = ((size_t)5ULL);
v___x_417_ = lean_unsigned_to_nat(0u);
v___x_418_ = lean_unsigned_to_nat(32u);
v___x_419_ = lean_mk_empty_array_with_capacity(v___x_418_);
v___x_420_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__2);
v___x_421_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_421_, 0, v___x_420_);
lean_ctor_set(v___x_421_, 1, v___x_419_);
lean_ctor_set(v___x_421_, 2, v___x_417_);
lean_ctor_set(v___x_421_, 3, v___x_417_);
lean_ctor_set_usize(v___x_421_, 4, v___x_416_);
return v___x_421_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__4(void){
_start:
{
lean_object* v___x_422_; lean_object* v___x_423_; lean_object* v___x_424_; lean_object* v___x_425_; 
v___x_422_ = lean_box(1);
v___x_423_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__3);
v___x_424_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__0);
v___x_425_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_425_, 0, v___x_424_);
lean_ctor_set(v___x_425_, 1, v___x_423_);
lean_ctor_set(v___x_425_, 2, v___x_422_);
return v___x_425_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15(lean_object* v_msgData_426_, lean_object* v___y_427_, lean_object* v___y_428_){
_start:
{
lean_object* v___x_430_; lean_object* v_toCold_431_; lean_object* v_env_432_; lean_object* v_options_433_; uint8_t v___x_434_; lean_object* v_env_435_; lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; lean_object* v___x_440_; 
v___x_430_ = lean_st_ref_get(v___y_428_);
v_toCold_431_ = lean_ctor_get(v___y_427_, 0);
v_env_432_ = lean_ctor_get(v___x_430_, 0);
lean_inc_ref(v_env_432_);
lean_dec(v___x_430_);
v_options_433_ = lean_ctor_get(v_toCold_431_, 2);
v___x_434_ = 0;
v_env_435_ = l_Lean_Environment_setRecordingDeps(v_env_432_, v___x_434_);
v___x_436_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__1);
v___x_437_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__4);
lean_inc_ref(v_options_433_);
v___x_438_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_438_, 0, v_env_435_);
lean_ctor_set(v___x_438_, 1, v___x_436_);
lean_ctor_set(v___x_438_, 2, v___x_437_);
lean_ctor_set(v___x_438_, 3, v_options_433_);
v___x_439_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_439_, 0, v___x_438_);
lean_ctor_set(v___x_439_, 1, v_msgData_426_);
v___x_440_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_440_, 0, v___x_439_);
return v___x_440_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___boxed(lean_object* v_msgData_441_, lean_object* v___y_442_, lean_object* v___y_443_, lean_object* v___y_444_){
_start:
{
lean_object* v_res_445_; 
v_res_445_ = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15(v_msgData_441_, v___y_442_, v___y_443_);
lean_dec(v___y_443_);
lean_dec_ref(v___y_442_);
return v_res_445_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0(uint8_t v_suppressElabErrors_454_, lean_object* v_x_455_){
_start:
{
if (lean_obj_tag(v_x_455_) == 1)
{
lean_object* v_pre_456_; 
v_pre_456_ = lean_ctor_get(v_x_455_, 0);
switch(lean_obj_tag(v_pre_456_))
{
case 1:
{
lean_object* v_pre_457_; 
v_pre_457_ = lean_ctor_get(v_pre_456_, 0);
switch(lean_obj_tag(v_pre_457_))
{
case 0:
{
lean_object* v_str_458_; lean_object* v_str_459_; lean_object* v___x_460_; uint8_t v___x_461_; 
v_str_458_ = lean_ctor_get(v_x_455_, 1);
v_str_459_ = lean_ctor_get(v_pre_456_, 1);
v___x_460_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0___closed__0));
v___x_461_ = lean_string_dec_eq(v_str_459_, v___x_460_);
if (v___x_461_ == 0)
{
lean_object* v___x_462_; uint8_t v___x_463_; 
v___x_462_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0___closed__1));
v___x_463_ = lean_string_dec_eq(v_str_459_, v___x_462_);
if (v___x_463_ == 0)
{
return v___x_463_;
}
else
{
lean_object* v___x_464_; uint8_t v___x_465_; 
v___x_464_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0___closed__2));
v___x_465_ = lean_string_dec_eq(v_str_458_, v___x_464_);
if (v___x_465_ == 0)
{
return v___x_465_;
}
else
{
return v_suppressElabErrors_454_;
}
}
}
else
{
lean_object* v___x_466_; uint8_t v___x_467_; 
v___x_466_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0___closed__3));
v___x_467_ = lean_string_dec_eq(v_str_458_, v___x_466_);
if (v___x_467_ == 0)
{
return v___x_467_;
}
else
{
return v_suppressElabErrors_454_;
}
}
}
case 1:
{
lean_object* v_pre_468_; 
v_pre_468_ = lean_ctor_get(v_pre_457_, 0);
if (lean_obj_tag(v_pre_468_) == 0)
{
lean_object* v_str_469_; lean_object* v_str_470_; lean_object* v_str_471_; lean_object* v___x_472_; uint8_t v___x_473_; 
v_str_469_ = lean_ctor_get(v_x_455_, 1);
v_str_470_ = lean_ctor_get(v_pre_456_, 1);
v_str_471_ = lean_ctor_get(v_pre_457_, 1);
v___x_472_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0___closed__4));
v___x_473_ = lean_string_dec_eq(v_str_471_, v___x_472_);
if (v___x_473_ == 0)
{
return v___x_473_;
}
else
{
lean_object* v___x_474_; uint8_t v___x_475_; 
v___x_474_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0___closed__5));
v___x_475_ = lean_string_dec_eq(v_str_470_, v___x_474_);
if (v___x_475_ == 0)
{
return v___x_475_;
}
else
{
lean_object* v___x_476_; uint8_t v___x_477_; 
v___x_476_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0___closed__6));
v___x_477_ = lean_string_dec_eq(v_str_469_, v___x_476_);
if (v___x_477_ == 0)
{
return v___x_477_;
}
else
{
return v_suppressElabErrors_454_;
}
}
}
}
else
{
uint8_t v___x_478_; 
v___x_478_ = 0;
return v___x_478_;
}
}
default: 
{
uint8_t v___x_479_; 
v___x_479_ = 0;
return v___x_479_;
}
}
}
case 0:
{
lean_object* v_str_480_; lean_object* v___x_481_; uint8_t v___x_482_; 
v_str_480_ = lean_ctor_get(v_x_455_, 1);
v___x_481_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0___closed__7));
v___x_482_ = lean_string_dec_eq(v_str_480_, v___x_481_);
if (v___x_482_ == 0)
{
return v___x_482_;
}
else
{
return v_suppressElabErrors_454_;
}
}
default: 
{
uint8_t v___x_483_; 
v___x_483_ = 0;
return v___x_483_;
}
}
}
else
{
uint8_t v___x_484_; 
v___x_484_ = 0;
return v___x_484_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0___boxed(lean_object* v_suppressElabErrors_485_, lean_object* v_x_486_){
_start:
{
uint8_t v_suppressElabErrors_boxed_487_; uint8_t v_res_488_; lean_object* v_r_489_; 
v_suppressElabErrors_boxed_487_ = lean_unbox(v_suppressElabErrors_485_);
v_res_488_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0(v_suppressElabErrors_boxed_487_, v_x_486_);
lean_dec(v_x_486_);
v_r_489_ = lean_box(v_res_488_);
return v_r_489_;
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12(lean_object* v_ref_491_, lean_object* v_msgData_492_, uint8_t v_severity_493_, uint8_t v_isSilent_494_, lean_object* v___y_495_, lean_object* v___y_496_){
_start:
{
lean_object* v___y_499_; uint8_t v___y_500_; lean_object* v___y_501_; lean_object* v___y_502_; uint8_t v___y_503_; lean_object* v___y_504_; lean_object* v___y_505_; lean_object* v_toCold_506_; lean_object* v___y_507_; lean_object* v___y_536_; lean_object* v___y_537_; lean_object* v___y_538_; lean_object* v___y_539_; uint8_t v___y_540_; uint8_t v___y_541_; uint8_t v___y_542_; lean_object* v___y_543_; lean_object* v___y_563_; lean_object* v___y_564_; uint8_t v___y_565_; lean_object* v___y_566_; uint8_t v___y_567_; uint8_t v___y_568_; lean_object* v___y_569_; uint8_t v___y_573_; uint8_t v___y_574_; uint8_t v___x_584_; uint8_t v___y_586_; uint8_t v___x_592_; 
v___x_584_ = 2;
v___x_592_ = l_Lean_instBEqMessageSeverity_beq(v_severity_493_, v___x_584_);
if (v___x_592_ == 0)
{
v___y_586_ = v___x_592_;
goto v___jp_585_;
}
else
{
uint8_t v___x_593_; 
lean_inc_ref(v_msgData_492_);
v___x_593_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_492_);
if (v___x_593_ == 0)
{
v___y_586_ = v___x_593_;
goto v___jp_585_;
}
else
{
lean_object* v___x_594_; lean_object* v___x_595_; 
lean_dec_ref(v_msgData_492_);
v___x_594_ = lean_box(0);
v___x_595_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_595_, 0, v___x_594_);
return v___x_595_;
}
}
v___jp_498_:
{
lean_object* v_currNamespace_508_; lean_object* v_openDecls_509_; lean_object* v___x_510_; lean_object* v___x_511_; lean_object* v___x_512_; lean_object* v___x_513_; lean_object* v_env_514_; lean_object* v_nextMacroScope_515_; lean_object* v_ngen_516_; lean_object* v_auxDeclNGen_517_; lean_object* v_traceState_518_; lean_object* v_cache_519_; lean_object* v_recordedDeps_520_; lean_object* v_messages_521_; lean_object* v_infoState_522_; lean_object* v_snapshotTasks_523_; lean_object* v___x_525_; uint8_t v_isShared_526_; uint8_t v_isSharedCheck_534_; 
v_currNamespace_508_ = lean_ctor_get(v_toCold_506_, 4);
v_openDecls_509_ = lean_ctor_get(v_toCold_506_, 5);
lean_inc(v_openDecls_509_);
lean_inc(v_currNamespace_508_);
v___x_510_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_510_, 0, v_currNamespace_508_);
lean_ctor_set(v___x_510_, 1, v_openDecls_509_);
v___x_511_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_511_, 0, v___x_510_);
lean_ctor_set(v___x_511_, 1, v___y_499_);
lean_inc_ref(v___y_504_);
lean_inc_ref(v___y_501_);
v___x_512_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_512_, 0, v___y_501_);
lean_ctor_set(v___x_512_, 1, v___y_502_);
lean_ctor_set(v___x_512_, 2, v___y_505_);
lean_ctor_set(v___x_512_, 3, v___y_504_);
lean_ctor_set(v___x_512_, 4, v___x_511_);
lean_ctor_set_uint8(v___x_512_, sizeof(void*)*5, v___y_500_);
lean_ctor_set_uint8(v___x_512_, sizeof(void*)*5 + 1, v___y_503_);
lean_ctor_set_uint8(v___x_512_, sizeof(void*)*5 + 2, v_isSilent_494_);
v___x_513_ = lean_st_ref_take(v___y_507_);
v_env_514_ = lean_ctor_get(v___x_513_, 0);
v_nextMacroScope_515_ = lean_ctor_get(v___x_513_, 1);
v_ngen_516_ = lean_ctor_get(v___x_513_, 2);
v_auxDeclNGen_517_ = lean_ctor_get(v___x_513_, 3);
v_traceState_518_ = lean_ctor_get(v___x_513_, 4);
v_cache_519_ = lean_ctor_get(v___x_513_, 5);
v_recordedDeps_520_ = lean_ctor_get(v___x_513_, 6);
v_messages_521_ = lean_ctor_get(v___x_513_, 7);
v_infoState_522_ = lean_ctor_get(v___x_513_, 8);
v_snapshotTasks_523_ = lean_ctor_get(v___x_513_, 9);
v_isSharedCheck_534_ = !lean_is_exclusive(v___x_513_);
if (v_isSharedCheck_534_ == 0)
{
v___x_525_ = v___x_513_;
v_isShared_526_ = v_isSharedCheck_534_;
goto v_resetjp_524_;
}
else
{
lean_inc(v_snapshotTasks_523_);
lean_inc(v_infoState_522_);
lean_inc(v_messages_521_);
lean_inc(v_recordedDeps_520_);
lean_inc(v_cache_519_);
lean_inc(v_traceState_518_);
lean_inc(v_auxDeclNGen_517_);
lean_inc(v_ngen_516_);
lean_inc(v_nextMacroScope_515_);
lean_inc(v_env_514_);
lean_dec(v___x_513_);
v___x_525_ = lean_box(0);
v_isShared_526_ = v_isSharedCheck_534_;
goto v_resetjp_524_;
}
v_resetjp_524_:
{
lean_object* v___x_527_; lean_object* v___x_528_; lean_object* v___x_530_; 
v___x_527_ = lean_box(0);
v___x_528_ = l_Lean_MessageLog_add(v___x_512_, v_messages_521_);
if (v_isShared_526_ == 0)
{
lean_ctor_set(v___x_525_, 7, v___x_528_);
v___x_530_ = v___x_525_;
goto v_reusejp_529_;
}
else
{
lean_object* v_reuseFailAlloc_533_; 
v_reuseFailAlloc_533_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_533_, 0, v_env_514_);
lean_ctor_set(v_reuseFailAlloc_533_, 1, v_nextMacroScope_515_);
lean_ctor_set(v_reuseFailAlloc_533_, 2, v_ngen_516_);
lean_ctor_set(v_reuseFailAlloc_533_, 3, v_auxDeclNGen_517_);
lean_ctor_set(v_reuseFailAlloc_533_, 4, v_traceState_518_);
lean_ctor_set(v_reuseFailAlloc_533_, 5, v_cache_519_);
lean_ctor_set(v_reuseFailAlloc_533_, 6, v_recordedDeps_520_);
lean_ctor_set(v_reuseFailAlloc_533_, 7, v___x_528_);
lean_ctor_set(v_reuseFailAlloc_533_, 8, v_infoState_522_);
lean_ctor_set(v_reuseFailAlloc_533_, 9, v_snapshotTasks_523_);
v___x_530_ = v_reuseFailAlloc_533_;
goto v_reusejp_529_;
}
v_reusejp_529_:
{
lean_object* v___x_531_; lean_object* v___x_532_; 
v___x_531_ = lean_st_ref_put(v___y_507_, v___x_530_);
v___x_532_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_532_, 0, v___x_527_);
return v___x_532_;
}
}
}
v___jp_535_:
{
lean_object* v_fileName_544_; lean_object* v_fileMap_545_; lean_object* v___x_546_; lean_object* v___x_547_; lean_object* v_a_548_; lean_object* v___x_550_; uint8_t v_isShared_551_; uint8_t v_isSharedCheck_561_; 
v_fileName_544_ = lean_ctor_get(v___y_539_, 0);
v_fileMap_545_ = lean_ctor_get(v___y_539_, 1);
v___x_546_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_492_);
v___x_547_ = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15(v___x_546_, v___y_495_, v___y_496_);
v_a_548_ = lean_ctor_get(v___x_547_, 0);
v_isSharedCheck_561_ = !lean_is_exclusive(v___x_547_);
if (v_isSharedCheck_561_ == 0)
{
v___x_550_ = v___x_547_;
v_isShared_551_ = v_isSharedCheck_561_;
goto v_resetjp_549_;
}
else
{
lean_inc(v_a_548_);
lean_dec(v___x_547_);
v___x_550_ = lean_box(0);
v_isShared_551_ = v_isSharedCheck_561_;
goto v_resetjp_549_;
}
v_resetjp_549_:
{
lean_object* v___x_552_; lean_object* v___x_553_; lean_object* v___x_554_; lean_object* v___x_555_; 
lean_inc_ref_n(v_fileMap_545_, 2);
v___x_552_ = l_Lean_FileMap_toPosition(v_fileMap_545_, v___y_538_);
lean_dec(v___y_538_);
v___x_553_ = l_Lean_FileMap_toPosition(v_fileMap_545_, v___y_543_);
lean_dec(v___y_543_);
v___x_554_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_554_, 0, v___x_553_);
v___x_555_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___closed__0));
if (v___y_541_ == 0)
{
lean_del_object(v___x_550_);
lean_dec_ref(v___y_536_);
v___y_499_ = v_a_548_;
v___y_500_ = v___y_540_;
v___y_501_ = v_fileName_544_;
v___y_502_ = v___x_552_;
v___y_503_ = v___y_542_;
v___y_504_ = v___x_555_;
v___y_505_ = v___x_554_;
v_toCold_506_ = v___y_537_;
v___y_507_ = v___y_496_;
goto v___jp_498_;
}
else
{
uint8_t v___x_556_; 
lean_inc(v_a_548_);
v___x_556_ = l_Lean_MessageData_hasTag(v___y_536_, v_a_548_);
if (v___x_556_ == 0)
{
lean_object* v___x_557_; lean_object* v___x_559_; 
lean_dec_ref_known(v___x_554_, 1);
lean_dec_ref(v___x_552_);
lean_dec(v_a_548_);
v___x_557_ = lean_box(0);
if (v_isShared_551_ == 0)
{
lean_ctor_set(v___x_550_, 0, v___x_557_);
v___x_559_ = v___x_550_;
goto v_reusejp_558_;
}
else
{
lean_object* v_reuseFailAlloc_560_; 
v_reuseFailAlloc_560_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_560_, 0, v___x_557_);
v___x_559_ = v_reuseFailAlloc_560_;
goto v_reusejp_558_;
}
v_reusejp_558_:
{
return v___x_559_;
}
}
else
{
lean_del_object(v___x_550_);
v___y_499_ = v_a_548_;
v___y_500_ = v___y_540_;
v___y_501_ = v_fileName_544_;
v___y_502_ = v___x_552_;
v___y_503_ = v___y_542_;
v___y_504_ = v___x_555_;
v___y_505_ = v___x_554_;
v_toCold_506_ = v___y_537_;
v___y_507_ = v___y_496_;
goto v___jp_498_;
}
}
}
}
v___jp_562_:
{
lean_object* v___x_570_; 
v___x_570_ = l_Lean_Syntax_getTailPos_x3f(v___y_566_, v___y_567_);
lean_dec(v___y_566_);
if (!lean_is_scalar(v___x_570_))
{
lean_object* v_val_571_; 
v_val_571_ = lean_ctor_get(v___x_570_, 0);
lean_inc(v_val_571_);
lean_dec_ref_known(v___x_570_, 1);
v___y_536_ = v___y_563_;
v___y_537_ = v___y_564_;
v___y_538_ = v___y_569_;
v___y_539_ = v___y_564_;
v___y_540_ = v___y_567_;
v___y_541_ = v___y_565_;
v___y_542_ = v___y_568_;
v___y_543_ = v_val_571_;
goto v___jp_535_;
}
else
{
lean_inc(v___y_569_);
v___y_536_ = v___y_563_;
v___y_537_ = v___y_564_;
v___y_538_ = v___y_569_;
v___y_539_ = v___y_564_;
v___y_540_ = v___y_567_;
v___y_541_ = v___y_565_;
v___y_542_ = v___y_568_;
v___y_543_ = v___y_569_;
goto v___jp_535_;
}
}
v___jp_572_:
{
lean_object* v_toCold_575_; lean_object* v_ref_576_; uint8_t v_suppressElabErrors_577_; lean_object* v___x_578_; lean_object* v___f_579_; lean_object* v_ref_580_; lean_object* v___x_581_; 
v_toCold_575_ = lean_ctor_get(v___y_495_, 0);
v_ref_576_ = lean_ctor_get(v___y_495_, 2);
v_suppressElabErrors_577_ = lean_ctor_get_uint8(v___y_495_, sizeof(void*)*3 + 2);
v___x_578_ = lean_box(v_suppressElabErrors_577_);
v___f_579_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0___boxed), 2, 1);
lean_closure_set(v___f_579_, 0, v___x_578_);
v_ref_580_ = l_Lean_replaceRef(v_ref_491_, v_ref_576_);
v___x_581_ = l_Lean_Syntax_getPos_x3f(v_ref_580_, v___y_573_);
if (!lean_is_scalar(v___x_581_))
{
lean_object* v_val_583_; 
v_val_583_ = lean_ctor_get(v___x_581_, 0);
lean_inc(v_val_583_);
lean_dec_ref_known(v___x_581_, 1);
v___y_563_ = v___f_579_;
v___y_564_ = v_toCold_575_;
v___y_565_ = v_suppressElabErrors_577_;
v___y_566_ = v_ref_580_;
v___y_567_ = v___y_573_;
v___y_568_ = v___y_574_;
v___y_569_ = v_val_583_;
goto v___jp_562_;
}
else
{
lean_object* v___x_582_; 
v___x_582_ = lean_unsigned_to_nat(0u);
v___y_563_ = v___f_579_;
v___y_564_ = v_toCold_575_;
v___y_565_ = v_suppressElabErrors_577_;
v___y_566_ = v_ref_580_;
v___y_567_ = v___y_573_;
v___y_568_ = v___y_574_;
v___y_569_ = v___x_582_;
goto v___jp_562_;
}
}
v___jp_585_:
{
uint8_t v___x_587_; uint8_t v___x_588_; 
v___x_587_ = 1;
v___x_588_ = l_Lean_instBEqMessageSeverity_beq(v_severity_493_, v___x_587_);
if (v___x_588_ == 0)
{
v___y_573_ = v___y_586_;
v___y_574_ = v_severity_493_;
goto v___jp_572_;
}
else
{
lean_object* v___x_589_; lean_object* v___x_590_; uint8_t v___x_591_; 
v___x_589_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_495_);
v___x_590_ = l_Lean_warningAsError;
v___x_591_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v___x_589_, v___x_590_);
lean_dec_ref(v___x_589_);
if (v___x_591_ == 0)
{
v___y_573_ = v___y_586_;
v___y_574_ = v_severity_493_;
goto v___jp_572_;
}
else
{
v___y_573_ = v___y_586_;
v___y_574_ = v___x_584_;
goto v___jp_572_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___boxed(lean_object* v_ref_596_, lean_object* v_msgData_597_, lean_object* v_severity_598_, lean_object* v_isSilent_599_, lean_object* v___y_600_, lean_object* v___y_601_, lean_object* v___y_602_){
_start:
{
uint8_t v_severity_boxed_603_; uint8_t v_isSilent_boxed_604_; lean_object* v_res_605_; 
v_severity_boxed_603_ = lean_unbox(v_severity_598_);
v_isSilent_boxed_604_ = lean_unbox(v_isSilent_599_);
v_res_605_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12(v_ref_596_, v_msgData_597_, v_severity_boxed_603_, v_isSilent_boxed_604_, v___y_600_, v___y_601_);
lean_dec(v___y_601_);
lean_dec_ref(v___y_600_);
lean_dec(v_ref_596_);
return v_res_605_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7(lean_object* v_msgData_606_, uint8_t v_severity_607_, uint8_t v_isSilent_608_, lean_object* v___y_609_, lean_object* v___y_610_){
_start:
{
lean_object* v_ref_612_; lean_object* v___x_613_; 
v_ref_612_ = lean_ctor_get(v___y_609_, 2);
v___x_613_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12(v_ref_612_, v_msgData_606_, v_severity_607_, v_isSilent_608_, v___y_609_, v___y_610_);
return v___x_613_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7___boxed(lean_object* v_msgData_614_, lean_object* v_severity_615_, lean_object* v_isSilent_616_, lean_object* v___y_617_, lean_object* v___y_618_, lean_object* v___y_619_){
_start:
{
uint8_t v_severity_boxed_620_; uint8_t v_isSilent_boxed_621_; lean_object* v_res_622_; 
v_severity_boxed_620_ = lean_unbox(v_severity_615_);
v_isSilent_boxed_621_ = lean_unbox(v_isSilent_616_);
v_res_622_ = l_Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7(v_msgData_614_, v_severity_boxed_620_, v_isSilent_boxed_621_, v___y_617_, v___y_618_);
lean_dec(v___y_618_);
lean_dec_ref(v___y_617_);
return v_res_622_;
}
}
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4(lean_object* v_msgData_623_, lean_object* v___y_624_, lean_object* v___y_625_){
_start:
{
uint8_t v___x_627_; uint8_t v___x_628_; lean_object* v___x_629_; 
v___x_627_ = 1;
v___x_628_ = 0;
v___x_629_ = l_Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7(v_msgData_623_, v___x_627_, v___x_628_, v___y_624_, v___y_625_);
return v___x_629_;
}
}
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4___boxed(lean_object* v_msgData_630_, lean_object* v___y_631_, lean_object* v___y_632_, lean_object* v___y_633_){
_start:
{
lean_object* v_res_634_; 
v_res_634_ = l_Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4(v_msgData_630_, v___y_631_, v___y_632_);
lean_dec(v___y_632_);
lean_dec_ref(v___y_631_);
return v_res_634_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_warnIfUsesSorry_spec__5(lean_object* v_as_638_, size_t v_sz_639_, size_t v_i_640_, lean_object* v_b_641_){
_start:
{
uint8_t v___x_642_; 
v___x_642_ = lean_usize_dec_lt(v_i_640_, v_sz_639_);
if (v___x_642_ == 0)
{
lean_inc_ref(v_b_641_);
return v_b_641_;
}
else
{
lean_object* v_a_643_; lean_object* v_fst_644_; lean_object* v___x_645_; uint8_t v___x_646_; 
v_a_643_ = lean_array_uget_borrowed(v_as_638_, v_i_640_);
v_fst_644_ = lean_ctor_get(v_a_643_, 0);
v___x_645_ = lean_box(0);
v___x_646_ = lean_unbox(v_fst_644_);
if (v___x_646_ == 0)
{
lean_object* v___x_647_; size_t v___x_648_; size_t v___x_649_; 
v___x_647_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_warnIfUsesSorry_spec__5___closed__0));
v___x_648_ = ((size_t)1ULL);
v___x_649_ = lean_usize_add(v_i_640_, v___x_648_);
v_i_640_ = v___x_649_;
v_b_641_ = v___x_647_;
goto _start;
}
else
{
lean_object* v___x_651_; lean_object* v___x_652_; lean_object* v___x_653_; 
lean_inc(v_a_643_);
v___x_651_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_651_, 0, v_a_643_);
v___x_652_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_652_, 0, v___x_651_);
v___x_653_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_653_, 0, v___x_652_);
lean_ctor_set(v___x_653_, 1, v___x_645_);
return v___x_653_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_warnIfUsesSorry_spec__5___boxed(lean_object* v_as_654_, lean_object* v_sz_655_, lean_object* v_i_656_, lean_object* v_b_657_){
_start:
{
size_t v_sz_boxed_658_; size_t v_i_boxed_659_; lean_object* v_res_660_; 
v_sz_boxed_658_ = lean_unbox_usize(v_sz_655_);
lean_dec(v_sz_655_);
v_i_boxed_659_ = lean_unbox_usize(v_i_656_);
lean_dec(v_i_656_);
v_res_660_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_warnIfUsesSorry_spec__5(v_as_654_, v_sz_boxed_658_, v_i_boxed_659_, v_b_657_);
lean_dec_ref(v_b_657_);
lean_dec_ref(v_as_654_);
return v_res_660_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4___lam__0(lean_object* v_fn_661_, lean_object* v_e_662_, lean_object* v___y_663_, lean_object* v___y_664_, lean_object* v___y_665_, lean_object* v___y_666_, lean_object* v___y_667_){
_start:
{
lean_object* v___x_669_; 
v___x_669_ = l_Lean_Expr_getSorry_x3f(v_e_662_);
if (lean_obj_tag(v___x_669_) == 1)
{
lean_object* v_val_670_; lean_object* v___x_671_; 
v_val_670_ = lean_ctor_get(v___x_669_, 0);
lean_inc(v_val_670_);
lean_dec_ref_known(v___x_669_, 1);
lean_inc(v___y_667_);
lean_inc_ref(v___y_666_);
lean_inc(v___y_665_);
lean_inc_ref(v___y_664_);
lean_inc(v___y_663_);
v___x_671_ = lean_apply_7(v_fn_661_, v_val_670_, v___y_663_, v___y_664_, v___y_665_, v___y_666_, v___y_667_, lean_box(0));
if (lean_ptr_tag(v___x_671_) == 0)
{
lean_object* v___x_673_; uint8_t v_isShared_674_; uint8_t v_isSharedCheck_680_; 
v_isSharedCheck_680_ = !lean_is_exclusive(v___x_671_);
if (v_isSharedCheck_680_ == 0)
{
lean_object* v_unused_681_; 
v_unused_681_ = lean_ctor_get(v___x_671_, 0);
lean_dec(v_unused_681_);
v___x_673_ = v___x_671_;
v_isShared_674_ = v_isSharedCheck_680_;
goto v_resetjp_672_;
}
else
{
lean_dec(v___x_671_);
v___x_673_ = lean_box(0);
v_isShared_674_ = v_isSharedCheck_680_;
goto v_resetjp_672_;
}
v_resetjp_672_:
{
uint8_t v___x_675_; lean_object* v___x_676_; lean_object* v___x_678_; 
v___x_675_ = 0;
v___x_676_ = lean_box(v___x_675_);
if (v_isShared_674_ == 0)
{
lean_ctor_set(v___x_673_, 0, v___x_676_);
v___x_678_ = v___x_673_;
goto v_reusejp_677_;
}
else
{
lean_object* v_reuseFailAlloc_679_; 
v_reuseFailAlloc_679_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_679_, 0, v___x_676_);
v___x_678_ = v_reuseFailAlloc_679_;
goto v_reusejp_677_;
}
v_reusejp_677_:
{
return v___x_678_;
}
}
}
else
{
lean_object* v_a_682_; lean_object* v___x_684_; uint8_t v_isShared_685_; uint8_t v_isSharedCheck_689_; 
v_a_682_ = lean_ctor_get(v___x_671_, 0);
v_isSharedCheck_689_ = !lean_is_exclusive(v___x_671_);
if (v_isSharedCheck_689_ == 0)
{
v___x_684_ = v___x_671_;
v_isShared_685_ = v_isSharedCheck_689_;
goto v_resetjp_683_;
}
else
{
lean_inc(v_a_682_);
lean_dec(v___x_671_);
v___x_684_ = lean_box(0);
v_isShared_685_ = v_isSharedCheck_689_;
goto v_resetjp_683_;
}
v_resetjp_683_:
{
lean_object* v___x_687_; 
if (v_isShared_685_ == 0)
{
v___x_687_ = v___x_684_;
goto v_reusejp_686_;
}
else
{
lean_object* v_reuseFailAlloc_688_; 
v_reuseFailAlloc_688_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_688_, 0, v_a_682_);
v___x_687_ = v_reuseFailAlloc_688_;
goto v_reusejp_686_;
}
v_reusejp_686_:
{
return v___x_687_;
}
}
}
}
else
{
uint8_t v___x_690_; lean_object* v___x_691_; lean_object* v___x_692_; 
lean_dec(v___x_669_);
lean_dec_ref(v_fn_661_);
v___x_690_ = 1;
v___x_691_ = lean_box(v___x_690_);
v___x_692_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_692_, 0, v___x_691_);
return v___x_692_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4___lam__0___boxed(lean_object* v_fn_693_, lean_object* v_e_694_, lean_object* v___y_695_, lean_object* v___y_696_, lean_object* v___y_697_, lean_object* v___y_698_, lean_object* v___y_699_, lean_object* v___y_700_){
_start:
{
lean_object* v_res_701_; 
v_res_701_ = l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4___lam__0(v_fn_693_, v_e_694_, v___y_695_, v___y_696_, v___y_697_, v___y_698_, v___y_699_);
lean_dec(v___y_699_);
lean_dec_ref(v___y_698_);
lean_dec(v___y_697_);
lean_dec_ref(v___y_696_);
lean_dec(v___y_695_);
lean_dec_ref(v_e_694_);
return v_res_701_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8___lam__0(lean_object* v_00_u03b1_702_, lean_object* v_x_703_, lean_object* v___y_704_, lean_object* v___y_705_, lean_object* v___y_706_, lean_object* v___y_707_, lean_object* v___y_708_){
_start:
{
lean_object* v___x_710_; lean_object* v___x_711_; 
v___x_710_ = lean_apply_1(v_x_703_, lean_box(0));
v___x_711_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_711_, 0, v___x_710_);
return v___x_711_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8___lam__0___boxed(lean_object* v_00_u03b1_712_, lean_object* v_x_713_, lean_object* v___y_714_, lean_object* v___y_715_, lean_object* v___y_716_, lean_object* v___y_717_, lean_object* v___y_718_, lean_object* v___y_719_){
_start:
{
lean_object* v_res_720_; 
v_res_720_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8___lam__0(v_00_u03b1_712_, v_x_713_, v___y_714_, v___y_715_, v___y_716_, v___y_717_, v___y_718_);
lean_dec(v___y_718_);
lean_dec_ref(v___y_717_);
lean_dec(v___y_716_);
lean_dec_ref(v___y_715_);
lean_dec(v___y_714_);
return v_res_720_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11_spec__17___redArg(lean_object* v_a_721_, lean_object* v_x_722_){
_start:
{
if (!lean_is_scalar(v_x_722_))
{
lean_object* v_key_724_; lean_object* v_value_725_; lean_object* v_tail_726_; uint8_t v___x_727_; 
v_key_724_ = lean_ctor_get(v_x_722_, 0);
v_value_725_ = lean_ctor_get(v_x_722_, 1);
v_tail_726_ = lean_ctor_get(v_x_722_, 2);
v___x_727_ = lean_expr_eqv(v_key_724_, v_a_721_);
if (v___x_727_ == 0)
{
v_x_722_ = v_tail_726_;
goto _start;
}
else
{
lean_object* v___x_729_; 
lean_inc(v_value_725_);
v___x_729_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_729_, 0, v_value_725_);
return v___x_729_;
}
}
else
{
lean_object* v___x_723_; 
v___x_723_ = lean_box(0);
return v___x_723_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11_spec__17___redArg___boxed(lean_object* v_a_730_, lean_object* v_x_731_){
_start:
{
lean_object* v_res_732_; 
v_res_732_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11_spec__17___redArg(v_a_730_, v_x_731_);
lean_dec(v_x_731_);
lean_dec_ref(v_a_730_);
return v_res_732_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11___redArg(lean_object* v_m_733_, lean_object* v_a_734_){
_start:
{
lean_object* v_buckets_735_; lean_object* v___x_736_; uint64_t v___x_737_; uint64_t v___x_738_; uint64_t v___x_739_; uint64_t v_fold_740_; uint64_t v___x_741_; uint64_t v___x_742_; uint64_t v___x_743_; size_t v___x_744_; size_t v___x_745_; size_t v___x_746_; size_t v___x_747_; size_t v___x_748_; lean_object* v___x_749_; lean_object* v___x_750_; 
v_buckets_735_ = lean_ctor_get(v_m_733_, 1);
v___x_736_ = lean_array_get_size(v_buckets_735_);
v___x_737_ = l_Lean_Expr_hash(v_a_734_);
v___x_738_ = 32ULL;
v___x_739_ = lean_uint64_shift_right(v___x_737_, v___x_738_);
v_fold_740_ = lean_uint64_xor(v___x_737_, v___x_739_);
v___x_741_ = 16ULL;
v___x_742_ = lean_uint64_shift_right(v_fold_740_, v___x_741_);
v___x_743_ = lean_uint64_xor(v_fold_740_, v___x_742_);
v___x_744_ = lean_uint64_to_usize(v___x_743_);
v___x_745_ = lean_usize_of_nat(v___x_736_);
v___x_746_ = ((size_t)1ULL);
v___x_747_ = lean_usize_sub(v___x_745_, v___x_746_);
v___x_748_ = lean_usize_land(v___x_744_, v___x_747_);
v___x_749_ = lean_array_uget_borrowed(v_buckets_735_, v___x_748_);
v___x_750_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11_spec__17___redArg(v_a_734_, v___x_749_);
return v___x_750_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11___redArg___boxed(lean_object* v_m_751_, lean_object* v_a_752_){
_start:
{
lean_object* v_res_753_; 
v_res_753_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11___redArg(v_m_751_, v_a_752_);
lean_dec_ref(v_a_752_);
lean_dec_ref(v_m_751_);
return v_res_753_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23_spec__25___redArg___lam__0(lean_object* v_k_754_, lean_object* v___y_755_, lean_object* v___y_756_, lean_object* v_b_757_, lean_object* v___y_758_, lean_object* v___y_759_, lean_object* v___y_760_, lean_object* v___y_761_){
_start:
{
lean_object* v___x_763_; 
lean_inc(v___y_761_);
lean_inc_ref(v___y_760_);
lean_inc(v___y_759_);
lean_inc_ref(v___y_758_);
lean_inc(v___y_756_);
lean_inc(v___y_755_);
v___x_763_ = lean_apply_8(v_k_754_, v_b_757_, v___y_755_, v___y_756_, v___y_758_, v___y_759_, v___y_760_, v___y_761_, lean_box(0));
return v___x_763_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23_spec__25___redArg___lam__0___boxed(lean_object* v_k_764_, lean_object* v___y_765_, lean_object* v___y_766_, lean_object* v_b_767_, lean_object* v___y_768_, lean_object* v___y_769_, lean_object* v___y_770_, lean_object* v___y_771_, lean_object* v___y_772_){
_start:
{
lean_object* v_res_773_; 
v_res_773_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23_spec__25___redArg___lam__0(v_k_764_, v___y_765_, v___y_766_, v_b_767_, v___y_768_, v___y_769_, v___y_770_, v___y_771_);
lean_dec(v___y_771_);
lean_dec_ref(v___y_770_);
lean_dec(v___y_769_);
lean_dec_ref(v___y_768_);
lean_dec(v___y_766_);
lean_dec(v___y_765_);
return v_res_773_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23_spec__25___redArg(lean_object* v_name_774_, uint8_t v_bi_775_, lean_object* v_type_776_, lean_object* v_k_777_, uint8_t v_kind_778_, lean_object* v___y_779_, lean_object* v___y_780_, lean_object* v___y_781_, lean_object* v___y_782_, lean_object* v___y_783_, lean_object* v___y_784_){
_start:
{
lean_object* v___f_786_; lean_object* v___x_787_; 
lean_inc(v___y_780_);
lean_inc(v___y_779_);
v___f_786_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23_spec__25___redArg___lam__0___boxed), 9, 3);
lean_closure_set(v___f_786_, 0, v_k_777_);
lean_closure_set(v___f_786_, 1, v___y_779_);
lean_closure_set(v___f_786_, 2, v___y_780_);
v___x_787_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_774_, v_bi_775_, v_type_776_, v___f_786_, v_kind_778_, v___y_781_, v___y_782_, v___y_783_, v___y_784_);
if (lean_ptr_tag(v___x_787_) == 0)
{
return v___x_787_;
}
else
{
lean_object* v_a_788_; lean_object* v___x_790_; uint8_t v_isShared_791_; uint8_t v_isSharedCheck_795_; 
v_a_788_ = lean_ctor_get(v___x_787_, 0);
v_isSharedCheck_795_ = !lean_is_exclusive(v___x_787_);
if (v_isSharedCheck_795_ == 0)
{
v___x_790_ = v___x_787_;
v_isShared_791_ = v_isSharedCheck_795_;
goto v_resetjp_789_;
}
else
{
lean_inc(v_a_788_);
lean_dec(v___x_787_);
v___x_790_ = lean_box(0);
v_isShared_791_ = v_isSharedCheck_795_;
goto v_resetjp_789_;
}
v_resetjp_789_:
{
lean_object* v___x_793_; 
if (v_isShared_791_ == 0)
{
v___x_793_ = v___x_790_;
goto v_reusejp_792_;
}
else
{
lean_object* v_reuseFailAlloc_794_; 
v_reuseFailAlloc_794_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_794_, 0, v_a_788_);
v___x_793_ = v_reuseFailAlloc_794_;
goto v_reusejp_792_;
}
v_reusejp_792_:
{
return v___x_793_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23_spec__25___redArg___boxed(lean_object* v_name_796_, lean_object* v_bi_797_, lean_object* v_type_798_, lean_object* v_k_799_, lean_object* v_kind_800_, lean_object* v___y_801_, lean_object* v___y_802_, lean_object* v___y_803_, lean_object* v___y_804_, lean_object* v___y_805_, lean_object* v___y_806_, lean_object* v___y_807_){
_start:
{
uint8_t v_bi_boxed_808_; uint8_t v_kind_boxed_809_; lean_object* v_res_810_; 
v_bi_boxed_808_ = lean_unbox(v_bi_797_);
v_kind_boxed_809_ = lean_unbox(v_kind_800_);
v_res_810_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23_spec__25___redArg(v_name_796_, v_bi_boxed_808_, v_type_798_, v_k_799_, v_kind_boxed_809_, v___y_801_, v___y_802_, v___y_803_, v___y_804_, v___y_805_, v___y_806_);
lean_dec(v___y_806_);
lean_dec_ref(v___y_805_);
lean_dec(v___y_804_);
lean_dec_ref(v___y_803_);
lean_dec(v___y_802_);
lean_dec(v___y_801_);
return v_res_810_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27_spec__30___redArg(lean_object* v_name_811_, lean_object* v_type_812_, lean_object* v_val_813_, lean_object* v_k_814_, uint8_t v_nondep_815_, uint8_t v_kind_816_, lean_object* v___y_817_, lean_object* v___y_818_, lean_object* v___y_819_, lean_object* v___y_820_, lean_object* v___y_821_, lean_object* v___y_822_){
_start:
{
lean_object* v___f_824_; lean_object* v___x_825_; 
lean_inc(v___y_818_);
lean_inc(v___y_817_);
v___f_824_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23_spec__25___redArg___lam__0___boxed), 9, 3);
lean_closure_set(v___f_824_, 0, v_k_814_);
lean_closure_set(v___f_824_, 1, v___y_817_);
lean_closure_set(v___f_824_, 2, v___y_818_);
v___x_825_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_box(0), v_name_811_, v_type_812_, v_val_813_, v___f_824_, v_nondep_815_, v_kind_816_, v___y_819_, v___y_820_, v___y_821_, v___y_822_);
if (lean_ptr_tag(v___x_825_) == 0)
{
return v___x_825_;
}
else
{
lean_object* v_a_826_; lean_object* v___x_828_; uint8_t v_isShared_829_; uint8_t v_isSharedCheck_833_; 
v_a_826_ = lean_ctor_get(v___x_825_, 0);
v_isSharedCheck_833_ = !lean_is_exclusive(v___x_825_);
if (v_isSharedCheck_833_ == 0)
{
v___x_828_ = v___x_825_;
v_isShared_829_ = v_isSharedCheck_833_;
goto v_resetjp_827_;
}
else
{
lean_inc(v_a_826_);
lean_dec(v___x_825_);
v___x_828_ = lean_box(0);
v_isShared_829_ = v_isSharedCheck_833_;
goto v_resetjp_827_;
}
v_resetjp_827_:
{
lean_object* v___x_831_; 
if (v_isShared_829_ == 0)
{
v___x_831_ = v___x_828_;
goto v_reusejp_830_;
}
else
{
lean_object* v_reuseFailAlloc_832_; 
v_reuseFailAlloc_832_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_832_, 0, v_a_826_);
v___x_831_ = v_reuseFailAlloc_832_;
goto v_reusejp_830_;
}
v_reusejp_830_:
{
return v___x_831_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27_spec__30___redArg___boxed(lean_object* v_name_834_, lean_object* v_type_835_, lean_object* v_val_836_, lean_object* v_k_837_, lean_object* v_nondep_838_, lean_object* v_kind_839_, lean_object* v___y_840_, lean_object* v___y_841_, lean_object* v___y_842_, lean_object* v___y_843_, lean_object* v___y_844_, lean_object* v___y_845_, lean_object* v___y_846_){
_start:
{
uint8_t v_nondep_boxed_847_; uint8_t v_kind_boxed_848_; lean_object* v_res_849_; 
v_nondep_boxed_847_ = lean_unbox(v_nondep_838_);
v_kind_boxed_848_ = lean_unbox(v_kind_839_);
v_res_849_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27_spec__30___redArg(v_name_834_, v_type_835_, v_val_836_, v_k_837_, v_nondep_boxed_847_, v_kind_boxed_848_, v___y_840_, v___y_841_, v___y_842_, v___y_843_, v___y_844_, v___y_845_);
lean_dec(v___y_845_);
lean_dec_ref(v___y_844_);
lean_dec(v___y_843_);
lean_dec_ref(v___y_842_);
lean_dec(v___y_841_);
lean_dec(v___y_840_);
return v_res_849_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__21___redArg(lean_object* v_a_850_, lean_object* v_b_851_, lean_object* v_x_852_){
_start:
{
if (!lean_is_scalar(v_x_852_))
{
lean_object* v_key_853_; lean_object* v_value_854_; lean_object* v_tail_855_; lean_object* v___x_857_; uint8_t v_isShared_858_; uint8_t v_isSharedCheck_867_; 
v_key_853_ = lean_ctor_get(v_x_852_, 0);
v_value_854_ = lean_ctor_get(v_x_852_, 1);
v_tail_855_ = lean_ctor_get(v_x_852_, 2);
v_isSharedCheck_867_ = !lean_is_exclusive(v_x_852_);
if (v_isSharedCheck_867_ == 0)
{
v___x_857_ = v_x_852_;
v_isShared_858_ = v_isSharedCheck_867_;
goto v_resetjp_856_;
}
else
{
lean_inc(v_tail_855_);
lean_inc(v_value_854_);
lean_inc(v_key_853_);
lean_dec(v_x_852_);
v___x_857_ = lean_box(0);
v_isShared_858_ = v_isSharedCheck_867_;
goto v_resetjp_856_;
}
v_resetjp_856_:
{
uint8_t v___x_859_; 
v___x_859_ = lean_expr_eqv(v_key_853_, v_a_850_);
if (v___x_859_ == 0)
{
lean_object* v___x_860_; lean_object* v___x_862_; 
v___x_860_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__21___redArg(v_a_850_, v_b_851_, v_tail_855_);
if (v_isShared_858_ == 0)
{
lean_ctor_set(v___x_857_, 2, v___x_860_);
v___x_862_ = v___x_857_;
goto v_reusejp_861_;
}
else
{
lean_object* v_reuseFailAlloc_863_; 
v_reuseFailAlloc_863_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_863_, 0, v_key_853_);
lean_ctor_set(v_reuseFailAlloc_863_, 1, v_value_854_);
lean_ctor_set(v_reuseFailAlloc_863_, 2, v___x_860_);
v___x_862_ = v_reuseFailAlloc_863_;
goto v_reusejp_861_;
}
v_reusejp_861_:
{
return v___x_862_;
}
}
else
{
lean_object* v___x_865_; 
lean_dec(v_value_854_);
lean_dec(v_key_853_);
if (v_isShared_858_ == 0)
{
lean_ctor_set(v___x_857_, 1, v_b_851_);
lean_ctor_set(v___x_857_, 0, v_a_850_);
v___x_865_ = v___x_857_;
goto v_reusejp_864_;
}
else
{
lean_object* v_reuseFailAlloc_866_; 
v_reuseFailAlloc_866_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_866_, 0, v_a_850_);
lean_ctor_set(v_reuseFailAlloc_866_, 1, v_b_851_);
lean_ctor_set(v_reuseFailAlloc_866_, 2, v_tail_855_);
v___x_865_ = v_reuseFailAlloc_866_;
goto v_reusejp_864_;
}
v_reusejp_864_:
{
return v___x_865_;
}
}
}
}
else
{
lean_dec(v_b_851_);
lean_dec_ref(v_a_850_);
return v_x_852_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__19___redArg(lean_object* v_a_868_, lean_object* v_x_869_){
_start:
{
if (!lean_is_scalar(v_x_869_))
{
lean_object* v_key_871_; lean_object* v_tail_872_; uint8_t v___x_873_; 
v_key_871_ = lean_ctor_get(v_x_869_, 0);
v_tail_872_ = lean_ctor_get(v_x_869_, 2);
v___x_873_ = lean_expr_eqv(v_key_871_, v_a_868_);
if (v___x_873_ == 0)
{
v_x_869_ = v_tail_872_;
goto _start;
}
else
{
return v___x_873_;
}
}
else
{
uint8_t v___x_870_; 
v___x_870_ = 0;
return v___x_870_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__19___redArg___boxed(lean_object* v_a_875_, lean_object* v_x_876_){
_start:
{
uint8_t v_res_877_; lean_object* v_r_878_; 
v_res_877_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__19___redArg(v_a_875_, v_x_876_);
lean_dec(v_x_876_);
lean_dec_ref(v_a_875_);
v_r_878_ = lean_box(v_res_877_);
return v_r_878_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__20_spec__21_spec__25___redArg(lean_object* v_x_879_, lean_object* v_x_880_){
_start:
{
if (!lean_is_scalar(v_x_880_))
{
lean_object* v_key_881_; lean_object* v_value_882_; lean_object* v_tail_883_; lean_object* v___x_885_; uint8_t v_isShared_886_; uint8_t v_isSharedCheck_906_; 
v_key_881_ = lean_ctor_get(v_x_880_, 0);
v_value_882_ = lean_ctor_get(v_x_880_, 1);
v_tail_883_ = lean_ctor_get(v_x_880_, 2);
v_isSharedCheck_906_ = !lean_is_exclusive(v_x_880_);
if (v_isSharedCheck_906_ == 0)
{
v___x_885_ = v_x_880_;
v_isShared_886_ = v_isSharedCheck_906_;
goto v_resetjp_884_;
}
else
{
lean_inc(v_tail_883_);
lean_inc(v_value_882_);
lean_inc(v_key_881_);
lean_dec(v_x_880_);
v___x_885_ = lean_box(0);
v_isShared_886_ = v_isSharedCheck_906_;
goto v_resetjp_884_;
}
v_resetjp_884_:
{
lean_object* v___x_887_; uint64_t v___x_888_; uint64_t v___x_889_; uint64_t v___x_890_; uint64_t v_fold_891_; uint64_t v___x_892_; uint64_t v___x_893_; uint64_t v___x_894_; size_t v___x_895_; size_t v___x_896_; size_t v___x_897_; size_t v___x_898_; size_t v___x_899_; lean_object* v___x_900_; lean_object* v___x_902_; 
v___x_887_ = lean_array_get_size(v_x_879_);
v___x_888_ = l_Lean_Expr_hash(v_key_881_);
v___x_889_ = 32ULL;
v___x_890_ = lean_uint64_shift_right(v___x_888_, v___x_889_);
v_fold_891_ = lean_uint64_xor(v___x_888_, v___x_890_);
v___x_892_ = 16ULL;
v___x_893_ = lean_uint64_shift_right(v_fold_891_, v___x_892_);
v___x_894_ = lean_uint64_xor(v_fold_891_, v___x_893_);
v___x_895_ = lean_uint64_to_usize(v___x_894_);
v___x_896_ = lean_usize_of_nat(v___x_887_);
v___x_897_ = ((size_t)1ULL);
v___x_898_ = lean_usize_sub(v___x_896_, v___x_897_);
v___x_899_ = lean_usize_land(v___x_895_, v___x_898_);
v___x_900_ = lean_array_uget_borrowed(v_x_879_, v___x_899_);
lean_inc(v___x_900_);
if (v_isShared_886_ == 0)
{
lean_ctor_set(v___x_885_, 2, v___x_900_);
v___x_902_ = v___x_885_;
goto v_reusejp_901_;
}
else
{
lean_object* v_reuseFailAlloc_905_; 
v_reuseFailAlloc_905_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_905_, 0, v_key_881_);
lean_ctor_set(v_reuseFailAlloc_905_, 1, v_value_882_);
lean_ctor_set(v_reuseFailAlloc_905_, 2, v___x_900_);
v___x_902_ = v_reuseFailAlloc_905_;
goto v_reusejp_901_;
}
v_reusejp_901_:
{
lean_object* v___x_903_; 
v___x_903_ = lean_array_uset(v_x_879_, v___x_899_, v___x_902_);
v_x_879_ = v___x_903_;
v_x_880_ = v_tail_883_;
goto _start;
}
}
}
else
{
return v_x_879_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__20_spec__21___redArg(lean_object* v_i_907_, lean_object* v_source_908_, lean_object* v_target_909_){
_start:
{
lean_object* v___x_910_; uint8_t v___x_911_; 
v___x_910_ = lean_array_get_size(v_source_908_);
v___x_911_ = lean_nat_dec_lt(v_i_907_, v___x_910_);
if (v___x_911_ == 0)
{
lean_dec_ref(v_source_908_);
lean_dec(v_i_907_);
return v_target_909_;
}
else
{
lean_object* v_xs_912_; lean_object* v_es_913_; lean_object* v___x_914_; lean_object* v_source_915_; lean_object* v_target_916_; lean_object* v___x_917_; lean_object* v___x_918_; 
v_xs_912_ = lean_ensure_exclusive_array(v_source_908_);
v_es_913_ = lean_array_fget_borrowed(v_xs_912_, v_i_907_);
v___x_914_ = lean_box(0);
v_source_915_ = lean_array_fset_exclusive_no_dec(v_xs_912_, v_i_907_, v___x_914_);
v_target_916_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__20_spec__21_spec__25___redArg(v_target_909_, v_es_913_);
v___x_917_ = lean_unsigned_to_nat(1u);
v___x_918_ = lean_nat_add(v_i_907_, v___x_917_);
lean_dec(v_i_907_);
v_i_907_ = v___x_918_;
v_source_908_ = v_source_915_;
v_target_909_ = v_target_916_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__20___redArg(lean_object* v_data_920_){
_start:
{
lean_object* v___x_921_; lean_object* v___x_922_; lean_object* v_nbuckets_923_; lean_object* v___x_924_; lean_object* v___x_925_; lean_object* v___x_926_; lean_object* v___x_927_; lean_object* v___x_928_; 
v___x_921_ = lean_array_get_size(v_data_920_);
v___x_922_ = lean_unsigned_to_nat(2u);
v_nbuckets_923_ = lean_nat_mul(v___x_921_, v___x_922_);
v___x_924_ = lean_unsigned_to_nat(0u);
v___x_925_ = lean_box(0);
v___x_926_ = lean_mk_array(v_nbuckets_923_, v___x_925_);
v___x_927_ = lean_array_propagate_mark(v_data_920_, v___x_926_);
v___x_928_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__20_spec__21___redArg(v___x_924_, v_data_920_, v___x_927_);
return v___x_928_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12___redArg(lean_object* v_m_929_, lean_object* v_a_930_, lean_object* v_b_931_){
_start:
{
lean_object* v_size_932_; lean_object* v_buckets_933_; lean_object* v___x_935_; uint8_t v_isShared_936_; uint8_t v_isSharedCheck_976_; 
v_size_932_ = lean_ctor_get(v_m_929_, 0);
v_buckets_933_ = lean_ctor_get(v_m_929_, 1);
v_isSharedCheck_976_ = !lean_is_exclusive(v_m_929_);
if (v_isSharedCheck_976_ == 0)
{
v___x_935_ = v_m_929_;
v_isShared_936_ = v_isSharedCheck_976_;
goto v_resetjp_934_;
}
else
{
lean_inc(v_buckets_933_);
lean_inc(v_size_932_);
lean_dec(v_m_929_);
v___x_935_ = lean_box(0);
v_isShared_936_ = v_isSharedCheck_976_;
goto v_resetjp_934_;
}
v_resetjp_934_:
{
lean_object* v___x_937_; uint64_t v___x_938_; uint64_t v___x_939_; uint64_t v___x_940_; uint64_t v_fold_941_; uint64_t v___x_942_; uint64_t v___x_943_; uint64_t v___x_944_; size_t v___x_945_; size_t v___x_946_; size_t v___x_947_; size_t v___x_948_; size_t v___x_949_; lean_object* v_bkt_950_; uint8_t v___x_951_; 
v___x_937_ = lean_array_get_size(v_buckets_933_);
v___x_938_ = l_Lean_Expr_hash(v_a_930_);
v___x_939_ = 32ULL;
v___x_940_ = lean_uint64_shift_right(v___x_938_, v___x_939_);
v_fold_941_ = lean_uint64_xor(v___x_938_, v___x_940_);
v___x_942_ = 16ULL;
v___x_943_ = lean_uint64_shift_right(v_fold_941_, v___x_942_);
v___x_944_ = lean_uint64_xor(v_fold_941_, v___x_943_);
v___x_945_ = lean_uint64_to_usize(v___x_944_);
v___x_946_ = lean_usize_of_nat(v___x_937_);
v___x_947_ = ((size_t)1ULL);
v___x_948_ = lean_usize_sub(v___x_946_, v___x_947_);
v___x_949_ = lean_usize_land(v___x_945_, v___x_948_);
v_bkt_950_ = lean_array_uget_borrowed(v_buckets_933_, v___x_949_);
v___x_951_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__19___redArg(v_a_930_, v_bkt_950_);
if (v___x_951_ == 0)
{
lean_object* v___x_952_; lean_object* v_size_x27_953_; lean_object* v___x_954_; lean_object* v_buckets_x27_955_; lean_object* v___x_956_; lean_object* v___x_957_; lean_object* v___x_958_; lean_object* v___x_959_; lean_object* v___x_960_; uint8_t v___x_961_; 
v___x_952_ = lean_unsigned_to_nat(1u);
v_size_x27_953_ = lean_nat_add(v_size_932_, v___x_952_);
lean_dec(v_size_932_);
lean_inc(v_bkt_950_);
v___x_954_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_954_, 0, v_a_930_);
lean_ctor_set(v___x_954_, 1, v_b_931_);
lean_ctor_set(v___x_954_, 2, v_bkt_950_);
v_buckets_x27_955_ = lean_array_uset(v_buckets_933_, v___x_949_, v___x_954_);
v___x_956_ = lean_unsigned_to_nat(4u);
v___x_957_ = lean_nat_mul(v_size_x27_953_, v___x_956_);
v___x_958_ = lean_unsigned_to_nat(3u);
v___x_959_ = lean_nat_div(v___x_957_, v___x_958_);
lean_dec(v___x_957_);
v___x_960_ = lean_array_get_size(v_buckets_x27_955_);
v___x_961_ = lean_nat_dec_le(v___x_959_, v___x_960_);
lean_dec(v___x_959_);
if (v___x_961_ == 0)
{
lean_object* v_val_962_; lean_object* v___x_964_; 
v_val_962_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__20___redArg(v_buckets_x27_955_);
if (v_isShared_936_ == 0)
{
lean_ctor_set(v___x_935_, 1, v_val_962_);
lean_ctor_set(v___x_935_, 0, v_size_x27_953_);
v___x_964_ = v___x_935_;
goto v_reusejp_963_;
}
else
{
lean_object* v_reuseFailAlloc_965_; 
v_reuseFailAlloc_965_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_965_, 0, v_size_x27_953_);
lean_ctor_set(v_reuseFailAlloc_965_, 1, v_val_962_);
v___x_964_ = v_reuseFailAlloc_965_;
goto v_reusejp_963_;
}
v_reusejp_963_:
{
return v___x_964_;
}
}
else
{
lean_object* v___x_967_; 
if (v_isShared_936_ == 0)
{
lean_ctor_set(v___x_935_, 1, v_buckets_x27_955_);
lean_ctor_set(v___x_935_, 0, v_size_x27_953_);
v___x_967_ = v___x_935_;
goto v_reusejp_966_;
}
else
{
lean_object* v_reuseFailAlloc_968_; 
v_reuseFailAlloc_968_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_968_, 0, v_size_x27_953_);
lean_ctor_set(v_reuseFailAlloc_968_, 1, v_buckets_x27_955_);
v___x_967_ = v_reuseFailAlloc_968_;
goto v_reusejp_966_;
}
v_reusejp_966_:
{
return v___x_967_;
}
}
}
else
{
lean_object* v___x_969_; lean_object* v_buckets_x27_970_; lean_object* v___x_971_; lean_object* v___x_972_; lean_object* v___x_974_; 
lean_inc(v_bkt_950_);
v___x_969_ = lean_box(0);
v_buckets_x27_970_ = lean_array_uset(v_buckets_933_, v___x_949_, v___x_969_);
v___x_971_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__21___redArg(v_a_930_, v_b_931_, v_bkt_950_);
v___x_972_ = lean_array_uset(v_buckets_x27_970_, v___x_949_, v___x_971_);
if (v_isShared_936_ == 0)
{
lean_ctor_set(v___x_935_, 1, v___x_972_);
v___x_974_ = v___x_935_;
goto v_reusejp_973_;
}
else
{
lean_object* v_reuseFailAlloc_975_; 
v_reuseFailAlloc_975_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_975_, 0, v_size_932_);
lean_ctor_set(v_reuseFailAlloc_975_, 1, v___x_972_);
v___x_974_ = v_reuseFailAlloc_975_;
goto v_reusejp_973_;
}
v_reusejp_973_:
{
return v___x_974_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8___lam__1(lean_object* v_a_977_, lean_object* v_e_978_, lean_object* v_a_979_){
_start:
{
lean_object* v___x_981_; lean_object* v___x_982_; lean_object* v___x_983_; lean_object* v___x_984_; 
v___x_981_ = lean_st_ref_take(v_a_977_);
v___x_982_ = lean_box(0);
v___x_983_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12___redArg(v___x_981_, v_e_978_, v_a_979_);
v___x_984_ = lean_st_ref_put(v_a_977_, v___x_983_);
return v___x_982_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8___lam__1___boxed(lean_object* v_a_985_, lean_object* v_e_986_, lean_object* v_a_987_, lean_object* v___y_988_){
_start:
{
lean_object* v_res_989_; 
v_res_989_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8___lam__1(v_a_985_, v_e_986_, v_a_987_);
lean_dec(v_a_985_);
return v_res_989_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23___lam__0___boxed(lean_object* v_fvars_990_, lean_object* v_fn_991_, lean_object* v_body_992_, lean_object* v_x_993_, lean_object* v___y_994_, lean_object* v___y_995_, lean_object* v___y_996_, lean_object* v___y_997_, lean_object* v___y_998_, lean_object* v___y_999_, lean_object* v___y_1000_){
_start:
{
lean_object* v_res_1001_; 
v_res_1001_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23___lam__0(v_fvars_990_, v_fn_991_, v_body_992_, v_x_993_, v___y_994_, v___y_995_, v___y_996_, v___y_997_, v___y_998_, v___y_999_);
lean_dec(v___y_999_);
lean_dec_ref(v___y_998_);
lean_dec(v___y_997_);
lean_dec_ref(v___y_996_);
lean_dec(v___y_995_);
lean_dec(v___y_994_);
return v_res_1001_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13(lean_object* v_fn_1004_, lean_object* v_e_1005_, lean_object* v___y_1006_, lean_object* v___y_1007_, lean_object* v___y_1008_, lean_object* v___y_1009_, lean_object* v___y_1010_, lean_object* v___y_1011_){
_start:
{
lean_object* v___x_1013_; lean_object* v___x_1014_; 
v___x_1013_ = ((lean_object*)(l_Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13___closed__0));
v___x_1014_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23(v_fn_1004_, v___x_1013_, v_e_1005_, v___y_1006_, v___y_1007_, v___y_1008_, v___y_1009_, v___y_1010_, v___y_1011_);
return v___x_1014_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14_spec__25___lam__0(lean_object* v_fvars_1015_, lean_object* v_fn_1016_, lean_object* v_body_1017_, lean_object* v_x_1018_, lean_object* v___y_1019_, lean_object* v___y_1020_, lean_object* v___y_1021_, lean_object* v___y_1022_, lean_object* v___y_1023_, lean_object* v___y_1024_){
_start:
{
lean_object* v___x_1026_; lean_object* v___x_1027_; 
v___x_1026_ = lean_array_push(v_fvars_1015_, v_x_1018_);
v___x_1027_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14_spec__25(v_fn_1016_, v___x_1026_, v_body_1017_, v___y_1019_, v___y_1020_, v___y_1021_, v___y_1022_, v___y_1023_, v___y_1024_);
return v___x_1027_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14_spec__25___lam__0___boxed(lean_object* v_fvars_1028_, lean_object* v_fn_1029_, lean_object* v_body_1030_, lean_object* v_x_1031_, lean_object* v___y_1032_, lean_object* v___y_1033_, lean_object* v___y_1034_, lean_object* v___y_1035_, lean_object* v___y_1036_, lean_object* v___y_1037_, lean_object* v___y_1038_){
_start:
{
lean_object* v_res_1039_; 
v_res_1039_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14_spec__25___lam__0(v_fvars_1028_, v_fn_1029_, v_body_1030_, v_x_1031_, v___y_1032_, v___y_1033_, v___y_1034_, v___y_1035_, v___y_1036_, v___y_1037_);
lean_dec(v___y_1037_);
lean_dec_ref(v___y_1036_);
lean_dec(v___y_1035_);
lean_dec_ref(v___y_1034_);
lean_dec(v___y_1033_);
lean_dec(v___y_1032_);
return v_res_1039_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14_spec__25(lean_object* v_fn_1040_, lean_object* v_fvars_1041_, lean_object* v_a_1042_, lean_object* v___y_1043_, lean_object* v___y_1044_, lean_object* v___y_1045_, lean_object* v___y_1046_, lean_object* v___y_1047_, lean_object* v___y_1048_){
_start:
{
if (lean_ptr_tag(v_a_1042_) == 6)
{
lean_object* v_binderName_1050_; lean_object* v_binderType_1051_; lean_object* v_body_1052_; uint8_t v_binderInfo_1053_; lean_object* v___f_1054_; lean_object* v_d_1055_; lean_object* v___x_1056_; 
v_binderName_1050_ = lean_ctor_get(v_a_1042_, 0);
lean_inc(v_binderName_1050_);
v_binderType_1051_ = lean_ctor_get(v_a_1042_, 1);
lean_inc_ref(v_binderType_1051_);
v_body_1052_ = lean_ctor_get(v_a_1042_, 2);
lean_inc_ref(v_body_1052_);
v_binderInfo_1053_ = lean_ctor_get_uint8(v_a_1042_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_a_1042_, 3);
lean_inc_ref(v_fn_1040_);
lean_inc_ref(v_fvars_1041_);
v___f_1054_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14_spec__25___lam__0___boxed), 11, 3);
lean_closure_set(v___f_1054_, 0, v_fvars_1041_);
lean_closure_set(v___f_1054_, 1, v_fn_1040_);
lean_closure_set(v___f_1054_, 2, v_body_1052_);
v_d_1055_ = lean_expr_instantiate_rev(v_binderType_1051_, v_fvars_1041_);
lean_dec_ref(v_fvars_1041_);
lean_dec_ref(v_binderType_1051_);
lean_inc_ref(v_d_1055_);
v___x_1056_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8(v_fn_1040_, v_d_1055_, v___y_1043_, v___y_1044_, v___y_1045_, v___y_1046_, v___y_1047_, v___y_1048_);
if (lean_ptr_tag(v___x_1056_) == 0)
{
uint8_t v___x_1057_; lean_object* v___x_1058_; 
lean_dec_ref_known(v___x_1056_, 1);
v___x_1057_ = 0;
v___x_1058_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23_spec__25___redArg(v_binderName_1050_, v_binderInfo_1053_, v_d_1055_, v___f_1054_, v___x_1057_, v___y_1043_, v___y_1044_, v___y_1045_, v___y_1046_, v___y_1047_, v___y_1048_);
return v___x_1058_;
}
else
{
lean_dec_ref(v_d_1055_);
lean_dec_ref(v___f_1054_);
lean_dec(v_binderName_1050_);
return v___x_1056_;
}
}
else
{
lean_object* v___x_1059_; lean_object* v___x_1060_; 
v___x_1059_ = lean_expr_instantiate_rev(v_a_1042_, v_fvars_1041_);
lean_dec_ref(v_fvars_1041_);
lean_dec_ref(v_a_1042_);
v___x_1060_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8(v_fn_1040_, v___x_1059_, v___y_1043_, v___y_1044_, v___y_1045_, v___y_1046_, v___y_1047_, v___y_1048_);
return v___x_1060_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14(lean_object* v_fn_1061_, lean_object* v_e_1062_, lean_object* v___y_1063_, lean_object* v___y_1064_, lean_object* v___y_1065_, lean_object* v___y_1066_, lean_object* v___y_1067_, lean_object* v___y_1068_){
_start:
{
lean_object* v___x_1070_; lean_object* v___x_1071_; 
v___x_1070_ = ((lean_object*)(l_Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13___closed__0));
v___x_1071_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14_spec__25(v_fn_1061_, v___x_1070_, v_e_1062_, v___y_1063_, v___y_1064_, v___y_1065_, v___y_1066_, v___y_1067_, v___y_1068_);
return v___x_1071_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27___lam__0(lean_object* v_fvars_1072_, lean_object* v_fn_1073_, lean_object* v_body_1074_, lean_object* v_x_1075_, lean_object* v___y_1076_, lean_object* v___y_1077_, lean_object* v___y_1078_, lean_object* v___y_1079_, lean_object* v___y_1080_, lean_object* v___y_1081_){
_start:
{
lean_object* v___x_1083_; lean_object* v___x_1084_; 
v___x_1083_ = lean_array_push(v_fvars_1072_, v_x_1075_);
v___x_1084_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27(v_fn_1073_, v___x_1083_, v_body_1074_, v___y_1076_, v___y_1077_, v___y_1078_, v___y_1079_, v___y_1080_, v___y_1081_);
return v___x_1084_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27___lam__0___boxed(lean_object* v_fvars_1085_, lean_object* v_fn_1086_, lean_object* v_body_1087_, lean_object* v_x_1088_, lean_object* v___y_1089_, lean_object* v___y_1090_, lean_object* v___y_1091_, lean_object* v___y_1092_, lean_object* v___y_1093_, lean_object* v___y_1094_, lean_object* v___y_1095_){
_start:
{
lean_object* v_res_1096_; 
v_res_1096_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27___lam__0(v_fvars_1085_, v_fn_1086_, v_body_1087_, v_x_1088_, v___y_1089_, v___y_1090_, v___y_1091_, v___y_1092_, v___y_1093_, v___y_1094_);
lean_dec(v___y_1094_);
lean_dec_ref(v___y_1093_);
lean_dec(v___y_1092_);
lean_dec_ref(v___y_1091_);
lean_dec(v___y_1090_);
lean_dec(v___y_1089_);
return v_res_1096_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27(lean_object* v_fn_1097_, lean_object* v_fvars_1098_, lean_object* v_a_1099_, lean_object* v___y_1100_, lean_object* v___y_1101_, lean_object* v___y_1102_, lean_object* v___y_1103_, lean_object* v___y_1104_, lean_object* v___y_1105_){
_start:
{
if (lean_ptr_tag(v_a_1099_) == 8)
{
lean_object* v_declName_1107_; lean_object* v_type_1108_; lean_object* v_value_1109_; lean_object* v_body_1110_; lean_object* v___f_1111_; lean_object* v_d_1112_; lean_object* v_v_1113_; lean_object* v___x_1114_; 
v_declName_1107_ = lean_ctor_get(v_a_1099_, 0);
lean_inc(v_declName_1107_);
v_type_1108_ = lean_ctor_get(v_a_1099_, 1);
lean_inc_ref(v_type_1108_);
v_value_1109_ = lean_ctor_get(v_a_1099_, 2);
lean_inc_ref(v_value_1109_);
v_body_1110_ = lean_ctor_get(v_a_1099_, 3);
lean_inc_ref(v_body_1110_);
lean_dec_ref_known(v_a_1099_, 4);
lean_inc_ref_n(v_fn_1097_, 2);
lean_inc_ref(v_fvars_1098_);
v___f_1111_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27___lam__0___boxed), 11, 3);
lean_closure_set(v___f_1111_, 0, v_fvars_1098_);
lean_closure_set(v___f_1111_, 1, v_fn_1097_);
lean_closure_set(v___f_1111_, 2, v_body_1110_);
v_d_1112_ = lean_expr_instantiate_rev(v_type_1108_, v_fvars_1098_);
lean_dec_ref(v_type_1108_);
v_v_1113_ = lean_expr_instantiate_rev(v_value_1109_, v_fvars_1098_);
lean_dec_ref(v_fvars_1098_);
lean_dec_ref(v_value_1109_);
lean_inc_ref(v_d_1112_);
v___x_1114_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8(v_fn_1097_, v_d_1112_, v___y_1100_, v___y_1101_, v___y_1102_, v___y_1103_, v___y_1104_, v___y_1105_);
if (lean_ptr_tag(v___x_1114_) == 0)
{
lean_object* v___x_1115_; 
lean_dec_ref_known(v___x_1114_, 1);
lean_inc_ref(v_v_1113_);
v___x_1115_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8(v_fn_1097_, v_v_1113_, v___y_1100_, v___y_1101_, v___y_1102_, v___y_1103_, v___y_1104_, v___y_1105_);
if (lean_ptr_tag(v___x_1115_) == 0)
{
uint8_t v___x_1116_; uint8_t v___x_1117_; lean_object* v___x_1118_; 
lean_dec_ref_known(v___x_1115_, 1);
v___x_1116_ = 0;
v___x_1117_ = 0;
v___x_1118_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27_spec__30___redArg(v_declName_1107_, v_d_1112_, v_v_1113_, v___f_1111_, v___x_1116_, v___x_1117_, v___y_1100_, v___y_1101_, v___y_1102_, v___y_1103_, v___y_1104_, v___y_1105_);
return v___x_1118_;
}
else
{
lean_dec_ref(v_v_1113_);
lean_dec_ref(v_d_1112_);
lean_dec_ref(v___f_1111_);
lean_dec(v_declName_1107_);
return v___x_1115_;
}
}
else
{
lean_dec_ref(v_v_1113_);
lean_dec_ref(v_d_1112_);
lean_dec_ref(v___f_1111_);
lean_dec(v_declName_1107_);
lean_dec_ref(v_fn_1097_);
return v___x_1114_;
}
}
else
{
lean_object* v___x_1119_; lean_object* v___x_1120_; 
v___x_1119_ = lean_expr_instantiate_rev(v_a_1099_, v_fvars_1098_);
lean_dec_ref(v_fvars_1098_);
lean_dec_ref(v_a_1099_);
v___x_1120_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8(v_fn_1097_, v___x_1119_, v___y_1100_, v___y_1101_, v___y_1102_, v___y_1103_, v___y_1104_, v___y_1105_);
return v___x_1120_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15(lean_object* v_fn_1121_, lean_object* v_e_1122_, lean_object* v___y_1123_, lean_object* v___y_1124_, lean_object* v___y_1125_, lean_object* v___y_1126_, lean_object* v___y_1127_, lean_object* v___y_1128_){
_start:
{
lean_object* v___x_1130_; lean_object* v___x_1131_; 
v___x_1130_ = ((lean_object*)(l_Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13___closed__0));
v___x_1131_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27(v_fn_1121_, v___x_1130_, v_e_1122_, v___y_1123_, v___y_1124_, v___y_1125_, v___y_1126_, v___y_1127_, v___y_1128_);
return v___x_1131_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8(lean_object* v_fn_1132_, lean_object* v_e_1133_, lean_object* v_a_1134_, lean_object* v___y_1135_, lean_object* v___y_1136_, lean_object* v___y_1137_, lean_object* v___y_1138_, lean_object* v___y_1139_){
_start:
{
lean_object* v_a_1142_; lean_object* v___y_1154_; lean_object* v___x_1156_; lean_object* v___x_1157_; 
lean_inc(v_a_1134_);
v___x_1156_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_1156_, 0, lean_box(0));
lean_closure_set(v___x_1156_, 1, lean_box(0));
lean_closure_set(v___x_1156_, 2, v_a_1134_);
v___x_1157_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8___lam__0(lean_box(0), v___x_1156_, v___y_1135_, v___y_1136_, v___y_1137_, v___y_1138_, v___y_1139_);
if (lean_ptr_tag(v___x_1157_) == 0)
{
lean_object* v_a_1158_; lean_object* v___x_1160_; uint8_t v_isShared_1161_; uint8_t v_isSharedCheck_1191_; 
v_a_1158_ = lean_ctor_get(v___x_1157_, 0);
v_isSharedCheck_1191_ = !lean_is_exclusive(v___x_1157_);
if (v_isSharedCheck_1191_ == 0)
{
v___x_1160_ = v___x_1157_;
v_isShared_1161_ = v_isSharedCheck_1191_;
goto v_resetjp_1159_;
}
else
{
lean_inc(v_a_1158_);
lean_dec(v___x_1157_);
v___x_1160_ = lean_box(0);
v_isShared_1161_ = v_isSharedCheck_1191_;
goto v_resetjp_1159_;
}
v_resetjp_1159_:
{
lean_object* v___x_1162_; 
v___x_1162_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11___redArg(v_a_1158_, v_e_1133_);
lean_dec(v_a_1158_);
if (!lean_is_scalar(v___x_1162_))
{
lean_object* v_val_1187_; lean_object* v___x_1189_; 
lean_dec_ref(v_e_1133_);
lean_dec_ref(v_fn_1132_);
v_val_1187_ = lean_ctor_get(v___x_1162_, 0);
lean_inc(v_val_1187_);
lean_dec_ref_known(v___x_1162_, 1);
if (v_isShared_1161_ == 0)
{
lean_ctor_set(v___x_1160_, 0, v_val_1187_);
v___x_1189_ = v___x_1160_;
goto v_reusejp_1188_;
}
else
{
lean_object* v_reuseFailAlloc_1190_; 
v_reuseFailAlloc_1190_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1190_, 0, v_val_1187_);
v___x_1189_ = v_reuseFailAlloc_1190_;
goto v_reusejp_1188_;
}
v_reusejp_1188_:
{
return v___x_1189_;
}
}
else
{
lean_object* v___x_1163_; 
lean_del_object(v___x_1160_);
lean_inc_ref(v_fn_1132_);
lean_inc(v___y_1139_);
lean_inc_ref(v___y_1138_);
lean_inc(v___y_1137_);
lean_inc_ref(v___y_1136_);
lean_inc(v___y_1135_);
lean_inc_ref(v_e_1133_);
v___x_1163_ = lean_apply_7(v_fn_1132_, v_e_1133_, v___y_1135_, v___y_1136_, v___y_1137_, v___y_1138_, v___y_1139_, lean_box(0));
if (lean_ptr_tag(v___x_1163_) == 0)
{
lean_object* v_a_1164_; uint8_t v___x_1165_; 
v_a_1164_ = lean_ctor_get(v___x_1163_, 0);
lean_inc(v_a_1164_);
lean_dec_ref_known(v___x_1163_, 1);
v___x_1165_ = lean_unbox(v_a_1164_);
lean_dec(v_a_1164_);
if (v___x_1165_ == 0)
{
lean_object* v___x_1166_; 
lean_dec_ref(v_fn_1132_);
v___x_1166_ = lean_box(0);
v_a_1142_ = v___x_1166_;
goto v___jp_1141_;
}
else
{
switch(lean_ptr_tag(v_e_1133_))
{
case 7:
{
lean_object* v___x_1167_; 
lean_inc_ref(v_e_1133_);
v___x_1167_ = l_Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13(v_fn_1132_, v_e_1133_, v_a_1134_, v___y_1135_, v___y_1136_, v___y_1137_, v___y_1138_, v___y_1139_);
v___y_1154_ = v___x_1167_;
goto v___jp_1153_;
}
case 6:
{
lean_object* v___x_1168_; 
lean_inc_ref(v_e_1133_);
v___x_1168_ = l_Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14(v_fn_1132_, v_e_1133_, v_a_1134_, v___y_1135_, v___y_1136_, v___y_1137_, v___y_1138_, v___y_1139_);
v___y_1154_ = v___x_1168_;
goto v___jp_1153_;
}
case 8:
{
lean_object* v___x_1169_; 
lean_inc_ref(v_e_1133_);
v___x_1169_ = l_Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15(v_fn_1132_, v_e_1133_, v_a_1134_, v___y_1135_, v___y_1136_, v___y_1137_, v___y_1138_, v___y_1139_);
v___y_1154_ = v___x_1169_;
goto v___jp_1153_;
}
case 5:
{
lean_object* v_fn_1170_; lean_object* v_arg_1171_; lean_object* v___x_1172_; 
v_fn_1170_ = lean_ctor_get(v_e_1133_, 0);
v_arg_1171_ = lean_ctor_get(v_e_1133_, 1);
lean_inc_ref(v_fn_1170_);
lean_inc_ref(v_fn_1132_);
v___x_1172_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8(v_fn_1132_, v_fn_1170_, v_a_1134_, v___y_1135_, v___y_1136_, v___y_1137_, v___y_1138_, v___y_1139_);
if (lean_ptr_tag(v___x_1172_) == 0)
{
lean_object* v___x_1173_; 
lean_dec_ref_known(v___x_1172_, 1);
lean_inc_ref(v_arg_1171_);
v___x_1173_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8(v_fn_1132_, v_arg_1171_, v_a_1134_, v___y_1135_, v___y_1136_, v___y_1137_, v___y_1138_, v___y_1139_);
v___y_1154_ = v___x_1173_;
goto v___jp_1153_;
}
else
{
lean_dec_ref_known(v_e_1133_, 2);
lean_dec_ref(v_fn_1132_);
return v___x_1172_;
}
}
case 10:
{
lean_object* v_expr_1174_; lean_object* v___x_1175_; 
v_expr_1174_ = lean_ctor_get(v_e_1133_, 1);
lean_inc_ref(v_expr_1174_);
v___x_1175_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8(v_fn_1132_, v_expr_1174_, v_a_1134_, v___y_1135_, v___y_1136_, v___y_1137_, v___y_1138_, v___y_1139_);
v___y_1154_ = v___x_1175_;
goto v___jp_1153_;
}
case 11:
{
lean_object* v_struct_1176_; lean_object* v___x_1177_; 
v_struct_1176_ = lean_ctor_get(v_e_1133_, 2);
lean_inc_ref(v_struct_1176_);
v___x_1177_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8(v_fn_1132_, v_struct_1176_, v_a_1134_, v___y_1135_, v___y_1136_, v___y_1137_, v___y_1138_, v___y_1139_);
v___y_1154_ = v___x_1177_;
goto v___jp_1153_;
}
default: 
{
lean_object* v___x_1178_; 
lean_dec_ref(v_fn_1132_);
v___x_1178_ = lean_box(0);
v_a_1142_ = v___x_1178_;
goto v___jp_1141_;
}
}
}
}
else
{
lean_object* v_a_1179_; lean_object* v___x_1181_; uint8_t v_isShared_1182_; uint8_t v_isSharedCheck_1186_; 
lean_dec_ref(v_e_1133_);
lean_dec_ref(v_fn_1132_);
v_a_1179_ = lean_ctor_get(v___x_1163_, 0);
v_isSharedCheck_1186_ = !lean_is_exclusive(v___x_1163_);
if (v_isSharedCheck_1186_ == 0)
{
v___x_1181_ = v___x_1163_;
v_isShared_1182_ = v_isSharedCheck_1186_;
goto v_resetjp_1180_;
}
else
{
lean_inc(v_a_1179_);
lean_dec(v___x_1163_);
v___x_1181_ = lean_box(0);
v_isShared_1182_ = v_isSharedCheck_1186_;
goto v_resetjp_1180_;
}
v_resetjp_1180_:
{
lean_object* v___x_1184_; 
if (v_isShared_1182_ == 0)
{
v___x_1184_ = v___x_1181_;
goto v_reusejp_1183_;
}
else
{
lean_object* v_reuseFailAlloc_1185_; 
v_reuseFailAlloc_1185_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1185_, 0, v_a_1179_);
v___x_1184_ = v_reuseFailAlloc_1185_;
goto v_reusejp_1183_;
}
v_reusejp_1183_:
{
return v___x_1184_;
}
}
}
}
}
}
else
{
lean_object* v_a_1192_; lean_object* v___x_1194_; uint8_t v_isShared_1195_; uint8_t v_isSharedCheck_1199_; 
lean_dec_ref(v_e_1133_);
lean_dec_ref(v_fn_1132_);
v_a_1192_ = lean_ctor_get(v___x_1157_, 0);
v_isSharedCheck_1199_ = !lean_is_exclusive(v___x_1157_);
if (v_isSharedCheck_1199_ == 0)
{
v___x_1194_ = v___x_1157_;
v_isShared_1195_ = v_isSharedCheck_1199_;
goto v_resetjp_1193_;
}
else
{
lean_inc(v_a_1192_);
lean_dec(v___x_1157_);
v___x_1194_ = lean_box(0);
v_isShared_1195_ = v_isSharedCheck_1199_;
goto v_resetjp_1193_;
}
v_resetjp_1193_:
{
lean_object* v___x_1197_; 
if (v_isShared_1195_ == 0)
{
v___x_1197_ = v___x_1194_;
goto v_reusejp_1196_;
}
else
{
lean_object* v_reuseFailAlloc_1198_; 
v_reuseFailAlloc_1198_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1198_, 0, v_a_1192_);
v___x_1197_ = v_reuseFailAlloc_1198_;
goto v_reusejp_1196_;
}
v_reusejp_1196_:
{
return v___x_1197_;
}
}
}
v___jp_1141_:
{
lean_object* v___f_1143_; lean_object* v___x_1144_; 
lean_inc(v_a_1134_);
v___f_1143_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8___lam__1___boxed), 4, 3);
lean_closure_set(v___f_1143_, 0, v_a_1134_);
lean_closure_set(v___f_1143_, 1, v_e_1133_);
lean_closure_set(v___f_1143_, 2, v_a_1142_);
v___x_1144_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8___lam__0(lean_box(0), v___f_1143_, v___y_1135_, v___y_1136_, v___y_1137_, v___y_1138_, v___y_1139_);
if (lean_ptr_tag(v___x_1144_) == 0)
{
lean_object* v___x_1146_; uint8_t v_isShared_1147_; uint8_t v_isSharedCheck_1151_; 
v_isSharedCheck_1151_ = !lean_is_exclusive(v___x_1144_);
if (v_isSharedCheck_1151_ == 0)
{
lean_object* v_unused_1152_; 
v_unused_1152_ = lean_ctor_get(v___x_1144_, 0);
lean_dec(v_unused_1152_);
v___x_1146_ = v___x_1144_;
v_isShared_1147_ = v_isSharedCheck_1151_;
goto v_resetjp_1145_;
}
else
{
lean_dec(v___x_1144_);
v___x_1146_ = lean_box(0);
v_isShared_1147_ = v_isSharedCheck_1151_;
goto v_resetjp_1145_;
}
v_resetjp_1145_:
{
lean_object* v___x_1149_; 
if (v_isShared_1147_ == 0)
{
lean_ctor_set(v___x_1146_, 0, v_a_1142_);
v___x_1149_ = v___x_1146_;
goto v_reusejp_1148_;
}
else
{
lean_object* v_reuseFailAlloc_1150_; 
v_reuseFailAlloc_1150_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1150_, 0, v_a_1142_);
v___x_1149_ = v_reuseFailAlloc_1150_;
goto v_reusejp_1148_;
}
v_reusejp_1148_:
{
return v___x_1149_;
}
}
}
else
{
return v___x_1144_;
}
}
v___jp_1153_:
{
if (lean_ptr_tag(v___y_1154_) == 0)
{
lean_object* v_a_1155_; 
v_a_1155_ = lean_ctor_get(v___y_1154_, 0);
lean_inc(v_a_1155_);
lean_dec_ref_known(v___y_1154_, 1);
v_a_1142_ = v_a_1155_;
goto v___jp_1141_;
}
else
{
lean_dec_ref(v_e_1133_);
return v___y_1154_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23(lean_object* v_fn_1200_, lean_object* v_fvars_1201_, lean_object* v_a_1202_, lean_object* v___y_1203_, lean_object* v___y_1204_, lean_object* v___y_1205_, lean_object* v___y_1206_, lean_object* v___y_1207_, lean_object* v___y_1208_){
_start:
{
if (lean_ptr_tag(v_a_1202_) == 7)
{
lean_object* v_binderName_1210_; lean_object* v_binderType_1211_; lean_object* v_body_1212_; uint8_t v_binderInfo_1213_; lean_object* v___f_1214_; lean_object* v_d_1215_; lean_object* v___x_1216_; 
v_binderName_1210_ = lean_ctor_get(v_a_1202_, 0);
lean_inc(v_binderName_1210_);
v_binderType_1211_ = lean_ctor_get(v_a_1202_, 1);
lean_inc_ref(v_binderType_1211_);
v_body_1212_ = lean_ctor_get(v_a_1202_, 2);
lean_inc_ref(v_body_1212_);
v_binderInfo_1213_ = lean_ctor_get_uint8(v_a_1202_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_a_1202_, 3);
lean_inc_ref(v_fn_1200_);
lean_inc_ref(v_fvars_1201_);
v___f_1214_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23___lam__0___boxed), 11, 3);
lean_closure_set(v___f_1214_, 0, v_fvars_1201_);
lean_closure_set(v___f_1214_, 1, v_fn_1200_);
lean_closure_set(v___f_1214_, 2, v_body_1212_);
v_d_1215_ = lean_expr_instantiate_rev(v_binderType_1211_, v_fvars_1201_);
lean_dec_ref(v_fvars_1201_);
lean_dec_ref(v_binderType_1211_);
lean_inc_ref(v_d_1215_);
v___x_1216_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8(v_fn_1200_, v_d_1215_, v___y_1203_, v___y_1204_, v___y_1205_, v___y_1206_, v___y_1207_, v___y_1208_);
if (lean_ptr_tag(v___x_1216_) == 0)
{
uint8_t v___x_1217_; lean_object* v___x_1218_; 
lean_dec_ref_known(v___x_1216_, 1);
v___x_1217_ = 0;
v___x_1218_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23_spec__25___redArg(v_binderName_1210_, v_binderInfo_1213_, v_d_1215_, v___f_1214_, v___x_1217_, v___y_1203_, v___y_1204_, v___y_1205_, v___y_1206_, v___y_1207_, v___y_1208_);
return v___x_1218_;
}
else
{
lean_dec_ref(v_d_1215_);
lean_dec_ref(v___f_1214_);
lean_dec(v_binderName_1210_);
return v___x_1216_;
}
}
else
{
lean_object* v___x_1219_; lean_object* v___x_1220_; 
v___x_1219_ = lean_expr_instantiate_rev(v_a_1202_, v_fvars_1201_);
lean_dec_ref(v_fvars_1201_);
lean_dec_ref(v_a_1202_);
v___x_1220_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8(v_fn_1200_, v___x_1219_, v___y_1203_, v___y_1204_, v___y_1205_, v___y_1206_, v___y_1207_, v___y_1208_);
return v___x_1220_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23___lam__0(lean_object* v_fvars_1221_, lean_object* v_fn_1222_, lean_object* v_body_1223_, lean_object* v_x_1224_, lean_object* v___y_1225_, lean_object* v___y_1226_, lean_object* v___y_1227_, lean_object* v___y_1228_, lean_object* v___y_1229_, lean_object* v___y_1230_){
_start:
{
lean_object* v___x_1232_; lean_object* v___x_1233_; 
v___x_1232_ = lean_array_push(v_fvars_1221_, v_x_1224_);
v___x_1233_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23(v_fn_1222_, v___x_1232_, v_body_1223_, v___y_1225_, v___y_1226_, v___y_1227_, v___y_1228_, v___y_1229_, v___y_1230_);
return v___x_1233_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13___boxed(lean_object* v_fn_1234_, lean_object* v_e_1235_, lean_object* v___y_1236_, lean_object* v___y_1237_, lean_object* v___y_1238_, lean_object* v___y_1239_, lean_object* v___y_1240_, lean_object* v___y_1241_, lean_object* v___y_1242_){
_start:
{
lean_object* v_res_1243_; 
v_res_1243_ = l_Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13(v_fn_1234_, v_e_1235_, v___y_1236_, v___y_1237_, v___y_1238_, v___y_1239_, v___y_1240_, v___y_1241_);
lean_dec(v___y_1241_);
lean_dec_ref(v___y_1240_);
lean_dec(v___y_1239_);
lean_dec_ref(v___y_1238_);
lean_dec(v___y_1237_);
lean_dec(v___y_1236_);
return v_res_1243_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14___boxed(lean_object* v_fn_1244_, lean_object* v_e_1245_, lean_object* v___y_1246_, lean_object* v___y_1247_, lean_object* v___y_1248_, lean_object* v___y_1249_, lean_object* v___y_1250_, lean_object* v___y_1251_, lean_object* v___y_1252_){
_start:
{
lean_object* v_res_1253_; 
v_res_1253_ = l_Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14(v_fn_1244_, v_e_1245_, v___y_1246_, v___y_1247_, v___y_1248_, v___y_1249_, v___y_1250_, v___y_1251_);
lean_dec(v___y_1251_);
lean_dec_ref(v___y_1250_);
lean_dec(v___y_1249_);
lean_dec_ref(v___y_1248_);
lean_dec(v___y_1247_);
lean_dec(v___y_1246_);
return v_res_1253_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15___boxed(lean_object* v_fn_1254_, lean_object* v_e_1255_, lean_object* v___y_1256_, lean_object* v___y_1257_, lean_object* v___y_1258_, lean_object* v___y_1259_, lean_object* v___y_1260_, lean_object* v___y_1261_, lean_object* v___y_1262_){
_start:
{
lean_object* v_res_1263_; 
v_res_1263_ = l_Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15(v_fn_1254_, v_e_1255_, v___y_1256_, v___y_1257_, v___y_1258_, v___y_1259_, v___y_1260_, v___y_1261_);
lean_dec(v___y_1261_);
lean_dec_ref(v___y_1260_);
lean_dec(v___y_1259_);
lean_dec_ref(v___y_1258_);
lean_dec(v___y_1257_);
lean_dec(v___y_1256_);
return v_res_1263_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23___boxed(lean_object* v_fn_1264_, lean_object* v_fvars_1265_, lean_object* v_a_1266_, lean_object* v___y_1267_, lean_object* v___y_1268_, lean_object* v___y_1269_, lean_object* v___y_1270_, lean_object* v___y_1271_, lean_object* v___y_1272_, lean_object* v___y_1273_){
_start:
{
lean_object* v_res_1274_; 
v_res_1274_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23(v_fn_1264_, v_fvars_1265_, v_a_1266_, v___y_1267_, v___y_1268_, v___y_1269_, v___y_1270_, v___y_1271_, v___y_1272_);
lean_dec(v___y_1272_);
lean_dec_ref(v___y_1271_);
lean_dec(v___y_1270_);
lean_dec_ref(v___y_1269_);
lean_dec(v___y_1268_);
lean_dec(v___y_1267_);
return v_res_1274_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14_spec__25___boxed(lean_object* v_fn_1275_, lean_object* v_fvars_1276_, lean_object* v_a_1277_, lean_object* v___y_1278_, lean_object* v___y_1279_, lean_object* v___y_1280_, lean_object* v___y_1281_, lean_object* v___y_1282_, lean_object* v___y_1283_, lean_object* v___y_1284_){
_start:
{
lean_object* v_res_1285_; 
v_res_1285_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14_spec__25(v_fn_1275_, v_fvars_1276_, v_a_1277_, v___y_1278_, v___y_1279_, v___y_1280_, v___y_1281_, v___y_1282_, v___y_1283_);
lean_dec(v___y_1283_);
lean_dec_ref(v___y_1282_);
lean_dec(v___y_1281_);
lean_dec_ref(v___y_1280_);
lean_dec(v___y_1279_);
lean_dec(v___y_1278_);
return v_res_1285_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27___boxed(lean_object* v_fn_1286_, lean_object* v_fvars_1287_, lean_object* v_a_1288_, lean_object* v___y_1289_, lean_object* v___y_1290_, lean_object* v___y_1291_, lean_object* v___y_1292_, lean_object* v___y_1293_, lean_object* v___y_1294_, lean_object* v___y_1295_){
_start:
{
lean_object* v_res_1296_; 
v_res_1296_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27(v_fn_1286_, v_fvars_1287_, v_a_1288_, v___y_1289_, v___y_1290_, v___y_1291_, v___y_1292_, v___y_1293_, v___y_1294_);
lean_dec(v___y_1294_);
lean_dec_ref(v___y_1293_);
lean_dec(v___y_1292_);
lean_dec_ref(v___y_1291_);
lean_dec(v___y_1290_);
lean_dec(v___y_1289_);
return v_res_1296_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8___boxed(lean_object* v_fn_1297_, lean_object* v_e_1298_, lean_object* v_a_1299_, lean_object* v___y_1300_, lean_object* v___y_1301_, lean_object* v___y_1302_, lean_object* v___y_1303_, lean_object* v___y_1304_, lean_object* v___y_1305_){
_start:
{
lean_object* v_res_1306_; 
v_res_1306_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8(v_fn_1297_, v_e_1298_, v_a_1299_, v___y_1300_, v___y_1301_, v___y_1302_, v___y_1303_, v___y_1304_);
lean_dec(v___y_1304_);
lean_dec_ref(v___y_1303_);
lean_dec(v___y_1302_);
lean_dec_ref(v___y_1301_);
lean_dec(v___y_1300_);
lean_dec(v_a_1299_);
return v_res_1306_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___lam__0(lean_object* v_00_u03b1_1307_, lean_object* v_x_1308_, lean_object* v___y_1309_, lean_object* v___y_1310_, lean_object* v___y_1311_, lean_object* v___y_1312_, lean_object* v___y_1313_){
_start:
{
lean_object* v___x_1315_; lean_object* v___x_1316_; 
v___x_1315_ = lean_apply_1(v_x_1308_, lean_box(0));
v___x_1316_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1316_, 0, v___x_1315_);
return v___x_1316_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___lam__0___boxed(lean_object* v_00_u03b1_1317_, lean_object* v_x_1318_, lean_object* v___y_1319_, lean_object* v___y_1320_, lean_object* v___y_1321_, lean_object* v___y_1322_, lean_object* v___y_1323_, lean_object* v___y_1324_){
_start:
{
lean_object* v_res_1325_; 
v_res_1325_ = l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___lam__0(v_00_u03b1_1317_, v_x_1318_, v___y_1319_, v___y_1320_, v___y_1321_, v___y_1322_, v___y_1323_);
lean_dec(v___y_1323_);
lean_dec_ref(v___y_1322_);
lean_dec(v___y_1321_);
lean_dec_ref(v___y_1320_);
lean_dec(v___y_1319_);
return v_res_1325_;
}
}
static lean_object* _init_l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___closed__0(void){
_start:
{
lean_object* v___x_1326_; lean_object* v___x_1327_; lean_object* v___x_1328_; 
v___x_1326_ = lean_box(0);
v___x_1327_ = lean_unsigned_to_nat(16u);
v___x_1328_ = lean_mk_array(v___x_1327_, v___x_1326_);
return v___x_1328_;
}
}
static lean_object* _init_l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___closed__1(void){
_start:
{
lean_object* v___x_1329_; lean_object* v___x_1330_; lean_object* v___x_1331_; 
v___x_1329_ = lean_obj_once(&l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___closed__0, &l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___closed__0_once, _init_l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___closed__0);
v___x_1330_ = lean_unsigned_to_nat(0u);
v___x_1331_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1331_, 0, v___x_1330_);
lean_ctor_set(v___x_1331_, 1, v___x_1329_);
return v___x_1331_;
}
}
static lean_object* _init_l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___closed__2(void){
_start:
{
lean_object* v___x_1332_; lean_object* v___x_1333_; 
v___x_1332_ = lean_obj_once(&l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___closed__1, &l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___closed__1_once, _init_l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___closed__1);
v___x_1333_ = lean_alloc_closure((void*)(l_ST_Prim_mkRef___boxed), 4, 3);
lean_closure_set(v___x_1333_, 0, lean_box(0));
lean_closure_set(v___x_1333_, 1, lean_box(0));
lean_closure_set(v___x_1333_, 2, v___x_1332_);
return v___x_1333_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5(lean_object* v_input_1334_, lean_object* v_fn_1335_, lean_object* v___y_1336_, lean_object* v___y_1337_, lean_object* v___y_1338_, lean_object* v___y_1339_, lean_object* v___y_1340_){
_start:
{
lean_object* v___x_1342_; lean_object* v___x_1343_; lean_object* v_a_1344_; lean_object* v___x_1345_; 
v___x_1342_ = lean_obj_once(&l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___closed__2, &l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___closed__2_once, _init_l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___closed__2);
v___x_1343_ = l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___lam__0(lean_box(0), v___x_1342_, v___y_1336_, v___y_1337_, v___y_1338_, v___y_1339_, v___y_1340_);
v_a_1344_ = lean_ctor_get(v___x_1343_, 0);
lean_inc(v_a_1344_);
lean_dec_ref(v___x_1343_);
v___x_1345_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8(v_fn_1335_, v_input_1334_, v_a_1344_, v___y_1336_, v___y_1337_, v___y_1338_, v___y_1339_, v___y_1340_);
if (lean_ptr_tag(v___x_1345_) == 0)
{
lean_object* v_a_1346_; lean_object* v___x_1347_; lean_object* v___x_1348_; lean_object* v___x_1350_; uint8_t v_isShared_1351_; uint8_t v_isSharedCheck_1355_; 
v_a_1346_ = lean_ctor_get(v___x_1345_, 0);
lean_inc(v_a_1346_);
lean_dec_ref_known(v___x_1345_, 1);
v___x_1347_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_1347_, 0, lean_box(0));
lean_closure_set(v___x_1347_, 1, lean_box(0));
lean_closure_set(v___x_1347_, 2, v_a_1344_);
v___x_1348_ = l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___lam__0(lean_box(0), v___x_1347_, v___y_1336_, v___y_1337_, v___y_1338_, v___y_1339_, v___y_1340_);
v_isSharedCheck_1355_ = !lean_is_exclusive(v___x_1348_);
if (v_isSharedCheck_1355_ == 0)
{
lean_object* v_unused_1356_; 
v_unused_1356_ = lean_ctor_get(v___x_1348_, 0);
lean_dec(v_unused_1356_);
v___x_1350_ = v___x_1348_;
v_isShared_1351_ = v_isSharedCheck_1355_;
goto v_resetjp_1349_;
}
else
{
lean_dec(v___x_1348_);
v___x_1350_ = lean_box(0);
v_isShared_1351_ = v_isSharedCheck_1355_;
goto v_resetjp_1349_;
}
v_resetjp_1349_:
{
lean_object* v___x_1353_; 
if (v_isShared_1351_ == 0)
{
lean_ctor_set(v___x_1350_, 0, v_a_1346_);
v___x_1353_ = v___x_1350_;
goto v_reusejp_1352_;
}
else
{
lean_object* v_reuseFailAlloc_1354_; 
v_reuseFailAlloc_1354_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1354_, 0, v_a_1346_);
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
lean_dec(v_a_1344_);
return v___x_1345_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___boxed(lean_object* v_input_1357_, lean_object* v_fn_1358_, lean_object* v___y_1359_, lean_object* v___y_1360_, lean_object* v___y_1361_, lean_object* v___y_1362_, lean_object* v___y_1363_, lean_object* v___y_1364_){
_start:
{
lean_object* v_res_1365_; 
v_res_1365_ = l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5(v_input_1357_, v_fn_1358_, v___y_1359_, v___y_1360_, v___y_1361_, v___y_1362_, v___y_1363_);
lean_dec(v___y_1363_);
lean_dec_ref(v___y_1362_);
lean_dec(v___y_1361_);
lean_dec_ref(v___y_1360_);
lean_dec(v___y_1359_);
return v_res_1365_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4(lean_object* v_input_1366_, lean_object* v_fn_1367_, lean_object* v___y_1368_, lean_object* v___y_1369_, lean_object* v___y_1370_, lean_object* v___y_1371_, lean_object* v___y_1372_){
_start:
{
lean_object* v___f_1374_; lean_object* v___x_1375_; 
v___f_1374_ = lean_alloc_closure((void*)(l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4___lam__0___boxed), 8, 1);
lean_closure_set(v___f_1374_, 0, v_fn_1367_);
v___x_1375_ = l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5(v_input_1366_, v___f_1374_, v___y_1368_, v___y_1369_, v___y_1370_, v___y_1371_, v___y_1372_);
return v___x_1375_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4___boxed(lean_object* v_input_1376_, lean_object* v_fn_1377_, lean_object* v___y_1378_, lean_object* v___y_1379_, lean_object* v___y_1380_, lean_object* v___y_1381_, lean_object* v___y_1382_, lean_object* v___y_1383_){
_start:
{
lean_object* v_res_1384_; 
v_res_1384_ = l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4(v_input_1376_, v_fn_1377_, v___y_1378_, v___y_1379_, v___y_1380_, v___y_1381_, v___y_1382_);
lean_dec(v___y_1382_);
lean_dec_ref(v___y_1381_);
lean_dec(v___y_1380_);
lean_dec_ref(v___y_1379_);
lean_dec(v___y_1378_);
return v_res_1384_;
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5_spec__7(lean_object* v_fn_1385_, lean_object* v_x_1386_, lean_object* v_x_1387_, lean_object* v___y_1388_, lean_object* v___y_1389_, lean_object* v___y_1390_, lean_object* v___y_1391_, lean_object* v___y_1392_){
_start:
{
if (!lean_is_scalar(v_x_1387_))
{
lean_object* v_head_1395_; lean_object* v_tail_1396_; lean_object* v_type_1397_; lean_object* v___x_1398_; 
v_head_1395_ = lean_ctor_get(v_x_1387_, 0);
lean_inc(v_head_1395_);
v_tail_1396_ = lean_ctor_get(v_x_1387_, 1);
lean_inc(v_tail_1396_);
lean_dec_ref_known(v_x_1387_, 2);
v_type_1397_ = lean_ctor_get(v_head_1395_, 1);
lean_inc_ref(v_type_1397_);
lean_dec(v_head_1395_);
lean_inc_ref(v_fn_1385_);
v___x_1398_ = l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4(v_type_1397_, v_fn_1385_, v___y_1388_, v___y_1389_, v___y_1390_, v___y_1391_, v___y_1392_);
if (lean_ptr_tag(v___x_1398_) == 0)
{
lean_object* v_a_1399_; 
v_a_1399_ = lean_ctor_get(v___x_1398_, 0);
lean_inc(v_a_1399_);
lean_dec_ref_known(v___x_1398_, 1);
v_x_1386_ = v_a_1399_;
v_x_1387_ = v_tail_1396_;
goto _start;
}
else
{
lean_dec(v_tail_1396_);
lean_dec_ref(v_fn_1385_);
return v___x_1398_;
}
}
else
{
lean_object* v___x_1394_; 
lean_dec_ref(v_fn_1385_);
v___x_1394_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1394_, 0, v_x_1386_);
return v___x_1394_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5_spec__7___boxed(lean_object* v_fn_1401_, lean_object* v_x_1402_, lean_object* v_x_1403_, lean_object* v___y_1404_, lean_object* v___y_1405_, lean_object* v___y_1406_, lean_object* v___y_1407_, lean_object* v___y_1408_, lean_object* v___y_1409_){
_start:
{
lean_object* v_res_1410_; 
v_res_1410_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5_spec__7(v_fn_1401_, v_x_1402_, v_x_1403_, v___y_1404_, v___y_1405_, v___y_1406_, v___y_1407_, v___y_1408_);
lean_dec(v___y_1408_);
lean_dec_ref(v___y_1407_);
lean_dec(v___y_1406_);
lean_dec_ref(v___y_1405_);
lean_dec(v___y_1404_);
return v_res_1410_;
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5_spec__9(lean_object* v_fn_1411_, lean_object* v_x_1412_, lean_object* v_x_1413_, lean_object* v___y_1414_, lean_object* v___y_1415_, lean_object* v___y_1416_, lean_object* v___y_1417_, lean_object* v___y_1418_){
_start:
{
if (!lean_is_scalar(v_x_1413_))
{
lean_object* v_head_1421_; lean_object* v_tail_1422_; lean_object* v_type_1423_; lean_object* v_ctors_1424_; lean_object* v___x_1425_; 
v_head_1421_ = lean_ctor_get(v_x_1413_, 0);
lean_inc(v_head_1421_);
v_tail_1422_ = lean_ctor_get(v_x_1413_, 1);
lean_inc(v_tail_1422_);
lean_dec_ref_known(v_x_1413_, 2);
v_type_1423_ = lean_ctor_get(v_head_1421_, 1);
lean_inc_ref(v_type_1423_);
v_ctors_1424_ = lean_ctor_get(v_head_1421_, 2);
lean_inc(v_ctors_1424_);
lean_dec(v_head_1421_);
lean_inc_ref(v_fn_1411_);
v___x_1425_ = l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4(v_type_1423_, v_fn_1411_, v___y_1414_, v___y_1415_, v___y_1416_, v___y_1417_, v___y_1418_);
if (lean_ptr_tag(v___x_1425_) == 0)
{
lean_object* v_a_1426_; lean_object* v___x_1427_; 
v_a_1426_ = lean_ctor_get(v___x_1425_, 0);
lean_inc(v_a_1426_);
lean_dec_ref_known(v___x_1425_, 1);
lean_inc_ref(v_fn_1411_);
v___x_1427_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5_spec__7(v_fn_1411_, v_a_1426_, v_ctors_1424_, v___y_1414_, v___y_1415_, v___y_1416_, v___y_1417_, v___y_1418_);
if (lean_ptr_tag(v___x_1427_) == 0)
{
lean_object* v_a_1428_; 
v_a_1428_ = lean_ctor_get(v___x_1427_, 0);
lean_inc(v_a_1428_);
lean_dec_ref_known(v___x_1427_, 1);
v_x_1412_ = v_a_1428_;
v_x_1413_ = v_tail_1422_;
goto _start;
}
else
{
lean_dec(v_tail_1422_);
lean_dec_ref(v_fn_1411_);
return v___x_1427_;
}
}
else
{
lean_dec(v_ctors_1424_);
lean_dec(v_tail_1422_);
lean_dec_ref(v_fn_1411_);
return v___x_1425_;
}
}
else
{
lean_object* v___x_1420_; 
lean_dec_ref(v_fn_1411_);
v___x_1420_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1420_, 0, v_x_1412_);
return v___x_1420_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5_spec__9___boxed(lean_object* v_fn_1430_, lean_object* v_x_1431_, lean_object* v_x_1432_, lean_object* v___y_1433_, lean_object* v___y_1434_, lean_object* v___y_1435_, lean_object* v___y_1436_, lean_object* v___y_1437_, lean_object* v___y_1438_){
_start:
{
lean_object* v_res_1439_; 
v_res_1439_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5_spec__9(v_fn_1430_, v_x_1431_, v_x_1432_, v___y_1433_, v___y_1434_, v___y_1435_, v___y_1436_, v___y_1437_);
lean_dec(v___y_1437_);
lean_dec_ref(v___y_1436_);
lean_dec(v___y_1435_);
lean_dec_ref(v___y_1434_);
lean_dec(v___y_1433_);
return v_res_1439_;
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5_spec__8(lean_object* v_fn_1440_, lean_object* v_x_1441_, lean_object* v_x_1442_, lean_object* v___y_1443_, lean_object* v___y_1444_, lean_object* v___y_1445_, lean_object* v___y_1446_, lean_object* v___y_1447_){
_start:
{
if (!lean_is_scalar(v_x_1442_))
{
lean_object* v_head_1450_; lean_object* v_toConstantVal_1451_; lean_object* v_tail_1452_; lean_object* v_value_1453_; lean_object* v_type_1454_; lean_object* v___x_1455_; 
v_head_1450_ = lean_ctor_get(v_x_1442_, 0);
lean_inc(v_head_1450_);
v_toConstantVal_1451_ = lean_ctor_get(v_head_1450_, 0);
lean_inc_ref(v_toConstantVal_1451_);
v_tail_1452_ = lean_ctor_get(v_x_1442_, 1);
lean_inc(v_tail_1452_);
lean_dec_ref_known(v_x_1442_, 2);
v_value_1453_ = lean_ctor_get(v_head_1450_, 1);
lean_inc_ref(v_value_1453_);
lean_dec(v_head_1450_);
v_type_1454_ = lean_ctor_get(v_toConstantVal_1451_, 2);
lean_inc_ref(v_type_1454_);
lean_dec_ref(v_toConstantVal_1451_);
lean_inc_ref(v_fn_1440_);
v___x_1455_ = l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4(v_type_1454_, v_fn_1440_, v___y_1443_, v___y_1444_, v___y_1445_, v___y_1446_, v___y_1447_);
if (lean_ptr_tag(v___x_1455_) == 0)
{
lean_object* v___x_1456_; 
lean_dec_ref_known(v___x_1455_, 1);
lean_inc_ref(v_fn_1440_);
v___x_1456_ = l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4(v_value_1453_, v_fn_1440_, v___y_1443_, v___y_1444_, v___y_1445_, v___y_1446_, v___y_1447_);
if (lean_ptr_tag(v___x_1456_) == 0)
{
lean_object* v_a_1457_; 
v_a_1457_ = lean_ctor_get(v___x_1456_, 0);
lean_inc(v_a_1457_);
lean_dec_ref_known(v___x_1456_, 1);
v_x_1441_ = v_a_1457_;
v_x_1442_ = v_tail_1452_;
goto _start;
}
else
{
lean_dec(v_tail_1452_);
lean_dec_ref(v_fn_1440_);
return v___x_1456_;
}
}
else
{
lean_dec_ref(v_value_1453_);
lean_dec(v_tail_1452_);
lean_dec_ref(v_fn_1440_);
return v___x_1455_;
}
}
else
{
lean_object* v___x_1449_; 
lean_dec_ref(v_fn_1440_);
v___x_1449_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1449_, 0, v_x_1441_);
return v___x_1449_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5_spec__8___boxed(lean_object* v_fn_1459_, lean_object* v_x_1460_, lean_object* v_x_1461_, lean_object* v___y_1462_, lean_object* v___y_1463_, lean_object* v___y_1464_, lean_object* v___y_1465_, lean_object* v___y_1466_, lean_object* v___y_1467_){
_start:
{
lean_object* v_res_1468_; 
v_res_1468_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5_spec__8(v_fn_1459_, v_x_1460_, v_x_1461_, v___y_1462_, v___y_1463_, v___y_1464_, v___y_1465_, v___y_1466_);
lean_dec(v___y_1466_);
lean_dec_ref(v___y_1465_);
lean_dec(v___y_1464_);
lean_dec_ref(v___y_1463_);
lean_dec(v___y_1462_);
return v_res_1468_;
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5(lean_object* v_fn_1469_, lean_object* v_d_1470_, lean_object* v_a_1471_, lean_object* v___y_1472_, lean_object* v___y_1473_, lean_object* v___y_1474_, lean_object* v___y_1475_, lean_object* v___y_1476_){
_start:
{
switch(lean_obj_tag(v_d_1470_))
{
case 0:
{
lean_object* v_val_1478_; lean_object* v_toConstantVal_1479_; lean_object* v_type_1480_; lean_object* v___x_1481_; 
v_val_1478_ = lean_ctor_get(v_d_1470_, 0);
lean_inc_ref(v_val_1478_);
lean_dec_ref_known(v_d_1470_, 1);
v_toConstantVal_1479_ = lean_ctor_get(v_val_1478_, 0);
lean_inc_ref(v_toConstantVal_1479_);
lean_dec_ref(v_val_1478_);
v_type_1480_ = lean_ctor_get(v_toConstantVal_1479_, 2);
lean_inc_ref(v_type_1480_);
lean_dec_ref(v_toConstantVal_1479_);
v___x_1481_ = l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4(v_type_1480_, v_fn_1469_, v___y_1472_, v___y_1473_, v___y_1474_, v___y_1475_, v___y_1476_);
return v___x_1481_;
}
case 4:
{
lean_object* v___x_1482_; 
lean_dec_ref(v_fn_1469_);
v___x_1482_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1482_, 0, v_a_1471_);
return v___x_1482_;
}
case 5:
{
lean_object* v_defns_1483_; lean_object* v___x_1484_; 
v_defns_1483_ = lean_ctor_get(v_d_1470_, 0);
lean_inc(v_defns_1483_);
lean_dec_ref_known(v_d_1470_, 1);
v___x_1484_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5_spec__8(v_fn_1469_, v_a_1471_, v_defns_1483_, v___y_1472_, v___y_1473_, v___y_1474_, v___y_1475_, v___y_1476_);
return v___x_1484_;
}
case 6:
{
lean_object* v_types_1485_; lean_object* v___x_1486_; 
v_types_1485_ = lean_ctor_get(v_d_1470_, 2);
lean_inc(v_types_1485_);
lean_dec_ref_known(v_d_1470_, 3);
v___x_1486_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5_spec__9(v_fn_1469_, v_a_1471_, v_types_1485_, v___y_1472_, v___y_1473_, v___y_1474_, v___y_1475_, v___y_1476_);
return v___x_1486_;
}
default: 
{
lean_object* v_val_1487_; lean_object* v_toConstantVal_1488_; lean_object* v_value_1489_; lean_object* v_type_1490_; lean_object* v___x_1491_; 
v_val_1487_ = lean_ctor_get(v_d_1470_, 0);
lean_inc_ref(v_val_1487_);
lean_dec(v_d_1470_);
v_toConstantVal_1488_ = lean_ctor_get(v_val_1487_, 0);
lean_inc_ref(v_toConstantVal_1488_);
v_value_1489_ = lean_ctor_get(v_val_1487_, 1);
lean_inc_ref(v_value_1489_);
lean_dec_ref(v_val_1487_);
v_type_1490_ = lean_ctor_get(v_toConstantVal_1488_, 2);
lean_inc_ref(v_type_1490_);
lean_dec_ref(v_toConstantVal_1488_);
lean_inc_ref(v_fn_1469_);
v___x_1491_ = l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4(v_type_1490_, v_fn_1469_, v___y_1472_, v___y_1473_, v___y_1474_, v___y_1475_, v___y_1476_);
if (lean_ptr_tag(v___x_1491_) == 0)
{
lean_object* v___x_1492_; 
lean_dec_ref_known(v___x_1491_, 1);
v___x_1492_ = l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4(v_value_1489_, v_fn_1469_, v___y_1472_, v___y_1473_, v___y_1474_, v___y_1475_, v___y_1476_);
return v___x_1492_;
}
else
{
lean_dec_ref(v_value_1489_);
lean_dec_ref(v_fn_1469_);
return v___x_1491_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5___boxed(lean_object* v_fn_1493_, lean_object* v_d_1494_, lean_object* v_a_1495_, lean_object* v___y_1496_, lean_object* v___y_1497_, lean_object* v___y_1498_, lean_object* v___y_1499_, lean_object* v___y_1500_, lean_object* v___y_1501_){
_start:
{
lean_object* v_res_1502_; 
v_res_1502_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5(v_fn_1493_, v_d_1494_, v_a_1495_, v___y_1496_, v___y_1497_, v___y_1498_, v___y_1499_, v___y_1500_);
lean_dec(v___y_1500_);
lean_dec_ref(v___y_1499_);
lean_dec(v___y_1498_);
lean_dec_ref(v___y_1497_);
lean_dec(v___y_1496_);
return v_res_1502_;
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3(lean_object* v_decl_1503_, lean_object* v_fn_1504_, lean_object* v___y_1505_, lean_object* v___y_1506_, lean_object* v___y_1507_, lean_object* v___y_1508_, lean_object* v___y_1509_){
_start:
{
lean_object* v___x_1511_; lean_object* v___x_1512_; 
v___x_1511_ = lean_box(0);
v___x_1512_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5(v_fn_1504_, v_decl_1503_, v___x_1511_, v___y_1505_, v___y_1506_, v___y_1507_, v___y_1508_, v___y_1509_);
return v___x_1512_;
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3___boxed(lean_object* v_decl_1513_, lean_object* v_fn_1514_, lean_object* v___y_1515_, lean_object* v___y_1516_, lean_object* v___y_1517_, lean_object* v___y_1518_, lean_object* v___y_1519_, lean_object* v___y_1520_){
_start:
{
lean_object* v_res_1521_; 
v_res_1521_ = l_Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3(v_decl_1513_, v_fn_1514_, v___y_1515_, v___y_1516_, v___y_1517_, v___y_1518_, v___y_1519_);
lean_dec(v___y_1519_);
lean_dec_ref(v___y_1518_);
lean_dec(v___y_1517_);
lean_dec_ref(v___y_1516_);
lean_dec(v___y_1515_);
return v_res_1521_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__2(void){
_start:
{
lean_object* v___x_1525_; lean_object* v___x_1526_; 
v___x_1525_ = lean_obj_once(&l_Lean_snapshotEnvLinterOptions___closed__0, &l_Lean_snapshotEnvLinterOptions___closed__0_once, _init_l_Lean_snapshotEnvLinterOptions___closed__0);
v___x_1526_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1526_, 0, v___x_1525_);
return v___x_1526_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__3(void){
_start:
{
lean_object* v___x_1527_; lean_object* v___x_1528_; lean_object* v___x_1529_; lean_object* v___x_1530_; 
v___x_1527_ = lean_box(1);
v___x_1528_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__3);
v___x_1529_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__2, &l_Lean_warnIfUsesSorry___closed__2_once, _init_l_Lean_warnIfUsesSorry___closed__2);
v___x_1530_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1530_, 0, v___x_1529_);
lean_ctor_set(v___x_1530_, 1, v___x_1528_);
lean_ctor_set(v___x_1530_, 2, v___x_1527_);
return v___x_1530_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__4(void){
_start:
{
lean_object* v___x_1531_; lean_object* v___x_1532_; lean_object* v___x_1533_; 
v___x_1531_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__2, &l_Lean_warnIfUsesSorry___closed__2_once, _init_l_Lean_warnIfUsesSorry___closed__2);
v___x_1532_ = lean_unsigned_to_nat(0u);
v___x_1533_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_1533_, 0, v___x_1532_);
lean_ctor_set(v___x_1533_, 1, v___x_1532_);
lean_ctor_set(v___x_1533_, 2, v___x_1532_);
lean_ctor_set(v___x_1533_, 3, v___x_1532_);
lean_ctor_set(v___x_1533_, 4, v___x_1531_);
lean_ctor_set(v___x_1533_, 5, v___x_1531_);
lean_ctor_set(v___x_1533_, 6, v___x_1531_);
lean_ctor_set(v___x_1533_, 7, v___x_1531_);
lean_ctor_set(v___x_1533_, 8, v___x_1531_);
lean_ctor_set(v___x_1533_, 9, v___x_1531_);
lean_ctor_set(v___x_1533_, 10, v___x_1531_);
return v___x_1533_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__5(void){
_start:
{
lean_object* v___x_1534_; 
v___x_1534_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1_spec__1___redArg();
return v___x_1534_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__6(void){
_start:
{
lean_object* v___x_1535_; lean_object* v___x_1536_; 
v___x_1535_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__2, &l_Lean_warnIfUsesSorry___closed__2_once, _init_l_Lean_warnIfUsesSorry___closed__2);
v___x_1536_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1536_, 0, v___x_1535_);
lean_ctor_set(v___x_1536_, 1, v___x_1535_);
return v___x_1536_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__7(void){
_start:
{
lean_object* v___x_1537_; lean_object* v___x_1538_; lean_object* v___x_1539_; 
v___x_1537_ = lean_unsigned_to_nat(0u);
v___x_1538_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__2, &l_Lean_warnIfUsesSorry___closed__2_once, _init_l_Lean_warnIfUsesSorry___closed__2);
v___x_1539_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1539_, 0, v___x_1538_);
lean_ctor_set(v___x_1539_, 1, v___x_1538_);
lean_ctor_set(v___x_1539_, 2, v___x_1537_);
return v___x_1539_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__8(void){
_start:
{
lean_object* v___x_1540_; lean_object* v___x_1541_; 
v___x_1540_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___closed__0);
v___x_1541_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1541_, 0, v___x_1540_);
lean_ctor_set(v___x_1541_, 1, v___x_1540_);
return v___x_1541_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__9(void){
_start:
{
lean_object* v___x_1542_; lean_object* v___x_1543_; lean_object* v___x_1544_; lean_object* v___x_1545_; lean_object* v___x_1546_; lean_object* v___x_1547_; lean_object* v___x_1548_; 
v___x_1542_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___closed__0);
v___x_1543_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__8, &l_Lean_warnIfUsesSorry___closed__8_once, _init_l_Lean_warnIfUsesSorry___closed__8);
v___x_1544_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__7, &l_Lean_warnIfUsesSorry___closed__7_once, _init_l_Lean_warnIfUsesSorry___closed__7);
v___x_1545_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__6, &l_Lean_warnIfUsesSorry___closed__6_once, _init_l_Lean_warnIfUsesSorry___closed__6);
v___x_1546_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__2, &l_Lean_warnIfUsesSorry___closed__2_once, _init_l_Lean_warnIfUsesSorry___closed__2);
v___x_1547_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__5, &l_Lean_warnIfUsesSorry___closed__5_once, _init_l_Lean_warnIfUsesSorry___closed__5);
v___x_1548_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_1548_, 0, v___x_1547_);
lean_ctor_set(v___x_1548_, 1, v___x_1546_);
lean_ctor_set(v___x_1548_, 2, v___x_1545_);
lean_ctor_set(v___x_1548_, 3, v___x_1546_);
lean_ctor_set(v___x_1548_, 4, v___x_1546_);
lean_ctor_set(v___x_1548_, 5, v___x_1546_);
lean_ctor_set(v___x_1548_, 6, v___x_1544_);
lean_ctor_set(v___x_1548_, 7, v___x_1543_);
lean_ctor_set(v___x_1548_, 8, v___x_1542_);
return v___x_1548_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__10(void){
_start:
{
lean_object* v___x_1549_; lean_object* v___x_1550_; 
v___x_1549_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__2, &l_Lean_warnIfUsesSorry___closed__2_once, _init_l_Lean_warnIfUsesSorry___closed__2);
v___x_1550_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1550_, 0, v___x_1549_);
lean_ctor_set(v___x_1550_, 1, v___x_1549_);
lean_ctor_set(v___x_1550_, 2, v___x_1549_);
lean_ctor_set(v___x_1550_, 3, v___x_1549_);
lean_ctor_set(v___x_1550_, 4, v___x_1549_);
return v___x_1550_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__11(void){
_start:
{
lean_object* v___x_1551_; lean_object* v___x_1552_; lean_object* v___x_1553_; lean_object* v___x_1554_; lean_object* v___x_1555_; lean_object* v___x_1556_; 
v___x_1551_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__10, &l_Lean_warnIfUsesSorry___closed__10_once, _init_l_Lean_warnIfUsesSorry___closed__10);
v___x_1552_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__3);
v___x_1553_ = lean_box(1);
v___x_1554_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__9, &l_Lean_warnIfUsesSorry___closed__9_once, _init_l_Lean_warnIfUsesSorry___closed__9);
v___x_1555_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__4, &l_Lean_warnIfUsesSorry___closed__4_once, _init_l_Lean_warnIfUsesSorry___closed__4);
v___x_1556_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1556_, 0, v___x_1555_);
lean_ctor_set(v___x_1556_, 1, v___x_1554_);
lean_ctor_set(v___x_1556_, 2, v___x_1553_);
lean_ctor_set(v___x_1556_, 3, v___x_1552_);
lean_ctor_set(v___x_1556_, 4, v___x_1551_);
return v___x_1556_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__15(void){
_start:
{
lean_object* v___x_1561_; lean_object* v___x_1562_; 
v___x_1561_ = ((lean_object*)(l_Lean_warnIfUsesSorry___closed__14));
v___x_1562_ = l_Lean_stringToMessageData(v___x_1561_);
return v___x_1562_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__17(void){
_start:
{
lean_object* v___x_1564_; lean_object* v___x_1565_; 
v___x_1564_ = ((lean_object*)(l_Lean_warnIfUsesSorry___closed__16));
v___x_1565_ = l_Lean_stringToMessageData(v___x_1564_);
return v___x_1565_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__19(void){
_start:
{
lean_object* v___x_1567_; lean_object* v___x_1568_; 
v___x_1567_ = ((lean_object*)(l_Lean_warnIfUsesSorry___closed__18));
v___x_1568_ = l_Lean_stringToMessageData(v___x_1567_);
return v___x_1568_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__20(void){
_start:
{
lean_object* v___x_1569_; lean_object* v___x_1570_; lean_object* v___x_1571_; 
v___x_1569_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__19, &l_Lean_warnIfUsesSorry___closed__19_once, _init_l_Lean_warnIfUsesSorry___closed__19);
v___x_1570_ = ((lean_object*)(l_Lean_warnIfUsesSorry___closed__13));
v___x_1571_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1571_, 0, v___x_1570_);
lean_ctor_set(v___x_1571_, 1, v___x_1569_);
return v___x_1571_;
}
}
LEAN_EXPORT lean_object* l_Lean_warnIfUsesSorry(lean_object* v_decl_1575_, lean_object* v_a_1576_, lean_object* v_a_1577_){
_start:
{
lean_object* v___x_1579_; lean_object* v___x_1580_; uint8_t v___x_1581_; 
v___x_1579_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_1576_);
v___x_1580_ = l_Lean_warn_sorry;
v___x_1581_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v___x_1579_, v___x_1580_);
lean_dec_ref(v___x_1579_);
if (v___x_1581_ == 0)
{
lean_object* v___x_1582_; lean_object* v___x_1583_; 
lean_dec(v_decl_1575_);
v___x_1582_ = lean_box(0);
v___x_1583_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1583_, 0, v___x_1582_);
return v___x_1583_;
}
else
{
lean_object* v___f_1584_; lean_object* v___x_1585_; lean_object* v___x_1586_; lean_object* v_messages_1590_; uint8_t v___x_1591_; 
v___f_1584_ = ((lean_object*)(l_Lean_warnIfUsesSorry___closed__0));
v___x_1585_ = lean_box(1);
v___x_1586_ = lean_st_ref_get(v_a_1577_);
v_messages_1590_ = lean_ctor_get(v___x_1586_, 7);
lean_inc_ref(v_messages_1590_);
lean_dec(v___x_1586_);
v___x_1591_ = l_Lean_MessageLog_hasErrors(v_messages_1590_);
lean_dec_ref(v_messages_1590_);
if (v___x_1591_ == 0)
{
uint8_t v___x_1592_; 
v___x_1592_ = l_Lean_Declaration_hasSorry(v_decl_1575_);
if (v___x_1592_ == 0)
{
lean_dec(v_decl_1575_);
goto v___jp_1587_;
}
else
{
lean_object* v___x_1593_; lean_object* v___x_1594_; uint8_t v___x_1595_; uint8_t v___x_1596_; uint8_t v___x_1597_; lean_object* v___x_1598_; uint64_t v___x_1599_; lean_object* v___x_1600_; lean_object* v___x_1601_; lean_object* v___x_1602_; lean_object* v___x_1603_; lean_object* v___x_1604_; lean_object* v___x_1605_; lean_object* v___x_1606_; lean_object* v___x_1607_; 
v___x_1593_ = lean_unsigned_to_nat(0u);
v___x_1594_ = ((lean_object*)(l_Lean_warnIfUsesSorry___closed__1));
v___x_1595_ = 1;
v___x_1596_ = 0;
v___x_1597_ = 2;
v___x_1598_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v___x_1598_, 0, v___x_1591_);
lean_ctor_set_uint8(v___x_1598_, 1, v___x_1591_);
lean_ctor_set_uint8(v___x_1598_, 2, v___x_1591_);
lean_ctor_set_uint8(v___x_1598_, 3, v___x_1591_);
lean_ctor_set_uint8(v___x_1598_, 4, v___x_1591_);
lean_ctor_set_uint8(v___x_1598_, 5, v___x_1592_);
lean_ctor_set_uint8(v___x_1598_, 6, v___x_1592_);
lean_ctor_set_uint8(v___x_1598_, 7, v___x_1591_);
lean_ctor_set_uint8(v___x_1598_, 8, v___x_1592_);
lean_ctor_set_uint8(v___x_1598_, 9, v___x_1595_);
lean_ctor_set_uint8(v___x_1598_, 10, v___x_1596_);
lean_ctor_set_uint8(v___x_1598_, 11, v___x_1592_);
lean_ctor_set_uint8(v___x_1598_, 12, v___x_1592_);
lean_ctor_set_uint8(v___x_1598_, 13, v___x_1592_);
lean_ctor_set_uint8(v___x_1598_, 14, v___x_1597_);
lean_ctor_set_uint8(v___x_1598_, 15, v___x_1592_);
lean_ctor_set_uint8(v___x_1598_, 16, v___x_1592_);
lean_ctor_set_uint8(v___x_1598_, 17, v___x_1592_);
lean_ctor_set_uint8(v___x_1598_, 18, v___x_1592_);
lean_ctor_set_uint8(v___x_1598_, 19, v___x_1591_);
lean_ctor_set_uint8(v___x_1598_, 20, v___x_1592_);
v___x_1599_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_1598_);
v___x_1600_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_1600_, 0, v___x_1598_);
lean_ctor_set_uint64(v___x_1600_, sizeof(void*)*1, v___x_1599_);
v___x_1601_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__3, &l_Lean_warnIfUsesSorry___closed__3_once, _init_l_Lean_warnIfUsesSorry___closed__3);
v___x_1602_ = lean_box(0);
v___x_1603_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_1603_, 0, v___x_1600_);
lean_ctor_set(v___x_1603_, 1, v___x_1585_);
lean_ctor_set(v___x_1603_, 2, v___x_1601_);
lean_ctor_set(v___x_1603_, 3, v___x_1594_);
lean_ctor_set(v___x_1603_, 4, v___x_1602_);
lean_ctor_set(v___x_1603_, 5, v___x_1593_);
lean_ctor_set(v___x_1603_, 6, v___x_1602_);
lean_ctor_set_uint8(v___x_1603_, sizeof(void*)*7, v___x_1591_);
lean_ctor_set_uint8(v___x_1603_, sizeof(void*)*7 + 1, v___x_1591_);
lean_ctor_set_uint8(v___x_1603_, sizeof(void*)*7 + 2, v___x_1591_);
lean_ctor_set_uint8(v___x_1603_, sizeof(void*)*7 + 3, v___x_1581_);
v___x_1604_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__11, &l_Lean_warnIfUsesSorry___closed__11_once, _init_l_Lean_warnIfUsesSorry___closed__11);
v___x_1605_ = lean_st_mk_ref(v___x_1604_);
v___x_1606_ = lean_st_mk_ref(v___x_1594_);
v___x_1607_ = l_Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3(v_decl_1575_, v___f_1584_, v___x_1606_, v___x_1603_, v___x_1605_, v_a_1576_, v_a_1577_);
lean_dec_ref_known(v___x_1603_, 7);
if (lean_ptr_tag(v___x_1607_) == 0)
{
lean_object* v___x_1608_; lean_object* v___x_1609_; lean_object* v_val_1611_; lean_object* v___x_1633_; size_t v_sz_1634_; size_t v___x_1635_; lean_object* v___x_1636_; lean_object* v_fst_1637_; 
lean_dec_ref_known(v___x_1607_, 1);
v___x_1608_ = lean_st_ref_get(v___x_1606_);
lean_dec(v___x_1606_);
v___x_1609_ = lean_st_ref_get(v___x_1605_);
lean_dec(v___x_1605_);
lean_dec(v___x_1609_);
v___x_1633_ = ((lean_object*)(l_Lean_warnIfUsesSorry___closed__21));
v_sz_1634_ = lean_array_size(v___x_1608_);
v___x_1635_ = ((size_t)0ULL);
v___x_1636_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_warnIfUsesSorry_spec__5(v___x_1608_, v_sz_1634_, v___x_1635_, v___x_1633_);
v_fst_1637_ = lean_ctor_get(v___x_1636_, 0);
lean_inc(v_fst_1637_);
lean_dec_ref(v___x_1636_);
if (!lean_is_scalar(v_fst_1637_))
{
lean_object* v_val_1638_; 
v_val_1638_ = lean_ctor_get(v_fst_1637_, 0);
lean_inc(v_val_1638_);
lean_dec_ref_known(v_fst_1637_, 1);
if (!lean_is_scalar(v_val_1638_))
{
lean_object* v_val_1639_; 
lean_dec(v___x_1608_);
v_val_1639_ = lean_ctor_get(v_val_1638_, 0);
lean_inc(v_val_1639_);
lean_dec_ref_known(v_val_1638_, 1);
v_val_1611_ = v_val_1639_;
goto v___jp_1610_;
}
else
{
goto v___jp_1627_;
}
}
else
{
goto v___jp_1627_;
}
v___jp_1610_:
{
lean_object* v_snd_1612_; lean_object* v___x_1614_; uint8_t v_isShared_1615_; uint8_t v_isSharedCheck_1625_; 
v_snd_1612_ = lean_ctor_get(v_val_1611_, 1);
v_isSharedCheck_1625_ = !lean_is_exclusive(v_val_1611_);
if (v_isSharedCheck_1625_ == 0)
{
lean_object* v_unused_1626_; 
v_unused_1626_ = lean_ctor_get(v_val_1611_, 0);
lean_dec(v_unused_1626_);
v___x_1614_ = v_val_1611_;
v_isShared_1615_ = v_isSharedCheck_1625_;
goto v_resetjp_1613_;
}
else
{
lean_inc(v_snd_1612_);
lean_dec(v_val_1611_);
v___x_1614_ = lean_box(0);
v_isShared_1615_ = v_isSharedCheck_1625_;
goto v_resetjp_1613_;
}
v_resetjp_1613_:
{
lean_object* v___x_1616_; lean_object* v___x_1617_; lean_object* v___x_1619_; 
v___x_1616_ = ((lean_object*)(l_Lean_warnIfUsesSorry___closed__13));
v___x_1617_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__15, &l_Lean_warnIfUsesSorry___closed__15_once, _init_l_Lean_warnIfUsesSorry___closed__15);
if (v_isShared_1615_ == 0)
{
lean_ctor_set_tag(v___x_1614_, 7);
lean_ctor_set(v___x_1614_, 0, v___x_1617_);
v___x_1619_ = v___x_1614_;
goto v_reusejp_1618_;
}
else
{
lean_object* v_reuseFailAlloc_1624_; 
v_reuseFailAlloc_1624_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1624_, 0, v___x_1617_);
lean_ctor_set(v_reuseFailAlloc_1624_, 1, v_snd_1612_);
v___x_1619_ = v_reuseFailAlloc_1624_;
goto v_reusejp_1618_;
}
v_reusejp_1618_:
{
lean_object* v___x_1620_; lean_object* v___x_1621_; lean_object* v___x_1622_; lean_object* v___x_1623_; 
v___x_1620_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__17, &l_Lean_warnIfUsesSorry___closed__17_once, _init_l_Lean_warnIfUsesSorry___closed__17);
v___x_1621_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1621_, 0, v___x_1619_);
lean_ctor_set(v___x_1621_, 1, v___x_1620_);
v___x_1622_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1622_, 0, v___x_1616_);
lean_ctor_set(v___x_1622_, 1, v___x_1621_);
v___x_1623_ = l_Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4(v___x_1622_, v_a_1576_, v_a_1577_);
return v___x_1623_;
}
}
}
v___jp_1627_:
{
lean_object* v___x_1628_; uint8_t v___x_1629_; 
v___x_1628_ = lean_array_get_size(v___x_1608_);
v___x_1629_ = lean_nat_dec_lt(v___x_1593_, v___x_1628_);
if (v___x_1629_ == 0)
{
lean_object* v___x_1630_; lean_object* v___x_1631_; 
lean_dec(v___x_1608_);
v___x_1630_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__20, &l_Lean_warnIfUsesSorry___closed__20_once, _init_l_Lean_warnIfUsesSorry___closed__20);
v___x_1631_ = l_Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4(v___x_1630_, v_a_1576_, v_a_1577_);
return v___x_1631_;
}
else
{
lean_object* v___x_1632_; 
v___x_1632_ = lean_array_fget(v___x_1608_, v___x_1593_);
lean_dec(v___x_1608_);
v_val_1611_ = v___x_1632_;
goto v___jp_1610_;
}
}
}
else
{
lean_dec(v___x_1606_);
lean_dec(v___x_1605_);
return v___x_1607_;
}
}
}
else
{
lean_dec(v_decl_1575_);
goto v___jp_1587_;
}
v___jp_1587_:
{
lean_object* v___x_1588_; lean_object* v___x_1589_; 
v___x_1588_ = lean_box(0);
v___x_1589_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1589_, 0, v___x_1588_);
return v___x_1589_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_warnIfUsesSorry___boxed(lean_object* v_decl_1640_, lean_object* v_a_1641_, lean_object* v_a_1642_, lean_object* v_a_1643_){
_start:
{
lean_object* v_res_1644_; 
v_res_1644_ = l_Lean_warnIfUsesSorry(v_decl_1640_, v_a_1641_, v_a_1642_);
lean_dec(v_a_1642_);
lean_dec_ref(v_a_1641_);
return v_res_1644_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1_spec__1(lean_object* v_00_u03b2_1645_){
_start:
{
lean_object* v___x_1646_; 
v___x_1646_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__5, &l_Lean_warnIfUsesSorry___closed__5_once, _init_l_Lean_warnIfUsesSorry___closed__5);
return v___x_1646_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1___redArg(){
_start:
{
lean_object* v___x_1648_; 
v___x_1648_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__5, &l_Lean_warnIfUsesSorry___closed__5_once, _init_l_Lean_warnIfUsesSorry___closed__5);
return v___x_1648_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1___redArg___boxed(lean_object* v___dummy_1649_){
_start:
{
lean_object* v_res_1650_; 
v_res_1650_ = l_Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1___redArg();
return v_res_1650_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1(lean_object* v_00_u03b2_1651_){
_start:
{
lean_object* v___x_1652_; 
v___x_1652_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__5, &l_Lean_warnIfUsesSorry___closed__5_once, _init_l_Lean_warnIfUsesSorry___closed__5);
return v___x_1652_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11(lean_object* v_00_u03b2_1653_, lean_object* v_m_1654_, lean_object* v_a_1655_){
_start:
{
lean_object* v___x_1656_; 
v___x_1656_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11___redArg(v_m_1654_, v_a_1655_);
return v___x_1656_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11___boxed(lean_object* v_00_u03b2_1657_, lean_object* v_m_1658_, lean_object* v_a_1659_){
_start:
{
lean_object* v_res_1660_; 
v_res_1660_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11(v_00_u03b2_1657_, v_m_1658_, v_a_1659_);
lean_dec_ref(v_a_1659_);
lean_dec_ref(v_m_1658_);
return v_res_1660_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12(lean_object* v_00_u03b2_1661_, lean_object* v_m_1662_, lean_object* v_a_1663_, lean_object* v_b_1664_){
_start:
{
lean_object* v___x_1665_; 
v___x_1665_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12___redArg(v_m_1662_, v_a_1663_, v_b_1664_);
return v___x_1665_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11_spec__17(lean_object* v_00_u03b2_1666_, lean_object* v_a_1667_, lean_object* v_x_1668_){
_start:
{
lean_object* v___x_1669_; 
v___x_1669_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11_spec__17___redArg(v_a_1667_, v_x_1668_);
return v___x_1669_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11_spec__17___boxed(lean_object* v_00_u03b2_1670_, lean_object* v_a_1671_, lean_object* v_x_1672_){
_start:
{
lean_object* v_res_1673_; 
v_res_1673_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11_spec__17(v_00_u03b2_1670_, v_a_1671_, v_x_1672_);
lean_dec(v_x_1672_);
lean_dec_ref(v_a_1671_);
return v_res_1673_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__19(lean_object* v_00_u03b2_1674_, lean_object* v_a_1675_, lean_object* v_x_1676_){
_start:
{
uint8_t v___x_1677_; 
v___x_1677_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__19___redArg(v_a_1675_, v_x_1676_);
return v___x_1677_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__19___boxed(lean_object* v_00_u03b2_1678_, lean_object* v_a_1679_, lean_object* v_x_1680_){
_start:
{
uint8_t v_res_1681_; lean_object* v_r_1682_; 
v_res_1681_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__19(v_00_u03b2_1678_, v_a_1679_, v_x_1680_);
lean_dec(v_x_1680_);
lean_dec_ref(v_a_1679_);
v_r_1682_ = lean_box(v_res_1681_);
return v_r_1682_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__20(lean_object* v_00_u03b2_1683_, lean_object* v_data_1684_){
_start:
{
lean_object* v___x_1685_; 
v___x_1685_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__20___redArg(v_data_1684_);
return v___x_1685_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__21(lean_object* v_00_u03b2_1686_, lean_object* v_a_1687_, lean_object* v_b_1688_, lean_object* v_x_1689_){
_start:
{
lean_object* v___x_1690_; 
v___x_1690_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__21___redArg(v_a_1687_, v_b_1688_, v_x_1689_);
return v___x_1690_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23_spec__25(lean_object* v_00_u03b1_1691_, lean_object* v_name_1692_, uint8_t v_bi_1693_, lean_object* v_type_1694_, lean_object* v_k_1695_, uint8_t v_kind_1696_, lean_object* v___y_1697_, lean_object* v___y_1698_, lean_object* v___y_1699_, lean_object* v___y_1700_, lean_object* v___y_1701_, lean_object* v___y_1702_){
_start:
{
lean_object* v___x_1704_; 
v___x_1704_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23_spec__25___redArg(v_name_1692_, v_bi_1693_, v_type_1694_, v_k_1695_, v_kind_1696_, v___y_1697_, v___y_1698_, v___y_1699_, v___y_1700_, v___y_1701_, v___y_1702_);
return v___x_1704_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23_spec__25___boxed(lean_object* v_00_u03b1_1705_, lean_object* v_name_1706_, lean_object* v_bi_1707_, lean_object* v_type_1708_, lean_object* v_k_1709_, lean_object* v_kind_1710_, lean_object* v___y_1711_, lean_object* v___y_1712_, lean_object* v___y_1713_, lean_object* v___y_1714_, lean_object* v___y_1715_, lean_object* v___y_1716_, lean_object* v___y_1717_){
_start:
{
uint8_t v_bi_boxed_1718_; uint8_t v_kind_boxed_1719_; lean_object* v_res_1720_; 
v_bi_boxed_1718_ = lean_unbox(v_bi_1707_);
v_kind_boxed_1719_ = lean_unbox(v_kind_1710_);
v_res_1720_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23_spec__25(v_00_u03b1_1705_, v_name_1706_, v_bi_boxed_1718_, v_type_1708_, v_k_1709_, v_kind_boxed_1719_, v___y_1711_, v___y_1712_, v___y_1713_, v___y_1714_, v___y_1715_, v___y_1716_);
lean_dec(v___y_1716_);
lean_dec_ref(v___y_1715_);
lean_dec(v___y_1714_);
lean_dec_ref(v___y_1713_);
lean_dec(v___y_1712_);
lean_dec(v___y_1711_);
return v_res_1720_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27_spec__30(lean_object* v_00_u03b1_1721_, lean_object* v_name_1722_, lean_object* v_type_1723_, lean_object* v_val_1724_, lean_object* v_k_1725_, uint8_t v_nondep_1726_, uint8_t v_kind_1727_, lean_object* v___y_1728_, lean_object* v___y_1729_, lean_object* v___y_1730_, lean_object* v___y_1731_, lean_object* v___y_1732_, lean_object* v___y_1733_){
_start:
{
lean_object* v___x_1735_; 
v___x_1735_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27_spec__30___redArg(v_name_1722_, v_type_1723_, v_val_1724_, v_k_1725_, v_nondep_1726_, v_kind_1727_, v___y_1728_, v___y_1729_, v___y_1730_, v___y_1731_, v___y_1732_, v___y_1733_);
return v___x_1735_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27_spec__30___boxed(lean_object* v_00_u03b1_1736_, lean_object* v_name_1737_, lean_object* v_type_1738_, lean_object* v_val_1739_, lean_object* v_k_1740_, lean_object* v_nondep_1741_, lean_object* v_kind_1742_, lean_object* v___y_1743_, lean_object* v___y_1744_, lean_object* v___y_1745_, lean_object* v___y_1746_, lean_object* v___y_1747_, lean_object* v___y_1748_, lean_object* v___y_1749_){
_start:
{
uint8_t v_nondep_boxed_1750_; uint8_t v_kind_boxed_1751_; lean_object* v_res_1752_; 
v_nondep_boxed_1750_ = lean_unbox(v_nondep_1741_);
v_kind_boxed_1751_ = lean_unbox(v_kind_1742_);
v_res_1752_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27_spec__30(v_00_u03b1_1736_, v_name_1737_, v_type_1738_, v_val_1739_, v_k_1740_, v_nondep_boxed_1750_, v_kind_boxed_1751_, v___y_1743_, v___y_1744_, v___y_1745_, v___y_1746_, v___y_1747_, v___y_1748_);
lean_dec(v___y_1748_);
lean_dec_ref(v___y_1747_);
lean_dec(v___y_1746_);
lean_dec_ref(v___y_1745_);
lean_dec(v___y_1744_);
lean_dec(v___y_1743_);
return v_res_1752_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__20_spec__21(lean_object* v_00_u03b2_1753_, lean_object* v_i_1754_, lean_object* v_source_1755_, lean_object* v_target_1756_){
_start:
{
lean_object* v___x_1757_; 
v___x_1757_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__20_spec__21___redArg(v_i_1754_, v_source_1755_, v_target_1756_);
return v___x_1757_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__20_spec__21_spec__25(lean_object* v_00_u03b2_1758_, lean_object* v_x_1759_, lean_object* v_x_1760_){
_start:
{
lean_object* v___x_1761_; 
v___x_1761_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__20_spec__21_spec__25___redArg(v_x_1759_, v_x_1760_);
return v___x_1761_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_2905870216____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_1775_; lean_object* v___x_1776_; lean_object* v___x_1777_; lean_object* v___x_1778_; 
v___x_1775_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_initFn___closed__1_00___x40_Lean_AddDecl_2905870216____hygCtx___hyg_4_));
v___x_1776_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_initFn___closed__3_00___x40_Lean_AddDecl_2905870216____hygCtx___hyg_4_));
v___x_1777_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_initFn___closed__4_00___x40_Lean_AddDecl_2905870216____hygCtx___hyg_4_));
v___x_1778_ = l_Lean_Option_register___at___00__private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4__spec__0(v___x_1775_, v___x_1776_, v___x_1777_);
return v___x_1778_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_2905870216____hygCtx___hyg_4____boxed(lean_object* v_a_1779_){
_start:
{
lean_object* v_res_1780_; 
v_res_1780_ = l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_2905870216____hygCtx___hyg_4_();
return v_res_1780_;
}
}
LEAN_EXPORT lean_object* l_Lean_nativeComputationAxiomPrefix_x3f(lean_object* v_n_1783_){
_start:
{
lean_object* v___x_1784_; 
v___x_1784_ = l_Lean_Name_eraseMacroScopes(v_n_1783_);
if (lean_obj_tag(v___x_1784_) == 1)
{
lean_object* v_pre_1785_; 
v_pre_1785_ = lean_ctor_get(v___x_1784_, 0);
if (lean_obj_tag(v_pre_1785_) == 1)
{
lean_object* v_pre_1786_; 
v_pre_1786_ = lean_ctor_get(v_pre_1785_, 0);
lean_inc(v_pre_1786_);
if (lean_obj_tag(v_pre_1786_) == 1)
{
lean_object* v_str_1787_; lean_object* v_pre_1788_; lean_object* v_str_1789_; lean_object* v___x_1790_; uint8_t v___x_1791_; 
v_str_1787_ = lean_ctor_get(v___x_1784_, 1);
lean_inc_ref(v_str_1787_);
lean_dec_ref_known(v___x_1784_, 2);
v_pre_1788_ = lean_ctor_get(v_pre_1786_, 0);
lean_inc(v_pre_1788_);
v_str_1789_ = lean_ctor_get(v_pre_1786_, 1);
lean_inc_ref(v_str_1789_);
lean_dec_ref_known(v_pre_1786_, 2);
v___x_1790_ = ((lean_object*)(l_Lean_nativeComputationAxiomPrefix_x3f___closed__0));
v___x_1791_ = lean_string_dec_eq(v_str_1789_, v___x_1790_);
lean_dec_ref(v_str_1789_);
if (v___x_1791_ == 0)
{
lean_object* v___x_1792_; 
lean_dec(v_pre_1788_);
lean_dec_ref(v_str_1787_);
v___x_1792_ = lean_box(0);
return v___x_1792_;
}
else
{
lean_object* v___x_1793_; lean_object* v___x_1794_; uint8_t v___x_1795_; 
v___x_1793_ = lean_string_utf8_byte_size(v_str_1787_);
v___x_1794_ = lean_unsigned_to_nat(2u);
v___x_1795_ = lean_nat_dec_le(v___x_1794_, v___x_1793_);
if (v___x_1795_ == 0)
{
lean_object* v___x_1796_; 
lean_dec(v_pre_1788_);
lean_dec_ref(v_str_1787_);
v___x_1796_ = lean_box(0);
return v___x_1796_;
}
else
{
lean_object* v___x_1797_; lean_object* v___x_1798_; uint8_t v___x_1799_; 
v___x_1797_ = ((lean_object*)(l_Lean_nativeComputationAxiomPrefix_x3f___closed__1));
v___x_1798_ = lean_unsigned_to_nat(0u);
v___x_1799_ = lean_string_memcmp(v_str_1787_, v___x_1797_, v___x_1798_, v___x_1798_, v___x_1794_);
lean_dec_ref(v_str_1787_);
if (v___x_1799_ == 0)
{
lean_object* v___x_1800_; 
lean_dec(v_pre_1788_);
v___x_1800_ = lean_box(0);
return v___x_1800_;
}
else
{
lean_object* v___x_1801_; 
v___x_1801_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1801_, 0, v_pre_1788_);
return v___x_1801_;
}
}
}
}
else
{
lean_object* v___x_1802_; 
lean_dec(v_pre_1786_);
lean_dec_ref_known(v___x_1784_, 2);
v___x_1802_ = lean_box(0);
return v___x_1802_;
}
}
else
{
lean_object* v___x_1803_; 
lean_dec_ref_known(v___x_1784_, 2);
v___x_1803_ = lean_box(0);
return v___x_1803_;
}
}
else
{
lean_object* v___x_1804_; 
lean_dec(v___x_1784_);
v___x_1804_ = lean_box(0);
return v___x_1804_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_nativeComputationAxiomPrefix_x3f___boxed(lean_object* v_n_1805_){
_start:
{
lean_object* v_res_1806_; 
v_res_1806_ = l_Lean_nativeComputationAxiomPrefix_x3f(v_n_1805_);
lean_dec(v_n_1805_);
return v_res_1806_;
}
}
LEAN_EXPORT uint8_t l_Lean_isNativeComputationAxiomName(lean_object* v_n_1807_){
_start:
{
lean_object* v___x_1808_; 
v___x_1808_ = l_Lean_nativeComputationAxiomPrefix_x3f(v_n_1807_);
if (!lean_is_scalar(v___x_1808_))
{
uint8_t v___x_1810_; 
lean_dec_ref_known(v___x_1808_, 1);
v___x_1810_ = 1;
return v___x_1810_;
}
else
{
uint8_t v___x_1809_; 
v___x_1809_ = 0;
return v___x_1809_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isNativeComputationAxiomName___boxed(lean_object* v_n_1811_){
_start:
{
uint8_t v_res_1812_; lean_object* v_r_1813_; 
v_res_1812_ = l_Lean_isNativeComputationAxiomName(v_n_1811_);
lean_dec(v_n_1811_);
v_r_1813_ = lean_box(v_res_1812_);
return v_r_1813_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_initFn___lam__0_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2_(lean_object* v___x_1814_){
_start:
{
lean_object* v___x_1816_; 
v___x_1816_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1816_, 0, v___x_1814_);
return v___x_1816_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_initFn___lam__0_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2____boxed(lean_object* v___x_1817_, lean_object* v___y_1818_){
_start:
{
lean_object* v_res_1819_; 
v_res_1819_ = l___private_Lean_AddDecl_0__Lean_initFn___lam__0_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2_(v___x_1817_);
return v_res_1819_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_1827_; lean_object* v___x_1828_; lean_object* v___x_1829_; lean_object* v___x_1830_; uint8_t v___x_1831_; uint8_t v___x_1832_; lean_object* v___x_1833_; 
v___f_1827_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_initFn___closed__0_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2_));
v___x_1828_ = lean_box(0);
v___x_1829_ = lean_box(1);
v___x_1830_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_initFn___closed__2_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2_));
v___x_1831_ = 0;
v___x_1832_ = 1;
v___x_1833_ = l_Lean_registerEnvExtension___redArg(v___f_1827_, v___x_1828_, v___x_1829_, v___x_1830_, v___x_1831_, v___x_1832_);
return v___x_1833_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2____boxed(lean_object* v_a_1834_){
_start:
{
lean_object* v_res_1835_; 
v_res_1835_ = l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2_();
return v_res_1835_;
}
}
LEAN_EXPORT lean_object* l_Lean_addNativeComputationRef___lam__0(lean_object* v_axName_1836_, lean_object* v_ref_1837_, lean_object* v_x_1838_){
_start:
{
lean_object* v___x_1839_; 
v___x_1839_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_axName_1836_, v_ref_1837_, v_x_1838_);
return v___x_1839_;
}
}
LEAN_EXPORT lean_object* l_Lean_addNativeComputationRef(lean_object* v_env_1840_, lean_object* v_axName_1841_, lean_object* v_ref_1842_){
_start:
{
lean_object* v___x_1843_; lean_object* v_asyncMode_1844_; uint8_t v_logWrites_1845_; lean_object* v___f_1846_; lean_object* v___x_1847_; uint8_t v___x_1848_; 
v___x_1843_ = l_Lean_nativeComputationRefExt;
v_asyncMode_1844_ = lean_ctor_get(v___x_1843_, 2);
v_logWrites_1845_ = lean_ctor_get_uint8(v___x_1843_, sizeof(void*)*6);
lean_inc(v_axName_1841_);
v___f_1846_ = lean_alloc_closure((void*)(l_Lean_addNativeComputationRef___lam__0), 3, 2);
lean_closure_set(v___f_1846_, 0, v_axName_1841_);
lean_closure_set(v___f_1846_, 1, v_ref_1842_);
v___x_1847_ = lean_box(0);
v___x_1848_ = 1;
if (v_logWrites_1845_ == 0)
{
lean_object* v___x_1849_; 
lean_dec(v_axName_1841_);
v___x_1849_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v___x_1843_, v_env_1840_, v___f_1846_, v_asyncMode_1844_, v___x_1847_, v___x_1848_);
return v___x_1849_;
}
else
{
lean_object* v___x_1850_; lean_object* v___x_1851_; 
v___x_1850_ = l_Lean_Environment_logDeclChange(v_env_1840_, v_axName_1841_);
v___x_1851_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v___x_1843_, v___x_1850_, v___f_1846_, v_asyncMode_1844_, v___x_1847_, v___x_1848_);
return v___x_1851_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_hasNativeComputationAxiom___lam__0(lean_object* v_x_1852_){
_start:
{
if (lean_ptr_tag(v_x_1852_) == 4)
{
lean_object* v_declName_1853_; uint8_t v___x_1854_; 
v_declName_1853_ = lean_ctor_get(v_x_1852_, 0);
v___x_1854_ = l_Lean_isNativeComputationAxiomName(v_declName_1853_);
return v___x_1854_;
}
else
{
uint8_t v___x_1855_; 
v___x_1855_ = 0;
return v___x_1855_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasNativeComputationAxiom___lam__0___boxed(lean_object* v_x_1856_){
_start:
{
uint8_t v_res_1857_; lean_object* v_r_1858_; 
v_res_1857_ = l_Lean_Expr_hasNativeComputationAxiom___lam__0(v_x_1856_);
lean_dec_ref(v_x_1856_);
v_r_1858_ = lean_box(v_res_1857_);
return v_r_1858_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_hasNativeComputationAxiom(lean_object* v_e_1860_){
_start:
{
lean_object* v___f_1861_; lean_object* v___x_1862_; 
v___f_1861_ = ((lean_object*)(l_Lean_Expr_hasNativeComputationAxiom___closed__0));
v___x_1862_ = lean_find_expr(v___f_1861_, v_e_1860_);
if (!lean_is_scalar(v___x_1862_))
{
uint8_t v___x_1864_; 
lean_dec_ref_known(v___x_1862_, 1);
v___x_1864_ = 1;
return v___x_1864_;
}
else
{
uint8_t v___x_1863_; 
v___x_1863_ = 0;
return v___x_1863_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasNativeComputationAxiom___boxed(lean_object* v_e_1865_){
_start:
{
uint8_t v_res_1866_; lean_object* v_r_1867_; 
v_res_1866_ = l_Lean_Expr_hasNativeComputationAxiom(v_e_1865_);
lean_dec_ref(v_e_1865_);
v_r_1867_ = lean_box(v_res_1866_);
return v_r_1867_;
}
}
static lean_object* _init_l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__0(void){
_start:
{
lean_object* v___x_1868_; lean_object* v___x_1869_; 
v___x_1868_ = lean_unsigned_to_nat(64u);
v___x_1869_ = l_Lean_mkPtrSet___redArg(v___x_1868_);
return v___x_1869_;
}
}
static lean_object* _init_l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__1(void){
_start:
{
lean_object* v___x_1870_; lean_object* v___x_1871_; lean_object* v___x_1872_; 
v___x_1870_ = lean_box(0);
v___x_1871_ = lean_unsigned_to_nat(16u);
v___x_1872_ = lean_mk_array(v___x_1871_, v___x_1870_);
return v___x_1872_;
}
}
static lean_object* _init_l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__2(void){
_start:
{
lean_object* v___x_1873_; lean_object* v___x_1874_; lean_object* v___x_1875_; 
v___x_1873_ = lean_obj_once(&l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__1, &l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__1_once, _init_l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__1);
v___x_1874_ = lean_unsigned_to_nat(0u);
v___x_1875_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1875_, 0, v___x_1874_);
lean_ctor_set(v___x_1875_, 1, v___x_1873_);
return v___x_1875_;
}
}
static lean_object* _init_l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3(void){
_start:
{
lean_object* v___x_1876_; lean_object* v___x_1877_; lean_object* v___x_1878_; 
v___x_1876_ = lean_obj_once(&l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__2, &l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__2_once, _init_l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__2);
v___x_1877_ = lean_obj_once(&l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__0, &l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__0_once, _init_l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__0);
v___x_1878_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1878_, 0, v___x_1877_);
lean_ctor_set(v___x_1878_, 1, v___x_1876_);
return v___x_1878_;
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1(lean_object* v___f_1879_, lean_object* v_axs_1880_, lean_object* v_e_1881_){
_start:
{
lean_object* v___x_1882_; lean_object* v___x_1883_; lean_object* v_fst_1884_; 
v___x_1882_ = lean_obj_once(&l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3, &l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3_once, _init_l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3);
v___x_1883_ = l_Lean_Expr_FoldConstsImpl_fold___redArg(v___f_1879_, v_e_1881_, v_axs_1880_, v___x_1882_);
v_fst_1884_ = lean_ctor_get(v___x_1883_, 0);
lean_inc(v_fst_1884_);
lean_dec_ref(v___x_1883_);
return v_fst_1884_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Declaration_getNativeComputationAxioms_spec__0_spec__0(lean_object* v_a_1885_, lean_object* v_as_1886_, size_t v_i_1887_, size_t v_stop_1888_){
_start:
{
uint8_t v___x_1889_; 
v___x_1889_ = lean_usize_dec_eq(v_i_1887_, v_stop_1888_);
if (v___x_1889_ == 0)
{
lean_object* v___x_1890_; uint8_t v___x_1891_; 
v___x_1890_ = lean_array_uget_borrowed(v_as_1886_, v_i_1887_);
v___x_1891_ = lean_name_eq(v_a_1885_, v___x_1890_);
if (v___x_1891_ == 0)
{
size_t v___x_1892_; size_t v___x_1893_; 
v___x_1892_ = ((size_t)1ULL);
v___x_1893_ = lean_usize_add(v_i_1887_, v___x_1892_);
v_i_1887_ = v___x_1893_;
goto _start;
}
else
{
return v___x_1891_;
}
}
else
{
uint8_t v___x_1895_; 
v___x_1895_ = 0;
return v___x_1895_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Declaration_getNativeComputationAxioms_spec__0_spec__0___boxed(lean_object* v_a_1896_, lean_object* v_as_1897_, lean_object* v_i_1898_, lean_object* v_stop_1899_){
_start:
{
size_t v_i_boxed_1900_; size_t v_stop_boxed_1901_; uint8_t v_res_1902_; lean_object* v_r_1903_; 
v_i_boxed_1900_ = lean_unbox_usize(v_i_1898_);
lean_dec(v_i_1898_);
v_stop_boxed_1901_ = lean_unbox_usize(v_stop_1899_);
lean_dec(v_stop_1899_);
v_res_1902_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Declaration_getNativeComputationAxioms_spec__0_spec__0(v_a_1896_, v_as_1897_, v_i_boxed_1900_, v_stop_boxed_1901_);
lean_dec_ref(v_as_1897_);
lean_dec(v_a_1896_);
v_r_1903_ = lean_box(v_res_1902_);
return v_r_1903_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___at___00Lean_Declaration_getNativeComputationAxioms_spec__0(lean_object* v_as_1904_, lean_object* v_a_1905_){
_start:
{
lean_object* v___x_1906_; lean_object* v___x_1907_; uint8_t v___x_1908_; 
v___x_1906_ = lean_unsigned_to_nat(0u);
v___x_1907_ = lean_array_get_size(v_as_1904_);
v___x_1908_ = lean_nat_dec_lt(v___x_1906_, v___x_1907_);
if (v___x_1908_ == 0)
{
return v___x_1908_;
}
else
{
size_t v___x_1909_; size_t v___x_1910_; uint8_t v___x_1911_; 
v___x_1909_ = ((size_t)0ULL);
v___x_1910_ = lean_usize_of_nat(v___x_1907_);
v___x_1911_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Declaration_getNativeComputationAxioms_spec__0_spec__0(v_a_1905_, v_as_1904_, v___x_1909_, v___x_1910_);
return v___x_1911_;
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___at___00Lean_Declaration_getNativeComputationAxioms_spec__0___boxed(lean_object* v_as_1912_, lean_object* v_a_1913_){
_start:
{
uint8_t v_res_1914_; lean_object* v_r_1915_; 
v_res_1914_ = l_Array_contains___at___00Lean_Declaration_getNativeComputationAxioms_spec__0(v_as_1912_, v_a_1913_);
lean_dec(v_a_1913_);
lean_dec_ref(v_as_1912_);
v_r_1915_ = lean_box(v_res_1914_);
return v_r_1915_;
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__0(lean_object* v_c_1916_, lean_object* v_axs_1917_){
_start:
{
uint8_t v___x_1918_; 
v___x_1918_ = l_Lean_isNativeComputationAxiomName(v_c_1916_);
if (v___x_1918_ == 0)
{
lean_dec(v_c_1916_);
return v_axs_1917_;
}
else
{
uint8_t v___x_1919_; 
v___x_1919_ = l_Array_contains___at___00Lean_Declaration_getNativeComputationAxioms_spec__0(v_axs_1917_, v_c_1916_);
if (v___x_1919_ == 0)
{
lean_object* v___x_1920_; 
v___x_1920_ = lean_array_push(v_axs_1917_, v_c_1916_);
return v___x_1920_;
}
else
{
lean_dec(v_c_1916_);
return v_axs_1917_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__7(lean_object* v_x_1922_, lean_object* v_x_1923_){
_start:
{
if (!lean_is_scalar(v_x_1923_))
{
lean_object* v_head_1924_; lean_object* v_toConstantVal_1925_; lean_object* v_tail_1926_; lean_object* v_value_1927_; lean_object* v_type_1928_; lean_object* v___f_1929_; lean_object* v___x_1930_; lean_object* v___x_1931_; 
v_head_1924_ = lean_ctor_get(v_x_1923_, 0);
lean_inc(v_head_1924_);
v_toConstantVal_1925_ = lean_ctor_get(v_head_1924_, 0);
lean_inc_ref(v_toConstantVal_1925_);
v_tail_1926_ = lean_ctor_get(v_x_1923_, 1);
lean_inc(v_tail_1926_);
lean_dec_ref_known(v_x_1923_, 2);
v_value_1927_ = lean_ctor_get(v_head_1924_, 1);
lean_inc_ref(v_value_1927_);
lean_dec(v_head_1924_);
v_type_1928_ = lean_ctor_get(v_toConstantVal_1925_, 2);
lean_inc_ref(v_type_1928_);
lean_dec_ref(v_toConstantVal_1925_);
v___f_1929_ = ((lean_object*)(l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__7___closed__0));
v___x_1930_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1(v___f_1929_, v_x_1922_, v_type_1928_);
v___x_1931_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1(v___f_1929_, v___x_1930_, v_value_1927_);
v_x_1922_ = v___x_1931_;
v_x_1923_ = v_tail_1926_;
goto _start;
}
else
{
return v_x_1922_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__6_spec__9(lean_object* v_x_1933_, lean_object* v_x_1934_){
_start:
{
if (!lean_is_scalar(v_x_1934_))
{
lean_object* v_head_1935_; lean_object* v_tail_1936_; lean_object* v_type_1937_; lean_object* v___f_1938_; lean_object* v___x_1939_; lean_object* v___x_1940_; lean_object* v_fst_1941_; 
v_head_1935_ = lean_ctor_get(v_x_1934_, 0);
lean_inc(v_head_1935_);
v_tail_1936_ = lean_ctor_get(v_x_1934_, 1);
lean_inc(v_tail_1936_);
lean_dec_ref_known(v_x_1934_, 2);
v_type_1937_ = lean_ctor_get(v_head_1935_, 1);
lean_inc_ref(v_type_1937_);
lean_dec(v_head_1935_);
v___f_1938_ = ((lean_object*)(l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__7___closed__0));
v___x_1939_ = lean_obj_once(&l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3, &l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3_once, _init_l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3);
v___x_1940_ = l_Lean_Expr_FoldConstsImpl_fold___redArg(v___f_1938_, v_type_1937_, v_x_1933_, v___x_1939_);
v_fst_1941_ = lean_ctor_get(v___x_1940_, 0);
lean_inc(v_fst_1941_);
lean_dec_ref(v___x_1940_);
v_x_1933_ = v_fst_1941_;
v_x_1934_ = v_tail_1936_;
goto _start;
}
else
{
return v_x_1933_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__6(lean_object* v_x_1943_, lean_object* v_x_1944_){
_start:
{
if (!lean_is_scalar(v_x_1944_))
{
lean_object* v_head_1945_; lean_object* v_tail_1946_; lean_object* v_type_1947_; lean_object* v___f_1948_; lean_object* v___x_1949_; lean_object* v___x_1950_; lean_object* v_fst_1951_; lean_object* v___x_1952_; 
v_head_1945_ = lean_ctor_get(v_x_1944_, 0);
lean_inc(v_head_1945_);
v_tail_1946_ = lean_ctor_get(v_x_1944_, 1);
lean_inc(v_tail_1946_);
lean_dec_ref_known(v_x_1944_, 2);
v_type_1947_ = lean_ctor_get(v_head_1945_, 1);
lean_inc_ref(v_type_1947_);
lean_dec(v_head_1945_);
v___f_1948_ = ((lean_object*)(l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__7___closed__0));
v___x_1949_ = lean_obj_once(&l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3, &l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3_once, _init_l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3);
v___x_1950_ = l_Lean_Expr_FoldConstsImpl_fold___redArg(v___f_1948_, v_type_1947_, v_x_1943_, v___x_1949_);
v_fst_1951_ = lean_ctor_get(v___x_1950_, 0);
lean_inc(v_fst_1951_);
lean_dec_ref(v___x_1950_);
v___x_1952_ = l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__6_spec__9(v_fst_1951_, v_tail_1946_);
return v___x_1952_;
}
else
{
return v_x_1943_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__8_spec__12(lean_object* v_x_1953_, lean_object* v_x_1954_){
_start:
{
if (!lean_is_scalar(v_x_1954_))
{
lean_object* v_head_1955_; lean_object* v_tail_1956_; lean_object* v_type_1957_; lean_object* v_ctors_1958_; lean_object* v___f_1959_; lean_object* v___x_1960_; lean_object* v___x_1961_; lean_object* v_fst_1962_; lean_object* v___x_1963_; 
v_head_1955_ = lean_ctor_get(v_x_1954_, 0);
lean_inc(v_head_1955_);
v_tail_1956_ = lean_ctor_get(v_x_1954_, 1);
lean_inc(v_tail_1956_);
lean_dec_ref_known(v_x_1954_, 2);
v_type_1957_ = lean_ctor_get(v_head_1955_, 1);
lean_inc_ref(v_type_1957_);
v_ctors_1958_ = lean_ctor_get(v_head_1955_, 2);
lean_inc(v_ctors_1958_);
lean_dec(v_head_1955_);
v___f_1959_ = ((lean_object*)(l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__7___closed__0));
v___x_1960_ = lean_obj_once(&l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3, &l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3_once, _init_l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3);
v___x_1961_ = l_Lean_Expr_FoldConstsImpl_fold___redArg(v___f_1959_, v_type_1957_, v_x_1953_, v___x_1960_);
v_fst_1962_ = lean_ctor_get(v___x_1961_, 0);
lean_inc(v_fst_1962_);
lean_dec_ref(v___x_1961_);
v___x_1963_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__6(v_fst_1962_, v_ctors_1958_);
v_x_1953_ = v___x_1963_;
v_x_1954_ = v_tail_1956_;
goto _start;
}
else
{
return v_x_1953_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__8(lean_object* v_x_1965_, lean_object* v_x_1966_){
_start:
{
if (!lean_is_scalar(v_x_1966_))
{
lean_object* v_head_1967_; lean_object* v_tail_1968_; lean_object* v_type_1969_; lean_object* v_ctors_1970_; lean_object* v___f_1971_; lean_object* v___x_1972_; lean_object* v___x_1973_; lean_object* v_fst_1974_; lean_object* v___x_1975_; lean_object* v___x_1976_; 
v_head_1967_ = lean_ctor_get(v_x_1966_, 0);
lean_inc(v_head_1967_);
v_tail_1968_ = lean_ctor_get(v_x_1966_, 1);
lean_inc(v_tail_1968_);
lean_dec_ref_known(v_x_1966_, 2);
v_type_1969_ = lean_ctor_get(v_head_1967_, 1);
lean_inc_ref(v_type_1969_);
v_ctors_1970_ = lean_ctor_get(v_head_1967_, 2);
lean_inc(v_ctors_1970_);
lean_dec(v_head_1967_);
v___f_1971_ = ((lean_object*)(l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__7___closed__0));
v___x_1972_ = lean_obj_once(&l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3, &l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3_once, _init_l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3);
v___x_1973_ = l_Lean_Expr_FoldConstsImpl_fold___redArg(v___f_1971_, v_type_1969_, v_x_1965_, v___x_1972_);
v_fst_1974_ = lean_ctor_get(v___x_1973_, 0);
lean_inc(v_fst_1974_);
lean_dec_ref(v___x_1973_);
v___x_1975_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__6(v_fst_1974_, v_ctors_1970_);
v___x_1976_ = l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__8_spec__12(v___x_1975_, v_tail_1968_);
return v___x_1976_;
}
else
{
return v_x_1965_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2(lean_object* v_d_1977_, lean_object* v_a_1978_){
_start:
{
lean_object* v___f_1979_; 
v___f_1979_ = ((lean_object*)(l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__7___closed__0));
switch(lean_obj_tag(v_d_1977_))
{
case 0:
{
lean_object* v_val_1980_; lean_object* v_toConstantVal_1981_; lean_object* v_type_1982_; lean_object* v___x_1983_; 
v_val_1980_ = lean_ctor_get(v_d_1977_, 0);
lean_inc_ref(v_val_1980_);
lean_dec_ref_known(v_d_1977_, 1);
v_toConstantVal_1981_ = lean_ctor_get(v_val_1980_, 0);
lean_inc_ref(v_toConstantVal_1981_);
lean_dec_ref(v_val_1980_);
v_type_1982_ = lean_ctor_get(v_toConstantVal_1981_, 2);
lean_inc_ref(v_type_1982_);
lean_dec_ref(v_toConstantVal_1981_);
v___x_1983_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1(v___f_1979_, v_a_1978_, v_type_1982_);
return v___x_1983_;
}
case 4:
{
return v_a_1978_;
}
case 5:
{
lean_object* v_defns_1984_; lean_object* v___x_1985_; 
v_defns_1984_ = lean_ctor_get(v_d_1977_, 0);
lean_inc(v_defns_1984_);
lean_dec_ref_known(v_d_1977_, 1);
v___x_1985_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__7(v_a_1978_, v_defns_1984_);
return v___x_1985_;
}
case 6:
{
lean_object* v_types_1986_; lean_object* v___x_1987_; 
v_types_1986_ = lean_ctor_get(v_d_1977_, 2);
lean_inc(v_types_1986_);
lean_dec_ref_known(v_d_1977_, 3);
v___x_1987_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__8(v_a_1978_, v_types_1986_);
return v___x_1987_;
}
default: 
{
lean_object* v_val_1988_; lean_object* v_toConstantVal_1989_; lean_object* v_value_1990_; lean_object* v_type_1991_; lean_object* v___x_1992_; lean_object* v___x_1993_; 
v_val_1988_ = lean_ctor_get(v_d_1977_, 0);
lean_inc_ref(v_val_1988_);
lean_dec(v_d_1977_);
v_toConstantVal_1989_ = lean_ctor_get(v_val_1988_, 0);
lean_inc_ref(v_toConstantVal_1989_);
v_value_1990_ = lean_ctor_get(v_val_1988_, 1);
lean_inc_ref(v_value_1990_);
lean_dec_ref(v_val_1988_);
v_type_1991_ = lean_ctor_get(v_toConstantVal_1989_, 2);
lean_inc_ref(v_type_1991_);
lean_dec_ref(v_toConstantVal_1989_);
v___x_1992_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1(v___f_1979_, v_a_1978_, v_type_1991_);
v___x_1993_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1(v___f_1979_, v___x_1992_, v_value_1990_);
return v___x_1993_;
}
}
}
}
LEAN_EXPORT uint8_t l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1___lam__0(uint8_t v_r_1994_, lean_object* v_e_1995_){
_start:
{
if (v_r_1994_ == 0)
{
uint8_t v___x_1996_; 
v___x_1996_ = l_Lean_Expr_hasNativeComputationAxiom(v_e_1995_);
return v___x_1996_;
}
else
{
return v_r_1994_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1___lam__0___boxed(lean_object* v_r_1997_, lean_object* v_e_1998_){
_start:
{
uint8_t v_r_boxed_1999_; uint8_t v_res_2000_; lean_object* v_r_2001_; 
v_r_boxed_1999_ = lean_unbox(v_r_1997_);
v_res_2000_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1___lam__0(v_r_boxed_1999_, v_e_1998_);
lean_dec_ref(v_e_1998_);
v_r_2001_ = lean_box(v_res_2000_);
return v_r_2001_;
}
}
LEAN_EXPORT uint8_t l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__2_spec__3(uint8_t v_x_2002_, lean_object* v_x_2003_){
_start:
{
if (!lean_is_scalar(v_x_2003_))
{
if (v_x_2002_ == 0)
{
lean_object* v_head_2004_; lean_object* v_tail_2005_; lean_object* v_type_2006_; uint8_t v___x_2007_; 
v_head_2004_ = lean_ctor_get(v_x_2003_, 0);
v_tail_2005_ = lean_ctor_get(v_x_2003_, 1);
v_type_2006_ = lean_ctor_get(v_head_2004_, 1);
v___x_2007_ = l_Lean_Expr_hasNativeComputationAxiom(v_type_2006_);
v_x_2002_ = v___x_2007_;
v_x_2003_ = v_tail_2005_;
goto _start;
}
else
{
lean_object* v_tail_2009_; 
v_tail_2009_ = lean_ctor_get(v_x_2003_, 1);
v_x_2003_ = v_tail_2009_;
goto _start;
}
}
else
{
return v_x_2002_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__2_spec__3___boxed(lean_object* v_x_2011_, lean_object* v_x_2012_){
_start:
{
uint8_t v_x_1751__boxed_2013_; uint8_t v_res_2014_; lean_object* v_r_2015_; 
v_x_1751__boxed_2013_ = lean_unbox(v_x_2011_);
v_res_2014_ = l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__2_spec__3(v_x_1751__boxed_2013_, v_x_2012_);
lean_dec(v_x_2012_);
v_r_2015_ = lean_box(v_res_2014_);
return v_r_2015_;
}
}
LEAN_EXPORT uint8_t l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__2(uint8_t v_x_2016_, lean_object* v_x_2017_){
_start:
{
if (!lean_is_scalar(v_x_2017_))
{
if (v_x_2016_ == 0)
{
lean_object* v_head_2018_; lean_object* v_tail_2019_; lean_object* v_type_2020_; uint8_t v___x_2021_; uint8_t v___x_2022_; 
v_head_2018_ = lean_ctor_get(v_x_2017_, 0);
v_tail_2019_ = lean_ctor_get(v_x_2017_, 1);
v_type_2020_ = lean_ctor_get(v_head_2018_, 1);
v___x_2021_ = l_Lean_Expr_hasNativeComputationAxiom(v_type_2020_);
v___x_2022_ = l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__2_spec__3(v___x_2021_, v_tail_2019_);
return v___x_2022_;
}
else
{
lean_object* v_tail_2023_; uint8_t v___x_2024_; 
v_tail_2023_ = lean_ctor_get(v_x_2017_, 1);
v___x_2024_ = l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__2_spec__3(v_x_2016_, v_tail_2023_);
return v___x_2024_;
}
}
else
{
return v_x_2016_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__2___boxed(lean_object* v_x_2025_, lean_object* v_x_2026_){
_start:
{
uint8_t v_x_1769__boxed_2027_; uint8_t v_res_2028_; lean_object* v_r_2029_; 
v_x_1769__boxed_2027_ = lean_unbox(v_x_2025_);
v_res_2028_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__2(v_x_1769__boxed_2027_, v_x_2026_);
lean_dec(v_x_2026_);
v_r_2029_ = lean_box(v_res_2028_);
return v_r_2029_;
}
}
LEAN_EXPORT uint8_t l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__4_spec__6(uint8_t v_x_2030_, lean_object* v_x_2031_){
_start:
{
if (!lean_is_scalar(v_x_2031_))
{
lean_object* v_head_2032_; lean_object* v_tail_2033_; lean_object* v_type_2034_; lean_object* v_ctors_2035_; uint8_t v___y_2037_; 
v_head_2032_ = lean_ctor_get(v_x_2031_, 0);
v_tail_2033_ = lean_ctor_get(v_x_2031_, 1);
v_type_2034_ = lean_ctor_get(v_head_2032_, 1);
v_ctors_2035_ = lean_ctor_get(v_head_2032_, 2);
if (v_x_2030_ == 0)
{
uint8_t v___x_2040_; 
v___x_2040_ = l_Lean_Expr_hasNativeComputationAxiom(v_type_2034_);
v___y_2037_ = v___x_2040_;
goto v___jp_2036_;
}
else
{
v___y_2037_ = v_x_2030_;
goto v___jp_2036_;
}
v___jp_2036_:
{
uint8_t v___x_2038_; 
v___x_2038_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__2(v___y_2037_, v_ctors_2035_);
v_x_2030_ = v___x_2038_;
v_x_2031_ = v_tail_2033_;
goto _start;
}
}
else
{
return v_x_2030_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__4_spec__6___boxed(lean_object* v_x_2041_, lean_object* v_x_2042_){
_start:
{
uint8_t v_x_1787__boxed_2043_; uint8_t v_res_2044_; lean_object* v_r_2045_; 
v_x_1787__boxed_2043_ = lean_unbox(v_x_2041_);
v_res_2044_ = l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__4_spec__6(v_x_1787__boxed_2043_, v_x_2042_);
lean_dec(v_x_2042_);
v_r_2045_ = lean_box(v_res_2044_);
return v_r_2045_;
}
}
LEAN_EXPORT uint8_t l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__4(uint8_t v_x_2046_, lean_object* v_x_2047_){
_start:
{
if (!lean_is_scalar(v_x_2047_))
{
lean_object* v_head_2048_; lean_object* v_tail_2049_; lean_object* v_type_2050_; lean_object* v_ctors_2051_; uint8_t v___y_2053_; 
v_head_2048_ = lean_ctor_get(v_x_2047_, 0);
v_tail_2049_ = lean_ctor_get(v_x_2047_, 1);
v_type_2050_ = lean_ctor_get(v_head_2048_, 1);
v_ctors_2051_ = lean_ctor_get(v_head_2048_, 2);
if (v_x_2046_ == 0)
{
uint8_t v___x_2056_; 
v___x_2056_ = l_Lean_Expr_hasNativeComputationAxiom(v_type_2050_);
v___y_2053_ = v___x_2056_;
goto v___jp_2052_;
}
else
{
v___y_2053_ = v_x_2046_;
goto v___jp_2052_;
}
v___jp_2052_:
{
uint8_t v___x_2054_; uint8_t v___x_2055_; 
v___x_2054_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__2(v___y_2053_, v_ctors_2051_);
v___x_2055_ = l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__4_spec__6(v___x_2054_, v_tail_2049_);
return v___x_2055_;
}
}
else
{
return v_x_2046_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__4___boxed(lean_object* v_x_2057_, lean_object* v_x_2058_){
_start:
{
uint8_t v_x_1807__boxed_2059_; uint8_t v_res_2060_; lean_object* v_r_2061_; 
v_x_1807__boxed_2059_ = lean_unbox(v_x_2057_);
v_res_2060_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__4(v_x_1807__boxed_2059_, v_x_2058_);
lean_dec(v_x_2058_);
v_r_2061_ = lean_box(v_res_2060_);
return v_r_2061_;
}
}
LEAN_EXPORT uint8_t l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__3(uint8_t v_x_2062_, lean_object* v_x_2063_){
_start:
{
if (!lean_is_scalar(v_x_2063_))
{
lean_object* v_head_2064_; lean_object* v_toConstantVal_2065_; lean_object* v_tail_2066_; lean_object* v_value_2067_; lean_object* v_type_2068_; uint8_t v___x_2069_; uint8_t v___x_2070_; 
v_head_2064_ = lean_ctor_get(v_x_2063_, 0);
v_toConstantVal_2065_ = lean_ctor_get(v_head_2064_, 0);
v_tail_2066_ = lean_ctor_get(v_x_2063_, 1);
v_value_2067_ = lean_ctor_get(v_head_2064_, 1);
v_type_2068_ = lean_ctor_get(v_toConstantVal_2065_, 2);
v___x_2069_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1___lam__0(v_x_2062_, v_type_2068_);
v___x_2070_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1___lam__0(v___x_2069_, v_value_2067_);
v_x_2062_ = v___x_2070_;
v_x_2063_ = v_tail_2066_;
goto _start;
}
else
{
return v_x_2062_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__3___boxed(lean_object* v_x_2072_, lean_object* v_x_2073_){
_start:
{
uint8_t v_x_1827__boxed_2074_; uint8_t v_res_2075_; lean_object* v_r_2076_; 
v_x_1827__boxed_2074_ = lean_unbox(v_x_2072_);
v_res_2075_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__3(v_x_1827__boxed_2074_, v_x_2073_);
lean_dec(v_x_2073_);
v_r_2076_ = lean_box(v_res_2075_);
return v_r_2076_;
}
}
LEAN_EXPORT uint8_t l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1(lean_object* v_d_2077_, uint8_t v_a_2078_){
_start:
{
switch(lean_obj_tag(v_d_2077_))
{
case 0:
{
lean_object* v_val_2079_; lean_object* v_toConstantVal_2080_; lean_object* v_type_2081_; uint8_t v___x_2082_; 
v_val_2079_ = lean_ctor_get(v_d_2077_, 0);
v_toConstantVal_2080_ = lean_ctor_get(v_val_2079_, 0);
v_type_2081_ = lean_ctor_get(v_toConstantVal_2080_, 2);
v___x_2082_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1___lam__0(v_a_2078_, v_type_2081_);
return v___x_2082_;
}
case 4:
{
return v_a_2078_;
}
case 5:
{
lean_object* v_defns_2083_; uint8_t v___x_2084_; 
v_defns_2083_ = lean_ctor_get(v_d_2077_, 0);
v___x_2084_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__3(v_a_2078_, v_defns_2083_);
return v___x_2084_;
}
case 6:
{
lean_object* v_types_2085_; uint8_t v___x_2086_; 
v_types_2085_ = lean_ctor_get(v_d_2077_, 2);
v___x_2086_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__4(v_a_2078_, v_types_2085_);
return v___x_2086_;
}
default: 
{
lean_object* v_val_2087_; lean_object* v_toConstantVal_2088_; lean_object* v_value_2089_; lean_object* v_type_2090_; uint8_t v___x_2091_; uint8_t v___x_2092_; 
v_val_2087_ = lean_ctor_get(v_d_2077_, 0);
v_toConstantVal_2088_ = lean_ctor_get(v_val_2087_, 0);
v_value_2089_ = lean_ctor_get(v_val_2087_, 1);
v_type_2090_ = lean_ctor_get(v_toConstantVal_2088_, 2);
v___x_2091_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1___lam__0(v_a_2078_, v_type_2090_);
v___x_2092_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1___lam__0(v___x_2091_, v_value_2089_);
return v___x_2092_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1___boxed(lean_object* v_d_2093_, lean_object* v_a_2094_){
_start:
{
uint8_t v_a_boxed_2095_; uint8_t v_res_2096_; lean_object* v_r_2097_; 
v_a_boxed_2095_ = lean_unbox(v_a_2094_);
v_res_2096_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1(v_d_2093_, v_a_boxed_2095_);
lean_dec(v_d_2093_);
v_r_2097_ = lean_box(v_res_2096_);
return v_r_2097_;
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_getNativeComputationAxioms(lean_object* v_d_2100_){
_start:
{
uint8_t v___x_2101_; uint8_t v___x_2102_; 
v___x_2101_ = 0;
v___x_2102_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1(v_d_2100_, v___x_2101_);
if (v___x_2102_ == 0)
{
lean_object* v___x_2103_; 
lean_dec(v_d_2100_);
v___x_2103_ = ((lean_object*)(l_Lean_Declaration_getNativeComputationAxioms___closed__0));
return v___x_2103_;
}
else
{
lean_object* v___x_2104_; lean_object* v___x_2105_; 
v___x_2104_ = ((lean_object*)(l_Lean_Declaration_getNativeComputationAxioms___closed__0));
v___x_2105_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2(v_d_2100_, v___x_2104_);
return v___x_2105_;
}
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_checkTrustEvalAsAxioms_spec__2(lean_object* v_x_2106_, lean_object* v_x_2107_){
_start:
{
if (!lean_is_scalar(v_x_2106_))
{
if (!lean_is_scalar(v_x_2107_))
{
lean_object* v_val_2111_; lean_object* v_val_2112_; uint8_t v_decide_2113_; 
v_val_2111_ = lean_ctor_get(v_x_2106_, 0);
v_val_2112_ = lean_ctor_get(v_x_2107_, 0);
v_decide_2113_ = lean_nat_dec_eq(v_val_2111_, v_val_2112_);
return v_decide_2113_;
}
else
{
uint8_t v___x_2110_; 
v___x_2110_ = 0;
return v___x_2110_;
}
}
else
{
if (!lean_is_scalar(v_x_2107_))
{
uint8_t v___x_2109_; 
v___x_2109_ = 0;
return v___x_2109_;
}
else
{
uint8_t v___x_2108_; 
v___x_2108_ = 1;
return v___x_2108_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_checkTrustEvalAsAxioms_spec__2___boxed(lean_object* v_x_2114_, lean_object* v_x_2115_){
_start:
{
uint8_t v_res_2116_; lean_object* v_r_2117_; 
v_res_2116_ = l_instBEqOption_beq___at___00Lean_checkTrustEvalAsAxioms_spec__2(v_x_2114_, v_x_2115_);
lean_dec(v_x_2115_);
lean_dec(v_x_2114_);
v_r_2117_ = lean_box(v_res_2116_);
return v_r_2117_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_checkTrustEvalAsAxioms_spec__6(lean_object* v___x_2118_, lean_object* v_a_2119_, lean_object* v_a_2120_){
_start:
{
if (!lean_is_scalar(v_a_2119_))
{
lean_object* v_head_2122_; lean_object* v_tail_2123_; lean_object* v___x_2125_; uint8_t v_isShared_2126_; uint8_t v_isSharedCheck_2137_; 
v_head_2122_ = lean_ctor_get(v_a_2119_, 0);
v_tail_2123_ = lean_ctor_get(v_a_2119_, 1);
v_isSharedCheck_2137_ = !lean_is_exclusive(v_a_2119_);
if (v_isSharedCheck_2137_ == 0)
{
v___x_2125_ = v_a_2119_;
v_isShared_2126_ = v_isSharedCheck_2137_;
goto v_resetjp_2124_;
}
else
{
lean_inc(v_tail_2123_);
lean_inc(v_head_2122_);
lean_dec(v_a_2119_);
v___x_2125_ = lean_box(0);
v_isShared_2126_ = v_isSharedCheck_2137_;
goto v_resetjp_2124_;
}
v_resetjp_2124_:
{
lean_object* v___x_2127_; uint8_t v___x_2128_; lean_object* v___x_2129_; lean_object* v___x_2130_; lean_object* v___x_2131_; lean_object* v___x_2132_; lean_object* v___x_2134_; 
v___x_2127_ = lean_unsigned_to_nat(0u);
v___x_2128_ = lean_nat_dec_eq(v___x_2118_, v___x_2127_);
v___x_2129_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__17, &l_Lean_warnIfUsesSorry___closed__17_once, _init_l_Lean_warnIfUsesSorry___closed__17);
v___x_2130_ = l_Lean_MessageData_ofConstName(v_head_2122_, v___x_2128_);
v___x_2131_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2131_, 0, v___x_2129_);
lean_ctor_set(v___x_2131_, 1, v___x_2130_);
v___x_2132_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2132_, 0, v___x_2131_);
lean_ctor_set(v___x_2132_, 1, v___x_2129_);
if (v_isShared_2126_ == 0)
{
lean_ctor_set(v___x_2125_, 1, v_a_2120_);
lean_ctor_set(v___x_2125_, 0, v___x_2132_);
v___x_2134_ = v___x_2125_;
goto v_reusejp_2133_;
}
else
{
lean_object* v_reuseFailAlloc_2136_; 
v_reuseFailAlloc_2136_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2136_, 0, v___x_2132_);
lean_ctor_set(v_reuseFailAlloc_2136_, 1, v_a_2120_);
v___x_2134_ = v_reuseFailAlloc_2136_;
goto v_reusejp_2133_;
}
v_reusejp_2133_:
{
v_a_2119_ = v_tail_2123_;
v_a_2120_ = v___x_2134_;
goto _start;
}
}
}
else
{
lean_object* v___x_2121_; 
v___x_2121_ = l_List_reverse___redArg(v_a_2120_);
return v___x_2121_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_checkTrustEvalAsAxioms_spec__6___boxed(lean_object* v___x_2138_, lean_object* v_a_2139_, lean_object* v_a_2140_){
_start:
{
lean_object* v_res_2141_; 
v_res_2141_ = l_List_mapTR_loop___at___00Lean_checkTrustEvalAsAxioms_spec__6(v___x_2138_, v_a_2139_, v_a_2140_);
lean_dec(v___x_2138_);
return v_res_2141_;
}
}
LEAN_EXPORT lean_object* l_Lean_logErrorAt___at___00Lean_checkTrustEvalAsAxioms_spec__5(lean_object* v_ref_2142_, lean_object* v_msgData_2143_, lean_object* v___y_2144_, lean_object* v___y_2145_){
_start:
{
uint8_t v___x_2147_; uint8_t v___x_2148_; lean_object* v___x_2149_; 
v___x_2147_ = 2;
v___x_2148_ = 0;
v___x_2149_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12(v_ref_2142_, v_msgData_2143_, v___x_2147_, v___x_2148_, v___y_2144_, v___y_2145_);
return v___x_2149_;
}
}
LEAN_EXPORT lean_object* l_Lean_logErrorAt___at___00Lean_checkTrustEvalAsAxioms_spec__5___boxed(lean_object* v_ref_2150_, lean_object* v_msgData_2151_, lean_object* v___y_2152_, lean_object* v___y_2153_, lean_object* v___y_2154_){
_start:
{
lean_object* v_res_2155_; 
v_res_2155_ = l_Lean_logErrorAt___at___00Lean_checkTrustEvalAsAxioms_spec__5(v_ref_2150_, v_msgData_2151_, v___y_2152_, v___y_2153_);
lean_dec(v___y_2153_);
lean_dec_ref(v___y_2152_);
lean_dec(v_ref_2150_);
return v_res_2155_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__1(void){
_start:
{
lean_object* v___x_2157_; lean_object* v___x_2158_; 
v___x_2157_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__0));
v___x_2158_ = l_Lean_stringToMessageData(v___x_2157_);
return v___x_2158_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__3(void){
_start:
{
lean_object* v___x_2160_; lean_object* v___x_2161_; 
v___x_2160_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__2));
v___x_2161_ = l_Lean_stringToMessageData(v___x_2160_);
return v___x_2161_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__6(void){
_start:
{
lean_object* v___x_2165_; lean_object* v___x_2166_; 
v___x_2165_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__5));
v___x_2166_ = l_Lean_MessageData_ofFormat(v___x_2165_);
return v___x_2166_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__8(void){
_start:
{
lean_object* v___x_2168_; lean_object* v___x_2169_; 
v___x_2168_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__7));
v___x_2169_ = l_Lean_stringToMessageData(v___x_2168_);
return v___x_2169_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__10(void){
_start:
{
lean_object* v___x_2171_; lean_object* v___x_2172_; 
v___x_2171_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__9));
v___x_2172_ = l_Lean_stringToMessageData(v___x_2171_);
return v___x_2172_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7(lean_object* v___x_2173_, lean_object* v_as_2174_, size_t v_sz_2175_, size_t v_i_2176_, lean_object* v_b_2177_, lean_object* v___y_2178_, lean_object* v___y_2179_){
_start:
{
uint8_t v___x_2181_; 
v___x_2181_ = lean_usize_dec_lt(v_i_2176_, v_sz_2175_);
if (v___x_2181_ == 0)
{
lean_object* v___x_2182_; 
v___x_2182_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2182_, 0, v_b_2177_);
return v___x_2182_;
}
else
{
lean_object* v_a_2183_; lean_object* v_fst_2184_; lean_object* v_snd_2185_; lean_object* v___x_2187_; uint8_t v_isShared_2188_; uint8_t v_isSharedCheck_2218_; 
v_a_2183_ = lean_array_uget(v_as_2174_, v_i_2176_);
v_fst_2184_ = lean_ctor_get(v_a_2183_, 0);
v_snd_2185_ = lean_ctor_get(v_a_2183_, 1);
v_isSharedCheck_2218_ = !lean_is_exclusive(v_a_2183_);
if (v_isSharedCheck_2218_ == 0)
{
v___x_2187_ = v_a_2183_;
v_isShared_2188_ = v_isSharedCheck_2218_;
goto v_resetjp_2186_;
}
else
{
lean_inc(v_snd_2185_);
lean_inc(v_fst_2184_);
lean_dec(v_a_2183_);
v___x_2187_ = lean_box(0);
v_isShared_2188_ = v_isSharedCheck_2218_;
goto v_resetjp_2186_;
}
v_resetjp_2186_:
{
lean_object* v___x_2189_; lean_object* v___y_2191_; lean_object* v___x_2206_; lean_object* v___x_2207_; lean_object* v___x_2208_; lean_object* v___x_2209_; lean_object* v___x_2210_; lean_object* v___x_2211_; lean_object* v___x_2212_; uint8_t v___x_2213_; 
v___x_2189_ = lean_box(0);
lean_inc(v_snd_2185_);
v___x_2206_ = lean_array_to_list(v_snd_2185_);
v___x_2207_ = lean_box(0);
v___x_2208_ = l_List_mapTR_loop___at___00Lean_checkTrustEvalAsAxioms_spec__6(v___x_2173_, v___x_2206_, v___x_2207_);
v___x_2209_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__6, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__6_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__6);
v___x_2210_ = l_Lean_MessageData_joinSep(v___x_2208_, v___x_2209_);
v___x_2211_ = lean_array_get_size(v_snd_2185_);
lean_dec(v_snd_2185_);
v___x_2212_ = lean_unsigned_to_nat(1u);
v___x_2213_ = lean_nat_dec_eq(v___x_2211_, v___x_2212_);
if (v___x_2213_ == 0)
{
lean_object* v___x_2214_; lean_object* v___x_2215_; 
v___x_2214_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__8, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__8_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__8);
v___x_2215_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2215_, 0, v___x_2214_);
lean_ctor_set(v___x_2215_, 1, v___x_2210_);
v___y_2191_ = v___x_2215_;
goto v___jp_2190_;
}
else
{
lean_object* v___x_2216_; lean_object* v___x_2217_; 
v___x_2216_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__10, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__10_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__10);
v___x_2217_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2217_, 0, v___x_2216_);
lean_ctor_set(v___x_2217_, 1, v___x_2210_);
v___y_2191_ = v___x_2217_;
goto v___jp_2190_;
}
v___jp_2190_:
{
lean_object* v___x_2192_; lean_object* v___x_2193_; lean_object* v___x_2195_; 
v___x_2192_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__17, &l_Lean_warnIfUsesSorry___closed__17_once, _init_l_Lean_warnIfUsesSorry___closed__17);
lean_inc(v_fst_2184_);
v___x_2193_ = l_Lean_MessageData_ofSyntax(v_fst_2184_);
if (v_isShared_2188_ == 0)
{
lean_ctor_set_tag(v___x_2187_, 7);
lean_ctor_set(v___x_2187_, 1, v___x_2193_);
lean_ctor_set(v___x_2187_, 0, v___x_2192_);
v___x_2195_ = v___x_2187_;
goto v_reusejp_2194_;
}
else
{
lean_object* v_reuseFailAlloc_2205_; 
v_reuseFailAlloc_2205_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2205_, 0, v___x_2192_);
lean_ctor_set(v_reuseFailAlloc_2205_, 1, v___x_2193_);
v___x_2195_ = v_reuseFailAlloc_2205_;
goto v_reusejp_2194_;
}
v_reusejp_2194_:
{
lean_object* v___x_2196_; lean_object* v___x_2197_; lean_object* v___x_2198_; lean_object* v___x_2199_; lean_object* v___x_2200_; lean_object* v___x_2201_; 
v___x_2196_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__1);
v___x_2197_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2197_, 0, v___x_2195_);
lean_ctor_set(v___x_2197_, 1, v___x_2196_);
v___x_2198_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2198_, 0, v___x_2197_);
lean_ctor_set(v___x_2198_, 1, v___y_2191_);
v___x_2199_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__3);
v___x_2200_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2200_, 0, v___x_2198_);
lean_ctor_set(v___x_2200_, 1, v___x_2199_);
v___x_2201_ = l_Lean_logErrorAt___at___00Lean_checkTrustEvalAsAxioms_spec__5(v_fst_2184_, v___x_2200_, v___y_2178_, v___y_2179_);
lean_dec(v_fst_2184_);
if (lean_ptr_tag(v___x_2201_) == 0)
{
size_t v___x_2202_; size_t v___x_2203_; 
lean_dec_ref_known(v___x_2201_, 1);
v___x_2202_ = ((size_t)1ULL);
v___x_2203_ = lean_usize_add(v_i_2176_, v___x_2202_);
v_i_2176_ = v___x_2203_;
v_b_2177_ = v___x_2189_;
goto _start;
}
else
{
return v___x_2201_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___boxed(lean_object* v___x_2219_, lean_object* v_as_2220_, lean_object* v_sz_2221_, lean_object* v_i_2222_, lean_object* v_b_2223_, lean_object* v___y_2224_, lean_object* v___y_2225_, lean_object* v___y_2226_){
_start:
{
size_t v_sz_boxed_2227_; size_t v_i_boxed_2228_; lean_object* v_res_2229_; 
v_sz_boxed_2227_ = lean_unbox_usize(v_sz_2221_);
lean_dec(v_sz_2221_);
v_i_boxed_2228_ = lean_unbox_usize(v_i_2222_);
lean_dec(v_i_2222_);
v_res_2229_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7(v___x_2219_, v_as_2220_, v_sz_boxed_2227_, v_i_boxed_2228_, v_b_2223_, v___y_2224_, v___y_2225_);
lean_dec(v___y_2225_);
lean_dec_ref(v___y_2224_);
lean_dec_ref(v_as_2220_);
lean_dec(v___x_2219_);
return v_res_2229_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00Lean_checkTrustEvalAsAxioms_spec__3(lean_object* v___x_2230_, lean_object* v___x_2231_, lean_object* v___x_2232_, lean_object* v_as_2233_, lean_object* v_j_2234_){
_start:
{
uint8_t v___y_2240_; lean_object* v___x_2242_; uint8_t v___x_2243_; 
v___x_2242_ = lean_array_get_size(v_as_2233_);
v___x_2243_ = lean_nat_dec_lt(v_j_2234_, v___x_2242_);
if (v___x_2243_ == 0)
{
lean_object* v___x_2244_; 
lean_dec(v_j_2234_);
v___x_2244_ = lean_box(0);
return v___x_2244_;
}
else
{
lean_object* v___x_2245_; lean_object* v_fst_2246_; lean_object* v___x_2247_; uint8_t v___x_2248_; 
v___x_2245_ = lean_array_fget_borrowed(v_as_2233_, v_j_2234_);
v_fst_2246_ = lean_ctor_get(v___x_2245_, 0);
v___x_2247_ = lean_unsigned_to_nat(0u);
v___x_2248_ = lean_nat_dec_eq(v___x_2231_, v___x_2247_);
if (!lean_is_scalar(v___x_2230_))
{
lean_object* v___x_2249_; uint8_t v___x_2250_; 
v___x_2249_ = l_Lean_Syntax_getPos_x3f(v_fst_2246_, v___x_2248_);
v___x_2250_ = l_instBEqOption_beq___at___00Lean_checkTrustEvalAsAxioms_spec__2(v___x_2249_, v___x_2230_);
lean_dec(v___x_2249_);
if (v___x_2250_ == 0)
{
goto v___jp_2235_;
}
else
{
lean_object* v___x_2251_; uint8_t v___x_2252_; 
v___x_2251_ = l_Lean_Syntax_getTailPos_x3f(v_fst_2246_, v___x_2248_);
v___x_2252_ = l_instBEqOption_beq___at___00Lean_checkTrustEvalAsAxioms_spec__2(v___x_2251_, v___x_2232_);
lean_dec(v___x_2251_);
v___y_2240_ = v___x_2252_;
goto v___jp_2239_;
}
}
else
{
v___y_2240_ = v___x_2248_;
goto v___jp_2239_;
}
}
v___jp_2235_:
{
lean_object* v___x_2236_; lean_object* v___x_2237_; 
v___x_2236_ = lean_unsigned_to_nat(1u);
v___x_2237_ = lean_nat_add(v_j_2234_, v___x_2236_);
lean_dec(v_j_2234_);
v_j_2234_ = v___x_2237_;
goto _start;
}
v___jp_2239_:
{
if (v___y_2240_ == 0)
{
goto v___jp_2235_;
}
else
{
lean_object* v___x_2241_; 
v___x_2241_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2241_, 0, v_j_2234_);
return v___x_2241_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00Lean_checkTrustEvalAsAxioms_spec__3___boxed(lean_object* v___x_2253_, lean_object* v___x_2254_, lean_object* v___x_2255_, lean_object* v_as_2256_, lean_object* v_j_2257_){
_start:
{
lean_object* v_res_2258_; 
v_res_2258_ = l_Array_findIdx_x3f_loop___at___00Lean_checkTrustEvalAsAxioms_spec__3(v___x_2253_, v___x_2254_, v___x_2255_, v_as_2256_, v_j_2257_);
lean_dec_ref(v_as_2256_);
lean_dec(v___x_2255_);
lean_dec(v___x_2254_);
lean_dec(v___x_2253_);
return v_res_2258_;
}
}
LEAN_EXPORT uint8_t l_List_any___at___00Lean_checkTrustEvalAsAxioms_spec__1(lean_object* v___x_2259_, lean_object* v_x_2260_){
_start:
{
if (!lean_is_scalar(v_x_2260_))
{
lean_object* v_head_2262_; lean_object* v_tail_2263_; uint8_t v___x_2264_; 
v_head_2262_ = lean_ctor_get(v_x_2260_, 0);
v_tail_2263_ = lean_ctor_get(v_x_2260_, 1);
v___x_2264_ = l_Lean_Name_isPrefixOf(v___x_2259_, v_head_2262_);
if (v___x_2264_ == 0)
{
v_x_2260_ = v_tail_2263_;
goto _start;
}
else
{
return v___x_2264_;
}
}
else
{
uint8_t v___x_2261_; 
v___x_2261_ = 0;
return v___x_2261_;
}
}
}
LEAN_EXPORT lean_object* l_List_any___at___00Lean_checkTrustEvalAsAxioms_spec__1___boxed(lean_object* v___x_2266_, lean_object* v_x_2267_){
_start:
{
uint8_t v_res_2268_; lean_object* v_r_2269_; 
v_res_2268_ = l_List_any___at___00Lean_checkTrustEvalAsAxioms_spec__1(v___x_2266_, v_x_2267_);
lean_dec(v_x_2267_);
lean_dec(v___x_2266_);
v_r_2269_ = lean_box(v_res_2268_);
return v_r_2269_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__4___redArg(lean_object* v___x_2270_, lean_object* v___x_2271_, lean_object* v___x_2272_, lean_object* v_as_2273_, size_t v_sz_2274_, size_t v_i_2275_, lean_object* v_b_2276_){
_start:
{
lean_object* v_a_2279_; uint8_t v___x_2283_; 
v___x_2283_ = lean_usize_dec_lt(v_i_2275_, v_sz_2274_);
if (v___x_2283_ == 0)
{
lean_object* v___x_2284_; 
v___x_2284_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2284_, 0, v_b_2276_);
return v___x_2284_;
}
else
{
lean_object* v_a_2285_; lean_object* v___x_2286_; 
v_a_2285_ = lean_array_uget_borrowed(v_as_2273_, v_i_2275_);
v___x_2286_ = l_Lean_nativeComputationAxiomPrefix_x3f(v_a_2285_);
if (lean_obj_tag(v___x_2286_) == 1)
{
lean_object* v_val_2287_; lean_object* v___x_2288_; uint8_t v___x_2289_; 
v_val_2287_ = lean_ctor_get(v___x_2286_, 0);
lean_inc(v_val_2287_);
lean_dec_ref_known(v___x_2286_, 1);
v___x_2288_ = l_Lean_privateToUserName(v_val_2287_);
v___x_2289_ = l_List_any___at___00Lean_checkTrustEvalAsAxioms_spec__1(v___x_2288_, v___x_2270_);
lean_dec(v___x_2288_);
if (v___x_2289_ == 0)
{
v_a_2279_ = v_b_2276_;
goto v___jp_2278_;
}
else
{
lean_object* v___x_2290_; 
v___x_2290_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___x_2271_, v_a_2285_);
if (lean_obj_tag(v___x_2290_) == 1)
{
lean_object* v_val_2291_; lean_object* v___x_2292_; uint8_t v___x_2293_; lean_object* v___x_2294_; lean_object* v___x_2295_; lean_object* v___x_2296_; 
v_val_2291_ = lean_ctor_get(v___x_2290_, 0);
lean_inc(v_val_2291_);
lean_dec_ref_known(v___x_2290_, 1);
v___x_2292_ = lean_unsigned_to_nat(0u);
v___x_2293_ = lean_nat_dec_eq(v___x_2272_, v___x_2292_);
v___x_2294_ = l_Lean_Syntax_getPos_x3f(v_val_2291_, v___x_2293_);
v___x_2295_ = l_Lean_Syntax_getTailPos_x3f(v_val_2291_, v___x_2293_);
v___x_2296_ = l_Array_findIdx_x3f_loop___at___00Lean_checkTrustEvalAsAxioms_spec__3(v___x_2294_, v___x_2272_, v___x_2295_, v_b_2276_, v___x_2292_);
lean_dec(v___x_2295_);
lean_dec(v___x_2294_);
if (lean_obj_tag(v___x_2296_) == 1)
{
lean_object* v_val_2297_; lean_object* v___x_2298_; uint8_t v___x_2299_; 
lean_dec(v_val_2291_);
v_val_2297_ = lean_ctor_get(v___x_2296_, 0);
lean_inc(v_val_2297_);
lean_dec_ref_known(v___x_2296_, 1);
v___x_2298_ = lean_array_get_size(v_b_2276_);
v___x_2299_ = lean_nat_dec_lt(v_val_2297_, v___x_2298_);
if (v___x_2299_ == 0)
{
lean_dec(v_val_2297_);
v_a_2279_ = v_b_2276_;
goto v___jp_2278_;
}
else
{
lean_object* v_v_2300_; lean_object* v_fst_2301_; lean_object* v_snd_2302_; lean_object* v___x_2304_; uint8_t v_isShared_2305_; uint8_t v_isSharedCheck_2313_; 
v_v_2300_ = lean_array_fget(v_b_2276_, v_val_2297_);
v_fst_2301_ = lean_ctor_get(v_v_2300_, 0);
v_snd_2302_ = lean_ctor_get(v_v_2300_, 1);
v_isSharedCheck_2313_ = !lean_is_exclusive(v_v_2300_);
if (v_isSharedCheck_2313_ == 0)
{
v___x_2304_ = v_v_2300_;
v_isShared_2305_ = v_isSharedCheck_2313_;
goto v_resetjp_2303_;
}
else
{
lean_inc(v_snd_2302_);
lean_inc(v_fst_2301_);
lean_dec(v_v_2300_);
v___x_2304_ = lean_box(0);
v_isShared_2305_ = v_isSharedCheck_2313_;
goto v_resetjp_2303_;
}
v_resetjp_2303_:
{
lean_object* v___x_2306_; lean_object* v_xs_x27_2307_; lean_object* v___x_2308_; lean_object* v___x_2310_; 
v___x_2306_ = lean_box(0);
v_xs_x27_2307_ = lean_array_fset(v_b_2276_, v_val_2297_, v___x_2306_);
lean_inc(v_a_2285_);
v___x_2308_ = lean_array_push(v_snd_2302_, v_a_2285_);
if (v_isShared_2305_ == 0)
{
lean_ctor_set(v___x_2304_, 1, v___x_2308_);
v___x_2310_ = v___x_2304_;
goto v_reusejp_2309_;
}
else
{
lean_object* v_reuseFailAlloc_2312_; 
v_reuseFailAlloc_2312_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2312_, 0, v_fst_2301_);
lean_ctor_set(v_reuseFailAlloc_2312_, 1, v___x_2308_);
v___x_2310_ = v_reuseFailAlloc_2312_;
goto v_reusejp_2309_;
}
v_reusejp_2309_:
{
lean_object* v___x_2311_; 
v___x_2311_ = lean_array_fset(v_xs_x27_2307_, v_val_2297_, v___x_2310_);
lean_dec(v_val_2297_);
v_a_2279_ = v___x_2311_;
goto v___jp_2278_;
}
}
}
}
else
{
lean_object* v___x_2314_; lean_object* v___x_2315_; lean_object* v___x_2316_; lean_object* v___x_2317_; lean_object* v___x_2318_; 
lean_dec(v___x_2296_);
v___x_2314_ = lean_unsigned_to_nat(1u);
v___x_2315_ = lean_mk_empty_array_with_capacity(v___x_2314_);
lean_inc(v_a_2285_);
v___x_2316_ = lean_array_push(v___x_2315_, v_a_2285_);
v___x_2317_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2317_, 0, v_val_2291_);
lean_ctor_set(v___x_2317_, 1, v___x_2316_);
v___x_2318_ = lean_array_push(v_b_2276_, v___x_2317_);
v_a_2279_ = v___x_2318_;
goto v___jp_2278_;
}
}
else
{
lean_dec(v___x_2290_);
v_a_2279_ = v_b_2276_;
goto v___jp_2278_;
}
}
}
else
{
lean_dec(v___x_2286_);
v_a_2279_ = v_b_2276_;
goto v___jp_2278_;
}
}
v___jp_2278_:
{
size_t v___x_2280_; size_t v___x_2281_; 
v___x_2280_ = ((size_t)1ULL);
v___x_2281_ = lean_usize_add(v_i_2275_, v___x_2280_);
v_i_2275_ = v___x_2281_;
v_b_2276_ = v_a_2279_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__4___redArg___boxed(lean_object* v___x_2319_, lean_object* v___x_2320_, lean_object* v___x_2321_, lean_object* v_as_2322_, lean_object* v_sz_2323_, lean_object* v_i_2324_, lean_object* v_b_2325_, lean_object* v___y_2326_){
_start:
{
size_t v_sz_boxed_2327_; size_t v_i_boxed_2328_; lean_object* v_res_2329_; 
v_sz_boxed_2327_ = lean_unbox_usize(v_sz_2323_);
lean_dec(v_sz_2323_);
v_i_boxed_2328_ = lean_unbox_usize(v_i_2324_);
lean_dec(v_i_2324_);
v_res_2329_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__4___redArg(v___x_2319_, v___x_2320_, v___x_2321_, v_as_2322_, v_sz_boxed_2327_, v_i_boxed_2328_, v_b_2325_);
lean_dec_ref(v_as_2322_);
lean_dec(v___x_2321_);
lean_dec(v___x_2320_);
lean_dec(v___x_2319_);
return v_res_2329_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_checkTrustEvalAsAxioms_spec__0(lean_object* v_a_2330_, lean_object* v_a_2331_){
_start:
{
if (!lean_is_scalar(v_a_2330_))
{
lean_object* v_head_2333_; lean_object* v_tail_2334_; lean_object* v___x_2336_; uint8_t v_isShared_2337_; uint8_t v_isSharedCheck_2344_; 
v_head_2333_ = lean_ctor_get(v_a_2330_, 0);
v_tail_2334_ = lean_ctor_get(v_a_2330_, 1);
v_isSharedCheck_2344_ = !lean_is_exclusive(v_a_2330_);
if (v_isSharedCheck_2344_ == 0)
{
v___x_2336_ = v_a_2330_;
v_isShared_2337_ = v_isSharedCheck_2344_;
goto v_resetjp_2335_;
}
else
{
lean_inc(v_tail_2334_);
lean_inc(v_head_2333_);
lean_dec(v_a_2330_);
v___x_2336_ = lean_box(0);
v_isShared_2337_ = v_isSharedCheck_2344_;
goto v_resetjp_2335_;
}
v_resetjp_2335_:
{
lean_object* v___x_2338_; lean_object* v___x_2339_; lean_object* v___x_2341_; 
v___x_2338_ = l_Lean_Name_eraseMacroScopes(v_head_2333_);
lean_dec(v_head_2333_);
v___x_2339_ = l_Lean_privateToUserName(v___x_2338_);
if (v_isShared_2337_ == 0)
{
lean_ctor_set(v___x_2336_, 1, v_a_2331_);
lean_ctor_set(v___x_2336_, 0, v___x_2339_);
v___x_2341_ = v___x_2336_;
goto v_reusejp_2340_;
}
else
{
lean_object* v_reuseFailAlloc_2343_; 
v_reuseFailAlloc_2343_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2343_, 0, v___x_2339_);
lean_ctor_set(v_reuseFailAlloc_2343_, 1, v_a_2331_);
v___x_2341_ = v_reuseFailAlloc_2343_;
goto v_reusejp_2340_;
}
v_reusejp_2340_:
{
v_a_2330_ = v_tail_2334_;
v_a_2331_ = v___x_2341_;
goto _start;
}
}
}
else
{
lean_object* v___x_2332_; 
v___x_2332_ = l_List_reverse___redArg(v_a_2331_);
return v___x_2332_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_checkTrustEvalAsAxioms(lean_object* v_decl_2347_, lean_object* v_a_2348_, lean_object* v_a_2349_){
_start:
{
lean_object* v___x_2351_; lean_object* v___x_2352_; uint8_t v___x_2353_; 
v___x_2351_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_2348_);
v___x_2352_ = l_Lean_trustEvalAsAxioms;
v___x_2353_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v___x_2351_, v___x_2352_);
lean_dec_ref(v___x_2351_);
if (v___x_2353_ == 0)
{
lean_object* v___x_2354_; lean_object* v___x_2355_; lean_object* v___x_2356_; uint8_t v___x_2357_; 
lean_inc(v_decl_2347_);
v___x_2354_ = l_Lean_Declaration_getNativeComputationAxioms(v_decl_2347_);
v___x_2355_ = lean_array_get_size(v___x_2354_);
v___x_2356_ = lean_unsigned_to_nat(0u);
v___x_2357_ = lean_nat_dec_eq(v___x_2355_, v___x_2356_);
if (v___x_2357_ == 0)
{
lean_object* v___x_2358_; lean_object* v___x_2359_; lean_object* v_env_2360_; lean_object* v___x_2361_; lean_object* v_asyncMode_2362_; lean_object* v___x_2363_; lean_object* v___x_2364_; lean_object* v___x_2365_; lean_object* v___x_2366_; lean_object* v___x_2367_; lean_object* v___x_2368_; size_t v_sz_2369_; size_t v___x_2370_; lean_object* v___x_2371_; 
v___x_2358_ = lean_box(1);
v___x_2359_ = lean_st_ref_get(v_a_2349_);
v_env_2360_ = lean_ctor_get(v___x_2359_, 0);
lean_inc_ref(v_env_2360_);
lean_dec(v___x_2359_);
v___x_2361_ = l_Lean_nativeComputationRefExt;
v_asyncMode_2362_ = lean_ctor_get(v___x_2361_, 2);
v___x_2363_ = lean_box(0);
v___x_2364_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_2358_, v___x_2361_, v_env_2360_, v_asyncMode_2362_, v___x_2363_, v___x_2357_);
lean_dec_ref(v_env_2360_);
v___x_2365_ = l_Lean_Declaration_getNames(v_decl_2347_);
v___x_2366_ = lean_box(0);
v___x_2367_ = l_List_mapTR_loop___at___00Lean_checkTrustEvalAsAxioms_spec__0(v___x_2365_, v___x_2366_);
v___x_2368_ = ((lean_object*)(l_Lean_checkTrustEvalAsAxioms___closed__0));
v_sz_2369_ = lean_array_size(v___x_2354_);
v___x_2370_ = ((size_t)0ULL);
v___x_2371_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__4___redArg(v___x_2367_, v___x_2364_, v___x_2355_, v___x_2354_, v_sz_2369_, v___x_2370_, v___x_2368_);
lean_dec_ref(v___x_2354_);
lean_dec(v___x_2364_);
lean_dec(v___x_2367_);
if (lean_ptr_tag(v___x_2371_) == 0)
{
lean_object* v_a_2372_; lean_object* v___x_2373_; size_t v_sz_2374_; lean_object* v___x_2375_; 
v_a_2372_ = lean_ctor_get(v___x_2371_, 0);
lean_inc(v_a_2372_);
lean_dec_ref_known(v___x_2371_, 1);
v___x_2373_ = lean_box(0);
v_sz_2374_ = lean_array_size(v_a_2372_);
v___x_2375_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7(v___x_2355_, v_a_2372_, v_sz_2374_, v___x_2370_, v___x_2373_, v_a_2348_, v_a_2349_);
lean_dec(v_a_2372_);
if (lean_ptr_tag(v___x_2375_) == 0)
{
lean_object* v___x_2377_; uint8_t v_isShared_2378_; uint8_t v_isSharedCheck_2382_; 
v_isSharedCheck_2382_ = !lean_is_exclusive(v___x_2375_);
if (v_isSharedCheck_2382_ == 0)
{
lean_object* v_unused_2383_; 
v_unused_2383_ = lean_ctor_get(v___x_2375_, 0);
lean_dec(v_unused_2383_);
v___x_2377_ = v___x_2375_;
v_isShared_2378_ = v_isSharedCheck_2382_;
goto v_resetjp_2376_;
}
else
{
lean_dec(v___x_2375_);
v___x_2377_ = lean_box(0);
v_isShared_2378_ = v_isSharedCheck_2382_;
goto v_resetjp_2376_;
}
v_resetjp_2376_:
{
lean_object* v___x_2380_; 
if (v_isShared_2378_ == 0)
{
lean_ctor_set(v___x_2377_, 0, v___x_2373_);
v___x_2380_ = v___x_2377_;
goto v_reusejp_2379_;
}
else
{
lean_object* v_reuseFailAlloc_2381_; 
v_reuseFailAlloc_2381_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2381_, 0, v___x_2373_);
v___x_2380_ = v_reuseFailAlloc_2381_;
goto v_reusejp_2379_;
}
v_reusejp_2379_:
{
return v___x_2380_;
}
}
}
else
{
return v___x_2375_;
}
}
else
{
lean_object* v_a_2384_; lean_object* v___x_2386_; uint8_t v_isShared_2387_; uint8_t v_isSharedCheck_2391_; 
v_a_2384_ = lean_ctor_get(v___x_2371_, 0);
v_isSharedCheck_2391_ = !lean_is_exclusive(v___x_2371_);
if (v_isSharedCheck_2391_ == 0)
{
v___x_2386_ = v___x_2371_;
v_isShared_2387_ = v_isSharedCheck_2391_;
goto v_resetjp_2385_;
}
else
{
lean_inc(v_a_2384_);
lean_dec(v___x_2371_);
v___x_2386_ = lean_box(0);
v_isShared_2387_ = v_isSharedCheck_2391_;
goto v_resetjp_2385_;
}
v_resetjp_2385_:
{
lean_object* v___x_2389_; 
if (v_isShared_2387_ == 0)
{
v___x_2389_ = v___x_2386_;
goto v_reusejp_2388_;
}
else
{
lean_object* v_reuseFailAlloc_2390_; 
v_reuseFailAlloc_2390_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2390_, 0, v_a_2384_);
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
else
{
lean_object* v___x_2392_; lean_object* v___x_2393_; 
lean_dec_ref(v___x_2354_);
lean_dec(v_decl_2347_);
v___x_2392_ = lean_box(0);
v___x_2393_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2393_, 0, v___x_2392_);
return v___x_2393_;
}
}
else
{
lean_object* v___x_2394_; lean_object* v___x_2395_; 
lean_dec(v_decl_2347_);
v___x_2394_ = lean_box(0);
v___x_2395_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2395_, 0, v___x_2394_);
return v___x_2395_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_checkTrustEvalAsAxioms___boxed(lean_object* v_decl_2396_, lean_object* v_a_2397_, lean_object* v_a_2398_, lean_object* v_a_2399_){
_start:
{
lean_object* v_res_2400_; 
v_res_2400_ = l_Lean_checkTrustEvalAsAxioms(v_decl_2396_, v_a_2397_, v_a_2398_);
lean_dec(v_a_2398_);
lean_dec_ref(v_a_2397_);
return v_res_2400_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__4(lean_object* v___x_2401_, lean_object* v___x_2402_, lean_object* v___x_2403_, lean_object* v_as_2404_, size_t v_sz_2405_, size_t v_i_2406_, lean_object* v_b_2407_, lean_object* v___y_2408_, lean_object* v___y_2409_){
_start:
{
lean_object* v___x_2411_; 
v___x_2411_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__4___redArg(v___x_2401_, v___x_2402_, v___x_2403_, v_as_2404_, v_sz_2405_, v_i_2406_, v_b_2407_);
return v___x_2411_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__4___boxed(lean_object* v___x_2412_, lean_object* v___x_2413_, lean_object* v___x_2414_, lean_object* v_as_2415_, lean_object* v_sz_2416_, lean_object* v_i_2417_, lean_object* v_b_2418_, lean_object* v___y_2419_, lean_object* v___y_2420_, lean_object* v___y_2421_){
_start:
{
size_t v_sz_boxed_2422_; size_t v_i_boxed_2423_; lean_object* v_res_2424_; 
v_sz_boxed_2422_ = lean_unbox_usize(v_sz_2416_);
lean_dec(v_sz_2416_);
v_i_boxed_2423_ = lean_unbox_usize(v_i_2417_);
lean_dec(v_i_2417_);
v_res_2424_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__4(v___x_2412_, v___x_2413_, v___x_2414_, v_as_2415_, v_sz_boxed_2422_, v_i_boxed_2423_, v_b_2418_, v___y_2419_, v___y_2420_);
lean_dec(v___y_2420_);
lean_dec_ref(v___y_2419_);
lean_dec_ref(v_as_2415_);
lean_dec(v___x_2414_);
lean_dec(v___x_2413_);
lean_dec(v___x_2412_);
return v_res_2424_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_2474_; uint8_t v___x_2475_; lean_object* v___x_2476_; lean_object* v___x_2477_; 
v___x_2474_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_initFn___closed__1_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2_));
v___x_2475_ = 0;
v___x_2476_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_initFn___closed__20_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2_));
v___x_2477_ = l_Lean_registerTraceClass(v___x_2474_, v___x_2475_, v___x_2476_);
return v___x_2477_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2____boxed(lean_object* v_a_2478_){
_start:
{
lean_object* v_res_2479_; 
v_res_2479_ = l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2_();
return v_res_2479_;
}
}
LEAN_EXPORT lean_object* l_Lean_recordOriginalConstKind(lean_object* v_env_2480_, lean_object* v_declName_2481_, uint8_t v_kind_2482_){
_start:
{
lean_object* v___x_2483_; uint8_t v___x_2484_; lean_object* v___x_2485_; lean_object* v___x_2486_; 
v___x_2483_ = l___private_Lean_OriginalConstKind_0__Lean_privateConstKindsExt;
v___x_2484_ = 0;
v___x_2485_ = lean_box(v_kind_2482_);
v___x_2486_ = l_Lean_MapDeclarationExtension_insert___redArg(v___x_2483_, v_env_2480_, v_declName_2481_, v___x_2485_, v___x_2484_);
return v___x_2486_;
}
}
LEAN_EXPORT lean_object* l_Lean_recordOriginalConstKind___boxed(lean_object* v_env_2487_, lean_object* v_declName_2488_, lean_object* v_kind_2489_){
_start:
{
uint8_t v_kind_boxed_2490_; lean_object* v_res_2491_; 
v_kind_boxed_2490_ = lean_unbox(v_kind_2489_);
v_res_2491_ = l_Lean_recordOriginalConstKind(v_env_2487_, v_declName_2488_, v_kind_boxed_2490_);
return v_res_2491_;
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(lean_object* v_env_2492_, lean_object* v___y_2493_){
_start:
{
lean_object* v___x_2495_; lean_object* v_nextMacroScope_2496_; lean_object* v_ngen_2497_; lean_object* v_auxDeclNGen_2498_; lean_object* v_traceState_2499_; lean_object* v_recordedDeps_2500_; lean_object* v_messages_2501_; lean_object* v_infoState_2502_; lean_object* v_snapshotTasks_2503_; lean_object* v___x_2505_; uint8_t v_isShared_2506_; uint8_t v_isSharedCheck_2514_; 
v___x_2495_ = lean_st_ref_take(v___y_2493_);
v_nextMacroScope_2496_ = lean_ctor_get(v___x_2495_, 1);
v_ngen_2497_ = lean_ctor_get(v___x_2495_, 2);
v_auxDeclNGen_2498_ = lean_ctor_get(v___x_2495_, 3);
v_traceState_2499_ = lean_ctor_get(v___x_2495_, 4);
v_recordedDeps_2500_ = lean_ctor_get(v___x_2495_, 6);
v_messages_2501_ = lean_ctor_get(v___x_2495_, 7);
v_infoState_2502_ = lean_ctor_get(v___x_2495_, 8);
v_snapshotTasks_2503_ = lean_ctor_get(v___x_2495_, 9);
v_isSharedCheck_2514_ = !lean_is_exclusive(v___x_2495_);
if (v_isSharedCheck_2514_ == 0)
{
lean_object* v_unused_2515_; lean_object* v_unused_2516_; 
v_unused_2515_ = lean_ctor_get(v___x_2495_, 5);
lean_dec(v_unused_2515_);
v_unused_2516_ = lean_ctor_get(v___x_2495_, 0);
lean_dec(v_unused_2516_);
v___x_2505_ = v___x_2495_;
v_isShared_2506_ = v_isSharedCheck_2514_;
goto v_resetjp_2504_;
}
else
{
lean_inc(v_snapshotTasks_2503_);
lean_inc(v_infoState_2502_);
lean_inc(v_messages_2501_);
lean_inc(v_recordedDeps_2500_);
lean_inc(v_traceState_2499_);
lean_inc(v_auxDeclNGen_2498_);
lean_inc(v_ngen_2497_);
lean_inc(v_nextMacroScope_2496_);
lean_dec(v___x_2495_);
v___x_2505_ = lean_box(0);
v_isShared_2506_ = v_isSharedCheck_2514_;
goto v_resetjp_2504_;
}
v_resetjp_2504_:
{
lean_object* v___x_2507_; lean_object* v___x_2508_; lean_object* v___x_2510_; 
v___x_2507_ = lean_box(0);
v___x_2508_ = lean_obj_once(&l_Lean_snapshotEnvLinterOptions___closed__2, &l_Lean_snapshotEnvLinterOptions___closed__2_once, _init_l_Lean_snapshotEnvLinterOptions___closed__2);
if (v_isShared_2506_ == 0)
{
lean_ctor_set(v___x_2505_, 5, v___x_2508_);
lean_ctor_set(v___x_2505_, 0, v_env_2492_);
v___x_2510_ = v___x_2505_;
goto v_reusejp_2509_;
}
else
{
lean_object* v_reuseFailAlloc_2513_; 
v_reuseFailAlloc_2513_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2513_, 0, v_env_2492_);
lean_ctor_set(v_reuseFailAlloc_2513_, 1, v_nextMacroScope_2496_);
lean_ctor_set(v_reuseFailAlloc_2513_, 2, v_ngen_2497_);
lean_ctor_set(v_reuseFailAlloc_2513_, 3, v_auxDeclNGen_2498_);
lean_ctor_set(v_reuseFailAlloc_2513_, 4, v_traceState_2499_);
lean_ctor_set(v_reuseFailAlloc_2513_, 5, v___x_2508_);
lean_ctor_set(v_reuseFailAlloc_2513_, 6, v_recordedDeps_2500_);
lean_ctor_set(v_reuseFailAlloc_2513_, 7, v_messages_2501_);
lean_ctor_set(v_reuseFailAlloc_2513_, 8, v_infoState_2502_);
lean_ctor_set(v_reuseFailAlloc_2513_, 9, v_snapshotTasks_2503_);
v___x_2510_ = v_reuseFailAlloc_2513_;
goto v_reusejp_2509_;
}
v_reusejp_2509_:
{
lean_object* v___x_2511_; lean_object* v___x_2512_; 
v___x_2511_ = lean_st_ref_put(v___y_2493_, v___x_2510_);
v___x_2512_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2512_, 0, v___x_2507_);
return v___x_2512_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg___boxed(lean_object* v_env_2517_, lean_object* v___y_2518_, lean_object* v___y_2519_){
_start:
{
lean_object* v_res_2520_; 
v_res_2520_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v_env_2517_, v___y_2518_);
lean_dec(v___y_2518_);
return v_res_2520_;
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1(lean_object* v_env_2521_, lean_object* v___y_2522_, lean_object* v___y_2523_){
_start:
{
lean_object* v___x_2525_; 
v___x_2525_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v_env_2521_, v___y_2523_);
return v___x_2525_;
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___boxed(lean_object* v_env_2526_, lean_object* v___y_2527_, lean_object* v___y_2528_, lean_object* v___y_2529_){
_start:
{
lean_object* v_res_2530_; 
v_res_2530_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1(v_env_2526_, v___y_2527_, v___y_2528_);
lean_dec(v___y_2528_);
lean_dec_ref(v___y_2527_);
return v_res_2530_;
}
}
static lean_object* _init_l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_2531_; lean_object* v___x_2532_; lean_object* v___x_2533_; 
v___x_2531_ = lean_box(0);
v___x_2532_ = l_Lean_interruptExceptionId;
v___x_2533_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2533_, 0, v___x_2532_);
lean_ctor_set(v___x_2533_, 1, v___x_2531_);
return v___x_2533_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3___redArg(){
_start:
{
lean_object* v___x_2535_; lean_object* v___x_2536_; 
v___x_2535_ = lean_obj_once(&l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3___redArg___closed__0, &l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3___redArg___closed__0_once, _init_l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3___redArg___closed__0);
v___x_2536_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2536_, 0, v___x_2535_);
return v___x_2536_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3___redArg___boxed(lean_object* v___y_2537_){
_start:
{
lean_object* v_res_2538_; 
v_res_2538_ = l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3___redArg();
return v_res_2538_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__2___redArg(lean_object* v_msg_2539_, lean_object* v___y_2540_, lean_object* v___y_2541_){
_start:
{
lean_object* v_ref_2543_; lean_object* v___x_2544_; lean_object* v_a_2545_; lean_object* v___x_2547_; uint8_t v_isShared_2548_; uint8_t v_isSharedCheck_2553_; 
v_ref_2543_ = lean_ctor_get(v___y_2540_, 2);
v___x_2544_ = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15(v_msg_2539_, v___y_2540_, v___y_2541_);
v_a_2545_ = lean_ctor_get(v___x_2544_, 0);
v_isSharedCheck_2553_ = !lean_is_exclusive(v___x_2544_);
if (v_isSharedCheck_2553_ == 0)
{
v___x_2547_ = v___x_2544_;
v_isShared_2548_ = v_isSharedCheck_2553_;
goto v_resetjp_2546_;
}
else
{
lean_inc(v_a_2545_);
lean_dec(v___x_2544_);
v___x_2547_ = lean_box(0);
v_isShared_2548_ = v_isSharedCheck_2553_;
goto v_resetjp_2546_;
}
v_resetjp_2546_:
{
lean_object* v___x_2549_; lean_object* v___x_2551_; 
lean_inc(v_ref_2543_);
v___x_2549_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2549_, 0, v_ref_2543_);
lean_ctor_set(v___x_2549_, 1, v_a_2545_);
if (v_isShared_2548_ == 0)
{
lean_ctor_set_tag(v___x_2547_, 1);
lean_ctor_set(v___x_2547_, 0, v___x_2549_);
v___x_2551_ = v___x_2547_;
goto v_reusejp_2550_;
}
else
{
lean_object* v_reuseFailAlloc_2552_; 
v_reuseFailAlloc_2552_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2552_, 0, v___x_2549_);
v___x_2551_ = v_reuseFailAlloc_2552_;
goto v_reusejp_2550_;
}
v_reusejp_2550_:
{
return v___x_2551_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_msg_2554_, lean_object* v___y_2555_, lean_object* v___y_2556_, lean_object* v___y_2557_){
_start:
{
lean_object* v_res_2558_; 
v_res_2558_ = l_Lean_throwError___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__2___redArg(v_msg_2554_, v___y_2555_, v___y_2556_);
lean_dec(v___y_2556_);
lean_dec_ref(v___y_2555_);
return v_res_2558_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0___redArg(lean_object* v_ex_2559_, lean_object* v___y_2560_, lean_object* v___y_2561_){
_start:
{
lean_object* v___y_2564_; lean_object* v___y_2565_; 
if (lean_obj_tag(v_ex_2559_) == 16)
{
lean_object* v___x_2569_; lean_object* v_a_2570_; lean_object* v___x_2572_; uint8_t v_isShared_2573_; uint8_t v_isSharedCheck_2577_; 
v___x_2569_ = l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3___redArg();
v_a_2570_ = lean_ctor_get(v___x_2569_, 0);
v_isSharedCheck_2577_ = !lean_is_exclusive(v___x_2569_);
if (v_isSharedCheck_2577_ == 0)
{
v___x_2572_ = v___x_2569_;
v_isShared_2573_ = v_isSharedCheck_2577_;
goto v_resetjp_2571_;
}
else
{
lean_inc(v_a_2570_);
lean_dec(v___x_2569_);
v___x_2572_ = lean_box(0);
v_isShared_2573_ = v_isSharedCheck_2577_;
goto v_resetjp_2571_;
}
v_resetjp_2571_:
{
lean_object* v___x_2575_; 
if (v_isShared_2573_ == 0)
{
v___x_2575_ = v___x_2572_;
goto v_reusejp_2574_;
}
else
{
lean_object* v_reuseFailAlloc_2576_; 
v_reuseFailAlloc_2576_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2576_, 0, v_a_2570_);
v___x_2575_ = v_reuseFailAlloc_2576_;
goto v_reusejp_2574_;
}
v_reusejp_2574_:
{
return v___x_2575_;
}
}
}
else
{
v___y_2564_ = v___y_2560_;
v___y_2565_ = v___y_2561_;
goto v___jp_2563_;
}
v___jp_2563_:
{
lean_object* v___x_2566_; lean_object* v___x_2567_; lean_object* v___x_2568_; 
v___x_2566_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_2564_);
v___x_2567_ = l_Lean_Kernel_Exception_toMessageData(v_ex_2559_, v___x_2566_);
v___x_2568_ = l_Lean_throwError___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__2___redArg(v___x_2567_, v___y_2564_, v___y_2565_);
return v___x_2568_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0___redArg___boxed(lean_object* v_ex_2578_, lean_object* v___y_2579_, lean_object* v___y_2580_, lean_object* v___y_2581_){
_start:
{
lean_object* v_res_2582_; 
v_res_2582_ = l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0___redArg(v_ex_2578_, v___y_2579_, v___y_2580_);
lean_dec(v___y_2580_);
lean_dec_ref(v___y_2579_);
return v_res_2582_;
}
}
LEAN_EXPORT lean_object* l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___redArg(lean_object* v_x_2583_, lean_object* v___y_2584_, lean_object* v___y_2585_){
_start:
{
if (lean_ptr_tag(v_x_2583_) == 0)
{
lean_object* v_a_2587_; lean_object* v___x_2588_; 
v_a_2587_ = lean_ctor_get(v_x_2583_, 0);
lean_inc(v_a_2587_);
lean_dec_ref_known(v_x_2583_, 1);
v___x_2588_ = l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0___redArg(v_a_2587_, v___y_2584_, v___y_2585_);
return v___x_2588_;
}
else
{
lean_object* v_a_2589_; lean_object* v___x_2591_; uint8_t v_isShared_2592_; uint8_t v_isSharedCheck_2596_; 
v_a_2589_ = lean_ctor_get(v_x_2583_, 0);
v_isSharedCheck_2596_ = !lean_is_exclusive(v_x_2583_);
if (v_isSharedCheck_2596_ == 0)
{
v___x_2591_ = v_x_2583_;
v_isShared_2592_ = v_isSharedCheck_2596_;
goto v_resetjp_2590_;
}
else
{
lean_inc(v_a_2589_);
lean_dec(v_x_2583_);
v___x_2591_ = lean_box(0);
v_isShared_2592_ = v_isSharedCheck_2596_;
goto v_resetjp_2590_;
}
v_resetjp_2590_:
{
lean_object* v___x_2594_; 
if (v_isShared_2592_ == 0)
{
lean_ctor_set_tag(v___x_2591_, 0);
v___x_2594_ = v___x_2591_;
goto v_reusejp_2593_;
}
else
{
lean_object* v_reuseFailAlloc_2595_; 
v_reuseFailAlloc_2595_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2595_, 0, v_a_2589_);
v___x_2594_ = v_reuseFailAlloc_2595_;
goto v_reusejp_2593_;
}
v_reusejp_2593_:
{
return v___x_2594_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___redArg___boxed(lean_object* v_x_2597_, lean_object* v___y_2598_, lean_object* v___y_2599_, lean_object* v___y_2600_){
_start:
{
lean_object* v_res_2601_; 
v_res_2601_ = l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___redArg(v_x_2597_, v___y_2598_, v___y_2599_);
lean_dec(v___y_2599_);
lean_dec_ref(v___y_2598_);
return v_res_2601_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__3(void){
_start:
{
lean_object* v___x_2608_; lean_object* v___x_2609_; 
v___x_2608_ = lean_unsigned_to_nat(1u);
v___x_2609_ = l_Lean_Level_ofNat(v___x_2608_);
return v___x_2609_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__4(void){
_start:
{
lean_object* v___x_2610_; lean_object* v___x_2611_; lean_object* v___x_2612_; 
v___x_2610_ = lean_box(0);
v___x_2611_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__3, &l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__3_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__3);
v___x_2612_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2612_, 0, v___x_2611_);
lean_ctor_set(v___x_2612_, 1, v___x_2610_);
return v___x_2612_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__5(void){
_start:
{
lean_object* v___x_2613_; lean_object* v___x_2614_; lean_object* v___x_2615_; 
v___x_2613_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__4, &l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__4_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__4);
v___x_2614_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__2));
v___x_2615_ = l_Lean_mkConst(v___x_2614_, v___x_2613_);
return v___x_2615_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__6(void){
_start:
{
lean_object* v___x_2616_; lean_object* v___x_2617_; 
v___x_2616_ = lean_unsigned_to_nat(0u);
v___x_2617_ = l_Lean_Level_ofNat(v___x_2616_);
return v___x_2617_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__7(void){
_start:
{
lean_object* v___x_2618_; lean_object* v___x_2619_; 
v___x_2618_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__6, &l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__6_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__6);
v___x_2619_ = l_Lean_mkSort(v___x_2618_);
return v___x_2619_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__11(void){
_start:
{
lean_object* v___x_2625_; lean_object* v___x_2626_; lean_object* v___x_2627_; 
v___x_2625_ = lean_box(0);
v___x_2626_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__10));
v___x_2627_ = l_Lean_mkConst(v___x_2626_, v___x_2625_);
return v___x_2627_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__12(void){
_start:
{
lean_object* v___x_2628_; lean_object* v___x_2629_; lean_object* v___x_2630_; lean_object* v___x_2631_; 
v___x_2628_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__11, &l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__11_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__11);
v___x_2629_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__7, &l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__7_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__7);
v___x_2630_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__5, &l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__5_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__5);
v___x_2631_ = l_Lean_mkAppB(v___x_2630_, v___x_2629_, v___x_2628_);
return v___x_2631_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg(lean_object* v_as_x27_2637_, lean_object* v_b_2638_, lean_object* v___y_2639_, lean_object* v___y_2640_){
_start:
{
if (!lean_is_scalar(v_as_x27_2637_))
{
lean_object* v_head_2643_; lean_object* v_tail_2644_; lean_object* v___x_2645_; lean_object* v_a_2647_; lean_object* v___x_2653_; lean_object* v___x_2654_; lean_object* v___x_2655_; uint8_t v___x_2656_; lean_object* v___x_2657_; lean_object* v___x_2658_; lean_object* v___x_2659_; lean_object* v_toCold_2660_; lean_object* v_env_2661_; lean_object* v_cancelTk_x3f_2662_; lean_object* v___x_2663_; lean_object* v___x_2664_; lean_object* v___x_2665_; 
lean_dec_ref(v_b_2638_);
v_head_2643_ = lean_ctor_get(v_as_x27_2637_, 0);
v_tail_2644_ = lean_ctor_get(v_as_x27_2637_, 1);
v___x_2645_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__0));
v___x_2653_ = lean_box(0);
v___x_2654_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__12, &l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__12_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__12);
lean_inc(v_head_2643_);
v___x_2655_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2655_, 0, v_head_2643_);
lean_ctor_set(v___x_2655_, 1, v___x_2653_);
lean_ctor_set(v___x_2655_, 2, v___x_2654_);
v___x_2656_ = 0;
v___x_2657_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2657_, 0, v___x_2655_);
lean_ctor_set_uint8(v___x_2657_, sizeof(void*)*1, v___x_2656_);
v___x_2658_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2658_, 0, v___x_2657_);
v___x_2659_ = lean_st_ref_get(v___y_2640_);
v_toCold_2660_ = lean_ctor_get(v___y_2639_, 0);
v_env_2661_ = lean_ctor_get(v___x_2659_, 0);
lean_inc_ref(v_env_2661_);
lean_dec(v___x_2659_);
v_cancelTk_x3f_2662_ = lean_ctor_get(v_toCold_2660_, 10);
v___x_2663_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_2639_);
v___x_2664_ = l___private_Lean_AddDecl_0__Lean_Environment_addDeclAux(v_env_2661_, v___x_2663_, v___x_2658_, v_cancelTk_x3f_2662_);
lean_dec_ref_known(v___x_2658_, 1);
lean_dec_ref(v___x_2663_);
v___x_2665_ = l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___redArg(v___x_2664_, v___y_2639_, v___y_2640_);
if (lean_ptr_tag(v___x_2665_) == 0)
{
lean_object* v_a_2666_; lean_object* v___x_2667_; lean_object* v___x_2669_; uint8_t v_isShared_2670_; uint8_t v_isSharedCheck_2675_; 
v_a_2666_ = lean_ctor_get(v___x_2665_, 0);
lean_inc(v_a_2666_);
lean_dec_ref_known(v___x_2665_, 1);
v___x_2667_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v_a_2666_, v___y_2640_);
v_isSharedCheck_2675_ = !lean_is_exclusive(v___x_2667_);
if (v_isSharedCheck_2675_ == 0)
{
lean_object* v_unused_2676_; 
v_unused_2676_ = lean_ctor_get(v___x_2667_, 0);
lean_dec(v_unused_2676_);
v___x_2669_ = v___x_2667_;
v_isShared_2670_ = v_isSharedCheck_2675_;
goto v_resetjp_2668_;
}
else
{
lean_dec(v___x_2667_);
v___x_2669_ = lean_box(0);
v_isShared_2670_ = v_isSharedCheck_2675_;
goto v_resetjp_2668_;
}
v_resetjp_2668_:
{
lean_object* v___x_2671_; lean_object* v___x_2673_; 
v___x_2671_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__14));
if (v_isShared_2670_ == 0)
{
lean_ctor_set(v___x_2669_, 0, v___x_2671_);
v___x_2673_ = v___x_2669_;
goto v_reusejp_2672_;
}
else
{
lean_object* v_reuseFailAlloc_2674_; 
v_reuseFailAlloc_2674_ = lean_alloc_ctor(0, 1, 0);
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
lean_object* v_a_2677_; 
v_a_2677_ = lean_ctor_get(v___x_2665_, 0);
lean_inc(v_a_2677_);
lean_dec_ref_known(v___x_2665_, 1);
v_a_2647_ = v_a_2677_;
goto v___jp_2646_;
}
v___jp_2646_:
{
uint8_t v___x_2648_; 
v___x_2648_ = l_Lean_Exception_isInterrupt(v_a_2647_);
if (v___x_2648_ == 0)
{
uint8_t v___x_2649_; 
lean_inc_ref(v_a_2647_);
v___x_2649_ = l_Lean_Exception_isRuntime(v_a_2647_);
if (v___x_2649_ == 0)
{
lean_dec_ref(v_a_2647_);
v_as_x27_2637_ = v_tail_2644_;
v_b_2638_ = v___x_2645_;
goto _start;
}
else
{
lean_object* v___x_2651_; 
v___x_2651_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2651_, 0, v_a_2647_);
return v___x_2651_;
}
}
else
{
lean_object* v___x_2652_; 
v___x_2652_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2652_, 0, v_a_2647_);
return v___x_2652_;
}
}
}
else
{
lean_object* v___x_2642_; 
v___x_2642_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2642_, 0, v_b_2638_);
return v___x_2642_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___boxed(lean_object* v_as_x27_2678_, lean_object* v_b_2679_, lean_object* v___y_2680_, lean_object* v___y_2681_, lean_object* v___y_2682_){
_start:
{
lean_object* v_res_2683_; 
v_res_2683_ = l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg(v_as_x27_2678_, v_b_2679_, v___y_2680_, v___y_2681_);
lean_dec(v___y_2681_);
lean_dec_ref(v___y_2680_);
lean_dec(v_as_x27_2678_);
return v_res_2683_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom(lean_object* v_decl_2684_, lean_object* v_a_2685_, lean_object* v_a_2686_){
_start:
{
lean_object* v___y_2689_; lean_object* v___y_2690_; lean_object* v_a_2717_; lean_object* v_a_2723_; 
switch(lean_obj_tag(v_decl_2684_))
{
case 1:
{
lean_object* v_val_2728_; lean_object* v_toConstantVal_2729_; uint8_t v___x_2730_; lean_object* v___x_2731_; lean_object* v_fallbackDecl_2732_; lean_object* v___x_2733_; lean_object* v_toCold_2734_; lean_object* v_env_2735_; lean_object* v_cancelTk_x3f_2736_; lean_object* v___x_2737_; lean_object* v___x_2738_; lean_object* v___x_2739_; 
v_val_2728_ = lean_ctor_get(v_decl_2684_, 0);
v_toConstantVal_2729_ = lean_ctor_get(v_val_2728_, 0);
v___x_2730_ = 0;
lean_inc_ref(v_toConstantVal_2729_);
v___x_2731_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2731_, 0, v_toConstantVal_2729_);
lean_ctor_set_uint8(v___x_2731_, sizeof(void*)*1, v___x_2730_);
v_fallbackDecl_2732_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_fallbackDecl_2732_, 0, v___x_2731_);
v___x_2733_ = lean_st_ref_get(v_a_2686_);
v_toCold_2734_ = lean_ctor_get(v_a_2685_, 0);
v_env_2735_ = lean_ctor_get(v___x_2733_, 0);
lean_inc_ref(v_env_2735_);
lean_dec(v___x_2733_);
v_cancelTk_x3f_2736_ = lean_ctor_get(v_toCold_2734_, 10);
v___x_2737_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_2685_);
v___x_2738_ = l___private_Lean_AddDecl_0__Lean_Environment_addDeclAux(v_env_2735_, v___x_2737_, v_fallbackDecl_2732_, v_cancelTk_x3f_2736_);
lean_dec_ref_known(v_fallbackDecl_2732_, 1);
lean_dec_ref(v___x_2737_);
v___x_2739_ = l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___redArg(v___x_2738_, v_a_2685_, v_a_2686_);
if (lean_ptr_tag(v___x_2739_) == 0)
{
lean_object* v_a_2740_; lean_object* v___x_2741_; lean_object* v___x_2743_; uint8_t v_isShared_2744_; uint8_t v_isSharedCheck_2749_; 
lean_dec_ref_known(v_decl_2684_, 1);
v_a_2740_ = lean_ctor_get(v___x_2739_, 0);
lean_inc(v_a_2740_);
lean_dec_ref_known(v___x_2739_, 1);
v___x_2741_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v_a_2740_, v_a_2686_);
v_isSharedCheck_2749_ = !lean_is_exclusive(v___x_2741_);
if (v_isSharedCheck_2749_ == 0)
{
lean_object* v_unused_2750_; 
v_unused_2750_ = lean_ctor_get(v___x_2741_, 0);
lean_dec(v_unused_2750_);
v___x_2743_ = v___x_2741_;
v_isShared_2744_ = v_isSharedCheck_2749_;
goto v_resetjp_2742_;
}
else
{
lean_dec(v___x_2741_);
v___x_2743_ = lean_box(0);
v_isShared_2744_ = v_isSharedCheck_2749_;
goto v_resetjp_2742_;
}
v_resetjp_2742_:
{
lean_object* v___x_2745_; lean_object* v___x_2747_; 
v___x_2745_ = lean_box(0);
if (v_isShared_2744_ == 0)
{
lean_ctor_set(v___x_2743_, 0, v___x_2745_);
v___x_2747_ = v___x_2743_;
goto v_reusejp_2746_;
}
else
{
lean_object* v_reuseFailAlloc_2748_; 
v_reuseFailAlloc_2748_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2748_, 0, v___x_2745_);
v___x_2747_ = v_reuseFailAlloc_2748_;
goto v_reusejp_2746_;
}
v_reusejp_2746_:
{
return v___x_2747_;
}
}
}
else
{
lean_object* v_a_2751_; 
v_a_2751_ = lean_ctor_get(v___x_2739_, 0);
lean_inc(v_a_2751_);
lean_dec_ref_known(v___x_2739_, 1);
v_a_2717_ = v_a_2751_;
goto v___jp_2716_;
}
}
case 2:
{
lean_object* v_val_2752_; lean_object* v_toConstantVal_2753_; uint8_t v___x_2754_; lean_object* v___x_2755_; lean_object* v_fallbackDecl_2756_; lean_object* v___x_2757_; lean_object* v_toCold_2758_; lean_object* v_env_2759_; lean_object* v_cancelTk_x3f_2760_; lean_object* v___x_2761_; lean_object* v___x_2762_; lean_object* v___x_2763_; 
v_val_2752_ = lean_ctor_get(v_decl_2684_, 0);
v_toConstantVal_2753_ = lean_ctor_get(v_val_2752_, 0);
v___x_2754_ = 0;
lean_inc_ref(v_toConstantVal_2753_);
v___x_2755_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2755_, 0, v_toConstantVal_2753_);
lean_ctor_set_uint8(v___x_2755_, sizeof(void*)*1, v___x_2754_);
v_fallbackDecl_2756_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_fallbackDecl_2756_, 0, v___x_2755_);
v___x_2757_ = lean_st_ref_get(v_a_2686_);
v_toCold_2758_ = lean_ctor_get(v_a_2685_, 0);
v_env_2759_ = lean_ctor_get(v___x_2757_, 0);
lean_inc_ref(v_env_2759_);
lean_dec(v___x_2757_);
v_cancelTk_x3f_2760_ = lean_ctor_get(v_toCold_2758_, 10);
v___x_2761_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_2685_);
v___x_2762_ = l___private_Lean_AddDecl_0__Lean_Environment_addDeclAux(v_env_2759_, v___x_2761_, v_fallbackDecl_2756_, v_cancelTk_x3f_2760_);
lean_dec_ref_known(v_fallbackDecl_2756_, 1);
lean_dec_ref(v___x_2761_);
v___x_2763_ = l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___redArg(v___x_2762_, v_a_2685_, v_a_2686_);
if (lean_ptr_tag(v___x_2763_) == 0)
{
lean_object* v_a_2764_; lean_object* v___x_2765_; lean_object* v___x_2767_; uint8_t v_isShared_2768_; uint8_t v_isSharedCheck_2773_; 
lean_dec_ref_known(v_decl_2684_, 1);
v_a_2764_ = lean_ctor_get(v___x_2763_, 0);
lean_inc(v_a_2764_);
lean_dec_ref_known(v___x_2763_, 1);
v___x_2765_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v_a_2764_, v_a_2686_);
v_isSharedCheck_2773_ = !lean_is_exclusive(v___x_2765_);
if (v_isSharedCheck_2773_ == 0)
{
lean_object* v_unused_2774_; 
v_unused_2774_ = lean_ctor_get(v___x_2765_, 0);
lean_dec(v_unused_2774_);
v___x_2767_ = v___x_2765_;
v_isShared_2768_ = v_isSharedCheck_2773_;
goto v_resetjp_2766_;
}
else
{
lean_dec(v___x_2765_);
v___x_2767_ = lean_box(0);
v_isShared_2768_ = v_isSharedCheck_2773_;
goto v_resetjp_2766_;
}
v_resetjp_2766_:
{
lean_object* v___x_2769_; lean_object* v___x_2771_; 
v___x_2769_ = lean_box(0);
if (v_isShared_2768_ == 0)
{
lean_ctor_set(v___x_2767_, 0, v___x_2769_);
v___x_2771_ = v___x_2767_;
goto v_reusejp_2770_;
}
else
{
lean_object* v_reuseFailAlloc_2772_; 
v_reuseFailAlloc_2772_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2772_, 0, v___x_2769_);
v___x_2771_ = v_reuseFailAlloc_2772_;
goto v_reusejp_2770_;
}
v_reusejp_2770_:
{
return v___x_2771_;
}
}
}
else
{
lean_object* v_a_2775_; 
v_a_2775_ = lean_ctor_get(v___x_2763_, 0);
lean_inc(v_a_2775_);
lean_dec_ref_known(v___x_2763_, 1);
v_a_2723_ = v_a_2775_;
goto v___jp_2722_;
}
}
default: 
{
v___y_2689_ = v_a_2685_;
v___y_2690_ = v_a_2686_;
goto v___jp_2688_;
}
}
v___jp_2688_:
{
lean_object* v___x_2691_; lean_object* v___x_2692_; lean_object* v___x_2693_; lean_object* v___x_2694_; 
v___x_2691_ = l_Lean_Declaration_getNames(v_decl_2684_);
v___x_2692_ = lean_box(0);
v___x_2693_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__0));
v___x_2694_ = l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg(v___x_2691_, v___x_2693_, v___y_2689_, v___y_2690_);
lean_dec(v___x_2691_);
if (lean_ptr_tag(v___x_2694_) == 0)
{
lean_object* v_a_2695_; lean_object* v___x_2697_; uint8_t v_isShared_2698_; uint8_t v_isSharedCheck_2707_; 
v_a_2695_ = lean_ctor_get(v___x_2694_, 0);
v_isSharedCheck_2707_ = !lean_is_exclusive(v___x_2694_);
if (v_isSharedCheck_2707_ == 0)
{
v___x_2697_ = v___x_2694_;
v_isShared_2698_ = v_isSharedCheck_2707_;
goto v_resetjp_2696_;
}
else
{
lean_inc(v_a_2695_);
lean_dec(v___x_2694_);
v___x_2697_ = lean_box(0);
v_isShared_2698_ = v_isSharedCheck_2707_;
goto v_resetjp_2696_;
}
v_resetjp_2696_:
{
lean_object* v_fst_2699_; 
v_fst_2699_ = lean_ctor_get(v_a_2695_, 0);
lean_inc(v_fst_2699_);
lean_dec(v_a_2695_);
if (!lean_is_scalar(v_fst_2699_))
{
lean_object* v_val_2703_; lean_object* v___x_2705_; 
v_val_2703_ = lean_ctor_get(v_fst_2699_, 0);
lean_inc(v_val_2703_);
lean_dec_ref_known(v_fst_2699_, 1);
if (v_isShared_2698_ == 0)
{
lean_ctor_set(v___x_2697_, 0, v_val_2703_);
v___x_2705_ = v___x_2697_;
goto v_reusejp_2704_;
}
else
{
lean_object* v_reuseFailAlloc_2706_; 
v_reuseFailAlloc_2706_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2706_, 0, v_val_2703_);
v___x_2705_ = v_reuseFailAlloc_2706_;
goto v_reusejp_2704_;
}
v_reusejp_2704_:
{
return v___x_2705_;
}
}
else
{
lean_object* v___x_2701_; 
if (v_isShared_2698_ == 0)
{
lean_ctor_set(v___x_2697_, 0, v___x_2692_);
v___x_2701_ = v___x_2697_;
goto v_reusejp_2700_;
}
else
{
lean_object* v_reuseFailAlloc_2702_; 
v_reuseFailAlloc_2702_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2702_, 0, v___x_2692_);
v___x_2701_ = v_reuseFailAlloc_2702_;
goto v_reusejp_2700_;
}
v_reusejp_2700_:
{
return v___x_2701_;
}
}
}
}
else
{
lean_object* v_a_2708_; lean_object* v___x_2710_; uint8_t v_isShared_2711_; uint8_t v_isSharedCheck_2715_; 
v_a_2708_ = lean_ctor_get(v___x_2694_, 0);
v_isSharedCheck_2715_ = !lean_is_exclusive(v___x_2694_);
if (v_isSharedCheck_2715_ == 0)
{
v___x_2710_ = v___x_2694_;
v_isShared_2711_ = v_isSharedCheck_2715_;
goto v_resetjp_2709_;
}
else
{
lean_inc(v_a_2708_);
lean_dec(v___x_2694_);
v___x_2710_ = lean_box(0);
v_isShared_2711_ = v_isSharedCheck_2715_;
goto v_resetjp_2709_;
}
v_resetjp_2709_:
{
lean_object* v___x_2713_; 
if (v_isShared_2711_ == 0)
{
v___x_2713_ = v___x_2710_;
goto v_reusejp_2712_;
}
else
{
lean_object* v_reuseFailAlloc_2714_; 
v_reuseFailAlloc_2714_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2714_, 0, v_a_2708_);
v___x_2713_ = v_reuseFailAlloc_2714_;
goto v_reusejp_2712_;
}
v_reusejp_2712_:
{
return v___x_2713_;
}
}
}
}
v___jp_2716_:
{
uint8_t v___x_2718_; 
v___x_2718_ = l_Lean_Exception_isInterrupt(v_a_2717_);
if (v___x_2718_ == 0)
{
uint8_t v___x_2719_; 
lean_inc_ref(v_a_2717_);
v___x_2719_ = l_Lean_Exception_isRuntime(v_a_2717_);
if (v___x_2719_ == 0)
{
lean_dec_ref(v_a_2717_);
v___y_2689_ = v_a_2685_;
v___y_2690_ = v_a_2686_;
goto v___jp_2688_;
}
else
{
lean_object* v___x_2720_; 
lean_dec(v_decl_2684_);
v___x_2720_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2720_, 0, v_a_2717_);
return v___x_2720_;
}
}
else
{
lean_object* v___x_2721_; 
lean_dec(v_decl_2684_);
v___x_2721_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2721_, 0, v_a_2717_);
return v___x_2721_;
}
}
v___jp_2722_:
{
uint8_t v___x_2724_; 
v___x_2724_ = l_Lean_Exception_isInterrupt(v_a_2723_);
if (v___x_2724_ == 0)
{
uint8_t v___x_2725_; 
lean_inc_ref(v_a_2723_);
v___x_2725_ = l_Lean_Exception_isRuntime(v_a_2723_);
if (v___x_2725_ == 0)
{
lean_dec_ref(v_a_2723_);
v___y_2689_ = v_a_2685_;
v___y_2690_ = v_a_2686_;
goto v___jp_2688_;
}
else
{
lean_object* v___x_2726_; 
lean_dec(v_decl_2684_);
v___x_2726_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2726_, 0, v_a_2723_);
return v___x_2726_;
}
}
else
{
lean_object* v___x_2727_; 
lean_dec(v_decl_2684_);
v___x_2727_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2727_, 0, v_a_2723_);
return v___x_2727_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom___boxed(lean_object* v_decl_2776_, lean_object* v_a_2777_, lean_object* v_a_2778_, lean_object* v_a_2779_){
_start:
{
lean_object* v_res_2780_; 
v_res_2780_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom(v_decl_2776_, v_a_2777_, v_a_2778_);
lean_dec(v_a_2778_);
lean_dec_ref(v_a_2777_);
return v_res_2780_;
}
}
LEAN_EXPORT lean_object* l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0(lean_object* v_00_u03b1_2781_, lean_object* v_x_2782_, lean_object* v___y_2783_, lean_object* v___y_2784_){
_start:
{
lean_object* v___x_2786_; 
v___x_2786_ = l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___redArg(v_x_2782_, v___y_2783_, v___y_2784_);
return v___x_2786_;
}
}
LEAN_EXPORT lean_object* l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___boxed(lean_object* v_00_u03b1_2787_, lean_object* v_x_2788_, lean_object* v___y_2789_, lean_object* v___y_2790_, lean_object* v___y_2791_){
_start:
{
lean_object* v_res_2792_; 
v_res_2792_ = l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0(v_00_u03b1_2787_, v_x_2788_, v___y_2789_, v___y_2790_);
lean_dec(v___y_2790_);
lean_dec_ref(v___y_2789_);
return v_res_2792_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2(lean_object* v_as_2793_, lean_object* v_as_x27_2794_, lean_object* v_b_2795_, lean_object* v_a_2796_, lean_object* v___y_2797_, lean_object* v___y_2798_){
_start:
{
lean_object* v___x_2800_; 
v___x_2800_ = l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg(v_as_x27_2794_, v_b_2795_, v___y_2797_, v___y_2798_);
return v___x_2800_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___boxed(lean_object* v_as_2801_, lean_object* v_as_x27_2802_, lean_object* v_b_2803_, lean_object* v_a_2804_, lean_object* v___y_2805_, lean_object* v___y_2806_, lean_object* v___y_2807_){
_start:
{
lean_object* v_res_2808_; 
v_res_2808_ = l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2(v_as_2801_, v_as_x27_2802_, v_b_2803_, v_a_2804_, v___y_2805_, v___y_2806_);
lean_dec(v___y_2806_);
lean_dec_ref(v___y_2805_);
lean_dec(v_as_x27_2802_);
lean_dec(v_as_2801_);
return v_res_2808_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3(lean_object* v_00_u03b1_2809_, lean_object* v___y_2810_, lean_object* v___y_2811_){
_start:
{
lean_object* v___x_2813_; 
v___x_2813_ = l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3___redArg();
return v___x_2813_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3___boxed(lean_object* v_00_u03b1_2814_, lean_object* v___y_2815_, lean_object* v___y_2816_, lean_object* v___y_2817_){
_start:
{
lean_object* v_res_2818_; 
v_res_2818_ = l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3(v_00_u03b1_2814_, v___y_2815_, v___y_2816_);
lean_dec(v___y_2816_);
lean_dec_ref(v___y_2815_);
return v_res_2818_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0(lean_object* v_00_u03b1_2819_, lean_object* v_ex_2820_, lean_object* v___y_2821_, lean_object* v___y_2822_){
_start:
{
lean_object* v___x_2824_; 
v___x_2824_ = l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0___redArg(v_ex_2820_, v___y_2821_, v___y_2822_);
return v___x_2824_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0___boxed(lean_object* v_00_u03b1_2825_, lean_object* v_ex_2826_, lean_object* v___y_2827_, lean_object* v___y_2828_, lean_object* v___y_2829_){
_start:
{
lean_object* v_res_2830_; 
v_res_2830_ = l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0(v_00_u03b1_2825_, v_ex_2826_, v___y_2827_, v___y_2828_);
lean_dec(v___y_2828_);
lean_dec_ref(v___y_2827_);
return v_res_2830_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__2(lean_object* v_00_u03b1_2831_, lean_object* v_msg_2832_, lean_object* v___y_2833_, lean_object* v___y_2834_){
_start:
{
lean_object* v___x_2836_; 
v___x_2836_ = l_Lean_throwError___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__2___redArg(v_msg_2832_, v___y_2833_, v___y_2834_);
return v___x_2836_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b1_2837_, lean_object* v_msg_2838_, lean_object* v___y_2839_, lean_object* v___y_2840_, lean_object* v___y_2841_){
_start:
{
lean_object* v_res_2842_; 
v_res_2842_ = l_Lean_throwError___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__2(v_00_u03b1_2837_, v_msg_2838_, v___y_2839_, v___y_2840_);
lean_dec(v___y_2840_);
lean_dec_ref(v___y_2839_);
return v_res_2842_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_2843_; lean_object* v___x_2844_; lean_object* v___x_2845_; 
v___x_2843_ = lean_unsigned_to_nat(32u);
v___x_2844_ = lean_mk_empty_array_with_capacity(v___x_2843_);
v___x_2845_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2845_, 0, v___x_2844_);
return v___x_2845_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg___closed__1(void){
_start:
{
size_t v___x_2846_; lean_object* v___x_2847_; lean_object* v___x_2848_; lean_object* v___x_2849_; lean_object* v___x_2850_; lean_object* v___x_2851_; 
v___x_2846_ = ((size_t)5ULL);
v___x_2847_ = lean_unsigned_to_nat(0u);
v___x_2848_ = lean_unsigned_to_nat(32u);
v___x_2849_ = lean_mk_empty_array_with_capacity(v___x_2848_);
v___x_2850_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg___closed__0);
v___x_2851_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2851_, 0, v___x_2850_);
lean_ctor_set(v___x_2851_, 1, v___x_2849_);
lean_ctor_set(v___x_2851_, 2, v___x_2847_);
lean_ctor_set(v___x_2851_, 3, v___x_2847_);
lean_ctor_set_usize(v___x_2851_, 4, v___x_2846_);
return v___x_2851_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg(lean_object* v___y_2852_){
_start:
{
lean_object* v___x_2854_; lean_object* v_traceState_2855_; lean_object* v_traces_2856_; lean_object* v___x_2857_; lean_object* v_traceState_2858_; lean_object* v_env_2859_; lean_object* v_nextMacroScope_2860_; lean_object* v_ngen_2861_; lean_object* v_auxDeclNGen_2862_; lean_object* v_cache_2863_; lean_object* v_recordedDeps_2864_; lean_object* v_messages_2865_; lean_object* v_infoState_2866_; lean_object* v_snapshotTasks_2867_; lean_object* v___x_2869_; uint8_t v_isShared_2870_; uint8_t v_isSharedCheck_2886_; 
v___x_2854_ = lean_st_ref_get(v___y_2852_);
v_traceState_2855_ = lean_ctor_get(v___x_2854_, 4);
lean_inc_ref(v_traceState_2855_);
lean_dec(v___x_2854_);
v_traces_2856_ = lean_ctor_get(v_traceState_2855_, 0);
lean_inc_ref(v_traces_2856_);
lean_dec_ref(v_traceState_2855_);
v___x_2857_ = lean_st_ref_take(v___y_2852_);
v_traceState_2858_ = lean_ctor_get(v___x_2857_, 4);
v_env_2859_ = lean_ctor_get(v___x_2857_, 0);
v_nextMacroScope_2860_ = lean_ctor_get(v___x_2857_, 1);
v_ngen_2861_ = lean_ctor_get(v___x_2857_, 2);
v_auxDeclNGen_2862_ = lean_ctor_get(v___x_2857_, 3);
v_cache_2863_ = lean_ctor_get(v___x_2857_, 5);
v_recordedDeps_2864_ = lean_ctor_get(v___x_2857_, 6);
v_messages_2865_ = lean_ctor_get(v___x_2857_, 7);
v_infoState_2866_ = lean_ctor_get(v___x_2857_, 8);
v_snapshotTasks_2867_ = lean_ctor_get(v___x_2857_, 9);
v_isSharedCheck_2886_ = !lean_is_exclusive(v___x_2857_);
if (v_isSharedCheck_2886_ == 0)
{
v___x_2869_ = v___x_2857_;
v_isShared_2870_ = v_isSharedCheck_2886_;
goto v_resetjp_2868_;
}
else
{
lean_inc(v_snapshotTasks_2867_);
lean_inc(v_infoState_2866_);
lean_inc(v_messages_2865_);
lean_inc(v_recordedDeps_2864_);
lean_inc(v_cache_2863_);
lean_inc(v_traceState_2858_);
lean_inc(v_auxDeclNGen_2862_);
lean_inc(v_ngen_2861_);
lean_inc(v_nextMacroScope_2860_);
lean_inc(v_env_2859_);
lean_dec(v___x_2857_);
v___x_2869_ = lean_box(0);
v_isShared_2870_ = v_isSharedCheck_2886_;
goto v_resetjp_2868_;
}
v_resetjp_2868_:
{
uint64_t v_tid_2871_; lean_object* v___x_2873_; uint8_t v_isShared_2874_; uint8_t v_isSharedCheck_2884_; 
v_tid_2871_ = lean_ctor_get_uint64(v_traceState_2858_, sizeof(void*)*1);
v_isSharedCheck_2884_ = !lean_is_exclusive(v_traceState_2858_);
if (v_isSharedCheck_2884_ == 0)
{
lean_object* v_unused_2885_; 
v_unused_2885_ = lean_ctor_get(v_traceState_2858_, 0);
lean_dec(v_unused_2885_);
v___x_2873_ = v_traceState_2858_;
v_isShared_2874_ = v_isSharedCheck_2884_;
goto v_resetjp_2872_;
}
else
{
lean_dec(v_traceState_2858_);
v___x_2873_ = lean_box(0);
v_isShared_2874_ = v_isSharedCheck_2884_;
goto v_resetjp_2872_;
}
v_resetjp_2872_:
{
lean_object* v___x_2875_; lean_object* v___x_2877_; 
v___x_2875_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg___closed__1);
if (v_isShared_2874_ == 0)
{
lean_ctor_set(v___x_2873_, 0, v___x_2875_);
v___x_2877_ = v___x_2873_;
goto v_reusejp_2876_;
}
else
{
lean_object* v_reuseFailAlloc_2883_; 
v_reuseFailAlloc_2883_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2883_, 0, v___x_2875_);
lean_ctor_set_uint64(v_reuseFailAlloc_2883_, sizeof(void*)*1, v_tid_2871_);
v___x_2877_ = v_reuseFailAlloc_2883_;
goto v_reusejp_2876_;
}
v_reusejp_2876_:
{
lean_object* v___x_2879_; 
if (v_isShared_2870_ == 0)
{
lean_ctor_set(v___x_2869_, 4, v___x_2877_);
v___x_2879_ = v___x_2869_;
goto v_reusejp_2878_;
}
else
{
lean_object* v_reuseFailAlloc_2882_; 
v_reuseFailAlloc_2882_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2882_, 0, v_env_2859_);
lean_ctor_set(v_reuseFailAlloc_2882_, 1, v_nextMacroScope_2860_);
lean_ctor_set(v_reuseFailAlloc_2882_, 2, v_ngen_2861_);
lean_ctor_set(v_reuseFailAlloc_2882_, 3, v_auxDeclNGen_2862_);
lean_ctor_set(v_reuseFailAlloc_2882_, 4, v___x_2877_);
lean_ctor_set(v_reuseFailAlloc_2882_, 5, v_cache_2863_);
lean_ctor_set(v_reuseFailAlloc_2882_, 6, v_recordedDeps_2864_);
lean_ctor_set(v_reuseFailAlloc_2882_, 7, v_messages_2865_);
lean_ctor_set(v_reuseFailAlloc_2882_, 8, v_infoState_2866_);
lean_ctor_set(v_reuseFailAlloc_2882_, 9, v_snapshotTasks_2867_);
v___x_2879_ = v_reuseFailAlloc_2882_;
goto v_reusejp_2878_;
}
v_reusejp_2878_:
{
lean_object* v___x_2880_; lean_object* v___x_2881_; 
v___x_2880_ = lean_st_ref_put(v___y_2852_, v___x_2879_);
v___x_2881_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2881_, 0, v_traces_2856_);
return v___x_2881_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg___boxed(lean_object* v___y_2887_, lean_object* v___y_2888_){
_start:
{
lean_object* v_res_2889_; 
v_res_2889_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg(v___y_2887_);
lean_dec(v___y_2887_);
return v_res_2889_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1(lean_object* v___y_2890_, lean_object* v___y_2891_){
_start:
{
lean_object* v___x_2893_; 
v___x_2893_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg(v___y_2891_);
return v___x_2893_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___boxed(lean_object* v___y_2894_, lean_object* v___y_2895_, lean_object* v___y_2896_){
_start:
{
lean_object* v_res_2897_; 
v_res_2897_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1(v___y_2894_, v___y_2895_);
lean_dec(v___y_2895_);
lean_dec_ref(v___y_2894_);
return v_res_2897_;
}
}
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__3___redArg(lean_object* v_category_2898_, lean_object* v_opts_2899_, lean_object* v_act_2900_, lean_object* v_decl_2901_, lean_object* v___y_2902_, lean_object* v___y_2903_){
_start:
{
lean_object* v___x_2905_; lean_object* v___x_2906_; 
lean_inc(v___y_2903_);
lean_inc_ref(v___y_2902_);
v___x_2905_ = lean_apply_2(v_act_2900_, v___y_2902_, v___y_2903_);
v___x_2906_ = l_Lean_profileitIOUnsafe___redArg(v_category_2898_, v_opts_2899_, v___x_2905_, v_decl_2901_);
return v___x_2906_;
}
}
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__3___redArg___boxed(lean_object* v_category_2907_, lean_object* v_opts_2908_, lean_object* v_act_2909_, lean_object* v_decl_2910_, lean_object* v___y_2911_, lean_object* v___y_2912_, lean_object* v___y_2913_){
_start:
{
lean_object* v_res_2914_; 
v_res_2914_ = l_Lean_profileitM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__3___redArg(v_category_2907_, v_opts_2908_, v_act_2909_, v_decl_2910_, v___y_2911_, v___y_2912_);
lean_dec(v___y_2912_);
lean_dec_ref(v___y_2911_);
lean_dec_ref(v_opts_2908_);
lean_dec_ref(v_category_2907_);
return v_res_2914_;
}
}
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__3(lean_object* v_00_u03b1_2915_, lean_object* v_category_2916_, lean_object* v_opts_2917_, lean_object* v_act_2918_, lean_object* v_decl_2919_, lean_object* v___y_2920_, lean_object* v___y_2921_){
_start:
{
lean_object* v___x_2923_; 
v___x_2923_ = l_Lean_profileitM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__3___redArg(v_category_2916_, v_opts_2917_, v_act_2918_, v_decl_2919_, v___y_2920_, v___y_2921_);
return v___x_2923_;
}
}
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__3___boxed(lean_object* v_00_u03b1_2924_, lean_object* v_category_2925_, lean_object* v_opts_2926_, lean_object* v_act_2927_, lean_object* v_decl_2928_, lean_object* v___y_2929_, lean_object* v___y_2930_, lean_object* v___y_2931_){
_start:
{
lean_object* v_res_2932_; 
v_res_2932_ = l_Lean_profileitM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__3(v_00_u03b1_2924_, v_category_2925_, v_opts_2926_, v_act_2927_, v_decl_2928_, v___y_2929_, v___y_2930_);
lean_dec(v___y_2930_);
lean_dec_ref(v___y_2929_);
lean_dec_ref(v_opts_2926_);
lean_dec_ref(v_category_2925_);
return v_res_2932_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__0(lean_object* v_a_2933_, lean_object* v_a_2934_){
_start:
{
if (!lean_is_scalar(v_a_2933_))
{
lean_object* v_head_2936_; lean_object* v_tail_2937_; lean_object* v___x_2939_; uint8_t v_isShared_2940_; uint8_t v_isSharedCheck_2946_; 
v_head_2936_ = lean_ctor_get(v_a_2933_, 0);
v_tail_2937_ = lean_ctor_get(v_a_2933_, 1);
v_isSharedCheck_2946_ = !lean_is_exclusive(v_a_2933_);
if (v_isSharedCheck_2946_ == 0)
{
v___x_2939_ = v_a_2933_;
v_isShared_2940_ = v_isSharedCheck_2946_;
goto v_resetjp_2938_;
}
else
{
lean_inc(v_tail_2937_);
lean_inc(v_head_2936_);
lean_dec(v_a_2933_);
v___x_2939_ = lean_box(0);
v_isShared_2940_ = v_isSharedCheck_2946_;
goto v_resetjp_2938_;
}
v_resetjp_2938_:
{
lean_object* v___x_2941_; lean_object* v___x_2943_; 
v___x_2941_ = l_Lean_MessageData_ofName(v_head_2936_);
if (v_isShared_2940_ == 0)
{
lean_ctor_set(v___x_2939_, 1, v_a_2934_);
lean_ctor_set(v___x_2939_, 0, v___x_2941_);
v___x_2943_ = v___x_2939_;
goto v_reusejp_2942_;
}
else
{
lean_object* v_reuseFailAlloc_2945_; 
v_reuseFailAlloc_2945_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2945_, 0, v___x_2941_);
lean_ctor_set(v_reuseFailAlloc_2945_, 1, v_a_2934_);
v___x_2943_ = v_reuseFailAlloc_2945_;
goto v_reusejp_2942_;
}
v_reusejp_2942_:
{
v_a_2933_ = v_tail_2937_;
v_a_2934_ = v___x_2943_;
goto _start;
}
}
}
else
{
lean_object* v___x_2935_; 
v___x_2935_ = l_List_reverse___redArg(v_a_2934_);
return v___x_2935_;
}
}
}
static lean_object* _init_l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__0___closed__1(void){
_start:
{
lean_object* v___x_2948_; lean_object* v___x_2949_; 
v___x_2948_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__0___closed__0));
v___x_2949_ = l_Lean_stringToMessageData(v___x_2948_);
return v___x_2949_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__0(lean_object* v_decl_2950_, lean_object* v_x_2951_, lean_object* v___y_2952_, lean_object* v___y_2953_){
_start:
{
lean_object* v___x_2955_; lean_object* v___x_2956_; lean_object* v___x_2957_; lean_object* v___x_2958_; lean_object* v___x_2959_; lean_object* v___x_2960_; lean_object* v___x_2961_; 
v___x_2955_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__0___closed__1, &l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__0___closed__1_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__0___closed__1);
v___x_2956_ = l_Lean_Declaration_getTopLevelNames(v_decl_2950_);
v___x_2957_ = lean_box(0);
v___x_2958_ = l_List_mapTR_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__0(v___x_2956_, v___x_2957_);
v___x_2959_ = l_Lean_MessageData_ofList(v___x_2958_);
v___x_2960_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2960_, 0, v___x_2955_);
lean_ctor_set(v___x_2960_, 1, v___x_2959_);
v___x_2961_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2961_, 0, v___x_2960_);
return v___x_2961_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__0___boxed(lean_object* v_decl_2962_, lean_object* v_x_2963_, lean_object* v___y_2964_, lean_object* v___y_2965_, lean_object* v___y_2966_){
_start:
{
lean_object* v_res_2967_; 
v_res_2967_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__0(v_decl_2962_, v_x_2963_, v___y_2964_, v___y_2965_);
lean_dec(v___y_2965_);
lean_dec_ref(v___y_2964_);
lean_dec_ref(v_x_2963_);
return v_res_2967_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__2_spec__4(size_t v_sz_2968_, size_t v_i_2969_, lean_object* v_bs_2970_){
_start:
{
uint8_t v___x_2971_; 
v___x_2971_ = lean_usize_dec_lt(v_i_2969_, v_sz_2968_);
if (v___x_2971_ == 0)
{
return v_bs_2970_;
}
else
{
lean_object* v_v_2972_; lean_object* v_msg_2973_; lean_object* v___x_2974_; lean_object* v_bs_x27_2975_; size_t v___x_2976_; size_t v___x_2977_; lean_object* v___x_2978_; 
v_v_2972_ = lean_array_uget_borrowed(v_bs_2970_, v_i_2969_);
v_msg_2973_ = lean_ctor_get(v_v_2972_, 1);
lean_inc_ref(v_msg_2973_);
v___x_2974_ = lean_unsigned_to_nat(0u);
v_bs_x27_2975_ = lean_array_uset(v_bs_2970_, v_i_2969_, v___x_2974_);
v___x_2976_ = ((size_t)1ULL);
v___x_2977_ = lean_usize_add(v_i_2969_, v___x_2976_);
v___x_2978_ = lean_array_uset(v_bs_x27_2975_, v_i_2969_, v_msg_2973_);
v_i_2969_ = v___x_2977_;
v_bs_2970_ = v___x_2978_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__2_spec__4___boxed(lean_object* v_sz_2980_, lean_object* v_i_2981_, lean_object* v_bs_2982_){
_start:
{
size_t v_sz_boxed_2983_; size_t v_i_boxed_2984_; lean_object* v_res_2985_; 
v_sz_boxed_2983_ = lean_unbox_usize(v_sz_2980_);
lean_dec(v_sz_2980_);
v_i_boxed_2984_ = lean_unbox_usize(v_i_2981_);
lean_dec(v_i_2981_);
v_res_2985_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__2_spec__4(v_sz_boxed_2983_, v_i_boxed_2984_, v_bs_2982_);
return v_res_2985_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__2(lean_object* v_oldTraces_2986_, lean_object* v_data_2987_, lean_object* v_ref_2988_, lean_object* v_msg_2989_, lean_object* v___y_2990_, lean_object* v___y_2991_){
_start:
{
lean_object* v_toCold_2993_; lean_object* v_currRecDepth_2994_; lean_object* v_ref_2995_; uint16_t v_optionFlags_2996_; uint8_t v_suppressElabErrors_2997_; uint8_t v_checkDeprecated_2998_; uint8_t v_isRecordingDeps_2999_; lean_object* v_ref_3000_; lean_object* v___x_3001_; lean_object* v___x_3002_; lean_object* v_traceState_3003_; lean_object* v_traces_3004_; lean_object* v___x_3005_; size_t v_sz_3006_; size_t v___x_3007_; lean_object* v___x_3008_; lean_object* v_msg_3009_; lean_object* v___x_3010_; lean_object* v_a_3011_; lean_object* v___x_3013_; uint8_t v_isShared_3014_; uint8_t v_isSharedCheck_3049_; 
v_toCold_2993_ = lean_ctor_get(v___y_2990_, 0);
v_currRecDepth_2994_ = lean_ctor_get(v___y_2990_, 1);
v_ref_2995_ = lean_ctor_get(v___y_2990_, 2);
v_optionFlags_2996_ = lean_ctor_get_uint16(v___y_2990_, sizeof(void*)*3);
v_suppressElabErrors_2997_ = lean_ctor_get_uint8(v___y_2990_, sizeof(void*)*3 + 2);
v_checkDeprecated_2998_ = lean_ctor_get_uint8(v___y_2990_, sizeof(void*)*3 + 3);
v_isRecordingDeps_2999_ = lean_ctor_get_uint8(v___y_2990_, sizeof(void*)*3 + 4);
v_ref_3000_ = l_Lean_replaceRef(v_ref_2988_, v_ref_2995_);
lean_inc(v_currRecDepth_2994_);
lean_inc_ref(v_toCold_2993_);
v___x_3001_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_3001_, 0, v_toCold_2993_);
lean_ctor_set(v___x_3001_, 1, v_currRecDepth_2994_);
lean_ctor_set(v___x_3001_, 2, v_ref_3000_);
lean_ctor_set_uint16(v___x_3001_, sizeof(void*)*3, v_optionFlags_2996_);
lean_ctor_set_uint8(v___x_3001_, sizeof(void*)*3 + 2, v_suppressElabErrors_2997_);
lean_ctor_set_uint8(v___x_3001_, sizeof(void*)*3 + 3, v_checkDeprecated_2998_);
lean_ctor_set_uint8(v___x_3001_, sizeof(void*)*3 + 4, v_isRecordingDeps_2999_);
v___x_3002_ = lean_st_ref_get(v___y_2991_);
v_traceState_3003_ = lean_ctor_get(v___x_3002_, 4);
lean_inc_ref(v_traceState_3003_);
lean_dec(v___x_3002_);
v_traces_3004_ = lean_ctor_get(v_traceState_3003_, 0);
lean_inc_ref(v_traces_3004_);
lean_dec_ref(v_traceState_3003_);
v___x_3005_ = l_Lean_PersistentArray_toArray___redArg(v_traces_3004_);
lean_dec_ref(v_traces_3004_);
v_sz_3006_ = lean_array_size(v___x_3005_);
v___x_3007_ = ((size_t)0ULL);
v___x_3008_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__2_spec__4(v_sz_3006_, v___x_3007_, v___x_3005_);
v_msg_3009_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v_msg_3009_, 0, v_data_2987_);
lean_ctor_set(v_msg_3009_, 1, v_msg_2989_);
lean_ctor_set(v_msg_3009_, 2, v___x_3008_);
v___x_3010_ = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15(v_msg_3009_, v___x_3001_, v___y_2991_);
lean_dec_ref_known(v___x_3001_, 3);
v_a_3011_ = lean_ctor_get(v___x_3010_, 0);
v_isSharedCheck_3049_ = !lean_is_exclusive(v___x_3010_);
if (v_isSharedCheck_3049_ == 0)
{
v___x_3013_ = v___x_3010_;
v_isShared_3014_ = v_isSharedCheck_3049_;
goto v_resetjp_3012_;
}
else
{
lean_inc(v_a_3011_);
lean_dec(v___x_3010_);
v___x_3013_ = lean_box(0);
v_isShared_3014_ = v_isSharedCheck_3049_;
goto v_resetjp_3012_;
}
v_resetjp_3012_:
{
lean_object* v___x_3015_; lean_object* v_traceState_3016_; lean_object* v_env_3017_; lean_object* v_nextMacroScope_3018_; lean_object* v_ngen_3019_; lean_object* v_auxDeclNGen_3020_; lean_object* v_cache_3021_; lean_object* v_recordedDeps_3022_; lean_object* v_messages_3023_; lean_object* v_infoState_3024_; lean_object* v_snapshotTasks_3025_; lean_object* v___x_3027_; uint8_t v_isShared_3028_; uint8_t v_isSharedCheck_3048_; 
v___x_3015_ = lean_st_ref_take(v___y_2991_);
v_traceState_3016_ = lean_ctor_get(v___x_3015_, 4);
v_env_3017_ = lean_ctor_get(v___x_3015_, 0);
v_nextMacroScope_3018_ = lean_ctor_get(v___x_3015_, 1);
v_ngen_3019_ = lean_ctor_get(v___x_3015_, 2);
v_auxDeclNGen_3020_ = lean_ctor_get(v___x_3015_, 3);
v_cache_3021_ = lean_ctor_get(v___x_3015_, 5);
v_recordedDeps_3022_ = lean_ctor_get(v___x_3015_, 6);
v_messages_3023_ = lean_ctor_get(v___x_3015_, 7);
v_infoState_3024_ = lean_ctor_get(v___x_3015_, 8);
v_snapshotTasks_3025_ = lean_ctor_get(v___x_3015_, 9);
v_isSharedCheck_3048_ = !lean_is_exclusive(v___x_3015_);
if (v_isSharedCheck_3048_ == 0)
{
v___x_3027_ = v___x_3015_;
v_isShared_3028_ = v_isSharedCheck_3048_;
goto v_resetjp_3026_;
}
else
{
lean_inc(v_snapshotTasks_3025_);
lean_inc(v_infoState_3024_);
lean_inc(v_messages_3023_);
lean_inc(v_recordedDeps_3022_);
lean_inc(v_cache_3021_);
lean_inc(v_traceState_3016_);
lean_inc(v_auxDeclNGen_3020_);
lean_inc(v_ngen_3019_);
lean_inc(v_nextMacroScope_3018_);
lean_inc(v_env_3017_);
lean_dec(v___x_3015_);
v___x_3027_ = lean_box(0);
v_isShared_3028_ = v_isSharedCheck_3048_;
goto v_resetjp_3026_;
}
v_resetjp_3026_:
{
uint64_t v_tid_3029_; lean_object* v___x_3031_; uint8_t v_isShared_3032_; uint8_t v_isSharedCheck_3046_; 
v_tid_3029_ = lean_ctor_get_uint64(v_traceState_3016_, sizeof(void*)*1);
v_isSharedCheck_3046_ = !lean_is_exclusive(v_traceState_3016_);
if (v_isSharedCheck_3046_ == 0)
{
lean_object* v_unused_3047_; 
v_unused_3047_ = lean_ctor_get(v_traceState_3016_, 0);
lean_dec(v_unused_3047_);
v___x_3031_ = v_traceState_3016_;
v_isShared_3032_ = v_isSharedCheck_3046_;
goto v_resetjp_3030_;
}
else
{
lean_dec(v_traceState_3016_);
v___x_3031_ = lean_box(0);
v_isShared_3032_ = v_isSharedCheck_3046_;
goto v_resetjp_3030_;
}
v_resetjp_3030_:
{
lean_object* v___x_3033_; lean_object* v___x_3034_; lean_object* v___x_3035_; lean_object* v___x_3037_; 
v___x_3033_ = lean_box(0);
v___x_3034_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3034_, 0, v_ref_2988_);
lean_ctor_set(v___x_3034_, 1, v_a_3011_);
v___x_3035_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_2986_, v___x_3034_);
if (v_isShared_3032_ == 0)
{
lean_ctor_set(v___x_3031_, 0, v___x_3035_);
v___x_3037_ = v___x_3031_;
goto v_reusejp_3036_;
}
else
{
lean_object* v_reuseFailAlloc_3045_; 
v_reuseFailAlloc_3045_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_3045_, 0, v___x_3035_);
lean_ctor_set_uint64(v_reuseFailAlloc_3045_, sizeof(void*)*1, v_tid_3029_);
v___x_3037_ = v_reuseFailAlloc_3045_;
goto v_reusejp_3036_;
}
v_reusejp_3036_:
{
lean_object* v___x_3039_; 
if (v_isShared_3028_ == 0)
{
lean_ctor_set(v___x_3027_, 4, v___x_3037_);
v___x_3039_ = v___x_3027_;
goto v_reusejp_3038_;
}
else
{
lean_object* v_reuseFailAlloc_3044_; 
v_reuseFailAlloc_3044_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3044_, 0, v_env_3017_);
lean_ctor_set(v_reuseFailAlloc_3044_, 1, v_nextMacroScope_3018_);
lean_ctor_set(v_reuseFailAlloc_3044_, 2, v_ngen_3019_);
lean_ctor_set(v_reuseFailAlloc_3044_, 3, v_auxDeclNGen_3020_);
lean_ctor_set(v_reuseFailAlloc_3044_, 4, v___x_3037_);
lean_ctor_set(v_reuseFailAlloc_3044_, 5, v_cache_3021_);
lean_ctor_set(v_reuseFailAlloc_3044_, 6, v_recordedDeps_3022_);
lean_ctor_set(v_reuseFailAlloc_3044_, 7, v_messages_3023_);
lean_ctor_set(v_reuseFailAlloc_3044_, 8, v_infoState_3024_);
lean_ctor_set(v_reuseFailAlloc_3044_, 9, v_snapshotTasks_3025_);
v___x_3039_ = v_reuseFailAlloc_3044_;
goto v_reusejp_3038_;
}
v_reusejp_3038_:
{
lean_object* v___x_3040_; lean_object* v___x_3042_; 
v___x_3040_ = lean_st_ref_put(v___y_2991_, v___x_3039_);
if (v_isShared_3014_ == 0)
{
lean_ctor_set(v___x_3013_, 0, v___x_3033_);
v___x_3042_ = v___x_3013_;
goto v_reusejp_3041_;
}
else
{
lean_object* v_reuseFailAlloc_3043_; 
v_reuseFailAlloc_3043_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3043_, 0, v___x_3033_);
v___x_3042_ = v_reuseFailAlloc_3043_;
goto v_reusejp_3041_;
}
v_reusejp_3041_:
{
return v___x_3042_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__2___boxed(lean_object* v_oldTraces_3050_, lean_object* v_data_3051_, lean_object* v_ref_3052_, lean_object* v_msg_3053_, lean_object* v___y_3054_, lean_object* v___y_3055_, lean_object* v___y_3056_){
_start:
{
lean_object* v_res_3057_; 
v_res_3057_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__2(v_oldTraces_3050_, v_data_3051_, v_ref_3052_, v_msg_3053_, v___y_3054_, v___y_3055_);
lean_dec(v___y_3055_);
lean_dec_ref(v___y_3054_);
return v_res_3057_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__3___redArg(lean_object* v_x_3058_){
_start:
{
if (lean_ptr_tag(v_x_3058_) == 0)
{
lean_object* v_a_3060_; lean_object* v___x_3062_; uint8_t v_isShared_3063_; uint8_t v_isSharedCheck_3067_; 
v_a_3060_ = lean_ctor_get(v_x_3058_, 0);
v_isSharedCheck_3067_ = !lean_is_exclusive(v_x_3058_);
if (v_isSharedCheck_3067_ == 0)
{
v___x_3062_ = v_x_3058_;
v_isShared_3063_ = v_isSharedCheck_3067_;
goto v_resetjp_3061_;
}
else
{
lean_inc(v_a_3060_);
lean_dec(v_x_3058_);
v___x_3062_ = lean_box(0);
v_isShared_3063_ = v_isSharedCheck_3067_;
goto v_resetjp_3061_;
}
v_resetjp_3061_:
{
lean_object* v___x_3065_; 
if (v_isShared_3063_ == 0)
{
lean_ctor_set_tag(v___x_3062_, 1);
v___x_3065_ = v___x_3062_;
goto v_reusejp_3064_;
}
else
{
lean_object* v_reuseFailAlloc_3066_; 
v_reuseFailAlloc_3066_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3066_, 0, v_a_3060_);
v___x_3065_ = v_reuseFailAlloc_3066_;
goto v_reusejp_3064_;
}
v_reusejp_3064_:
{
return v___x_3065_;
}
}
}
else
{
lean_object* v_a_3068_; lean_object* v___x_3070_; uint8_t v_isShared_3071_; uint8_t v_isSharedCheck_3075_; 
v_a_3068_ = lean_ctor_get(v_x_3058_, 0);
v_isSharedCheck_3075_ = !lean_is_exclusive(v_x_3058_);
if (v_isSharedCheck_3075_ == 0)
{
v___x_3070_ = v_x_3058_;
v_isShared_3071_ = v_isSharedCheck_3075_;
goto v_resetjp_3069_;
}
else
{
lean_inc(v_a_3068_);
lean_dec(v_x_3058_);
v___x_3070_ = lean_box(0);
v_isShared_3071_ = v_isSharedCheck_3075_;
goto v_resetjp_3069_;
}
v_resetjp_3069_:
{
lean_object* v___x_3073_; 
if (v_isShared_3071_ == 0)
{
lean_ctor_set_tag(v___x_3070_, 0);
v___x_3073_ = v___x_3070_;
goto v_reusejp_3072_;
}
else
{
lean_object* v_reuseFailAlloc_3074_; 
v_reuseFailAlloc_3074_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3074_, 0, v_a_3068_);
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
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__3___redArg___boxed(lean_object* v_x_3076_, lean_object* v___y_3077_){
_start:
{
lean_object* v_res_3078_; 
v_res_3078_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__3___redArg(v_x_3076_);
return v_res_3078_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__4(lean_object* v_e_3079_){
_start:
{
if (lean_ptr_tag(v_e_3079_) == 0)
{
uint8_t v___x_3080_; 
v___x_3080_ = 2;
return v___x_3080_;
}
else
{
uint8_t v___x_3081_; 
v___x_3081_ = 0;
return v___x_3081_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__4___boxed(lean_object* v_e_3082_){
_start:
{
uint8_t v_res_3083_; lean_object* v_r_3084_; 
v_res_3083_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__4(v_e_3082_);
lean_dec_ref(v_e_3082_);
v_r_3084_ = lean_box(v_res_3083_);
return v_r_3084_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__1(void){
_start:
{
lean_object* v___x_3086_; lean_object* v___x_3087_; 
v___x_3086_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__0));
v___x_3087_ = l_Lean_stringToMessageData(v___x_3086_);
return v___x_3087_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2(lean_object* v_cls_3088_, uint8_t v_collapsed_3089_, lean_object* v_tag_3090_, lean_object* v_opts_3091_, uint8_t v_clsEnabled_3092_, lean_object* v_oldTraces_3093_, lean_object* v_msg_3094_, lean_object* v_resStartStop_3095_, lean_object* v___y_3096_, lean_object* v___y_3097_){
_start:
{
lean_object* v_fst_3099_; lean_object* v_snd_3100_; lean_object* v___y_3102_; lean_object* v___y_3103_; lean_object* v_data_3104_; lean_object* v_fst_3107_; lean_object* v_snd_3108_; lean_object* v___x_3109_; uint8_t v___x_3110_; lean_object* v___y_3112_; lean_object* v_a_3113_; uint8_t v___y_3128_; double v___y_3160_; 
v_fst_3099_ = lean_ctor_get(v_resStartStop_3095_, 0);
lean_inc(v_fst_3099_);
v_snd_3100_ = lean_ctor_get(v_resStartStop_3095_, 1);
lean_inc(v_snd_3100_);
lean_dec_ref(v_resStartStop_3095_);
v_fst_3107_ = lean_ctor_get(v_snd_3100_, 0);
lean_inc(v_fst_3107_);
v_snd_3108_ = lean_ctor_get(v_snd_3100_, 1);
lean_inc(v_snd_3108_);
lean_dec(v_snd_3100_);
v___x_3109_ = l_Lean_trace_profiler;
v___x_3110_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v_opts_3091_, v___x_3109_);
if (v___x_3110_ == 0)
{
v___y_3128_ = v___x_3110_;
goto v___jp_3127_;
}
else
{
lean_object* v___x_3165_; uint8_t v___x_3166_; 
v___x_3165_ = l_Lean_trace_profiler_useHeartbeats;
v___x_3166_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v_opts_3091_, v___x_3165_);
if (v___x_3166_ == 0)
{
lean_object* v___x_3167_; lean_object* v___x_3168_; double v___x_3169_; double v___x_3170_; double v___x_3171_; 
v___x_3167_ = l_Lean_trace_profiler_threshold;
v___x_3168_ = l_Lean_Option_get___at___00__private_Lean_AddDecl_0__Lean_kernelMaxRecDepth_spec__0(v_opts_3091_, v___x_3167_);
v___x_3169_ = lean_float_of_nat(v___x_3168_);
lean_dec(v___x_3168_);
v___x_3170_ = lean_float_of_bits(4652007308841189376ULL);
v___x_3171_ = lean_float_div(v___x_3169_, v___x_3170_);
v___y_3160_ = v___x_3171_;
goto v___jp_3159_;
}
else
{
lean_object* v___x_3172_; lean_object* v___x_3173_; double v___x_3174_; 
v___x_3172_ = l_Lean_trace_profiler_threshold;
v___x_3173_ = l_Lean_Option_get___at___00__private_Lean_AddDecl_0__Lean_kernelMaxRecDepth_spec__0(v_opts_3091_, v___x_3172_);
v___x_3174_ = lean_float_of_nat(v___x_3173_);
lean_dec(v___x_3173_);
v___y_3160_ = v___x_3174_;
goto v___jp_3159_;
}
}
v___jp_3101_:
{
lean_object* v___x_3105_; 
lean_inc(v___y_3102_);
v___x_3105_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__2(v_oldTraces_3093_, v_data_3104_, v___y_3102_, v___y_3103_, v___y_3096_, v___y_3097_);
if (lean_ptr_tag(v___x_3105_) == 0)
{
lean_object* v___x_3106_; 
lean_dec_ref_known(v___x_3105_, 1);
v___x_3106_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__3___redArg(v_fst_3099_);
return v___x_3106_;
}
else
{
lean_dec(v_fst_3099_);
return v___x_3105_;
}
}
v___jp_3111_:
{
uint8_t v_result_3114_; lean_object* v___x_3115_; lean_object* v___x_3116_; double v___x_3117_; lean_object* v_data_3118_; 
v_result_3114_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__4(v_fst_3099_);
v___x_3115_ = lean_box(v_result_3114_);
v___x_3116_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3116_, 0, v___x_3115_);
v___x_3117_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_3090_);
lean_inc_ref(v___x_3116_);
lean_inc(v_cls_3088_);
v_data_3118_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_3118_, 0, v_cls_3088_);
lean_ctor_set(v_data_3118_, 1, v___x_3116_);
lean_ctor_set(v_data_3118_, 2, v_tag_3090_);
lean_ctor_set_float(v_data_3118_, sizeof(void*)*3, v___x_3117_);
lean_ctor_set_float(v_data_3118_, sizeof(void*)*3 + 8, v___x_3117_);
lean_ctor_set_uint8(v_data_3118_, sizeof(void*)*3 + 16, v_collapsed_3089_);
if (v___x_3110_ == 0)
{
lean_dec_ref_known(v___x_3116_, 1);
lean_dec(v_snd_3108_);
lean_dec(v_fst_3107_);
lean_dec_ref(v_tag_3090_);
lean_dec(v_cls_3088_);
v___y_3102_ = v___y_3112_;
v___y_3103_ = v_a_3113_;
v_data_3104_ = v_data_3118_;
goto v___jp_3101_;
}
else
{
lean_object* v_data_3119_; double v___x_3120_; double v___x_3121_; 
lean_dec_ref_known(v_data_3118_, 3);
v_data_3119_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_3119_, 0, v_cls_3088_);
lean_ctor_set(v_data_3119_, 1, v___x_3116_);
lean_ctor_set(v_data_3119_, 2, v_tag_3090_);
v___x_3120_ = lean_unbox_float(v_fst_3107_);
lean_dec(v_fst_3107_);
lean_ctor_set_float(v_data_3119_, sizeof(void*)*3, v___x_3120_);
v___x_3121_ = lean_unbox_float(v_snd_3108_);
lean_dec(v_snd_3108_);
lean_ctor_set_float(v_data_3119_, sizeof(void*)*3 + 8, v___x_3121_);
lean_ctor_set_uint8(v_data_3119_, sizeof(void*)*3 + 16, v_collapsed_3089_);
v___y_3102_ = v___y_3112_;
v___y_3103_ = v_a_3113_;
v_data_3104_ = v_data_3119_;
goto v___jp_3101_;
}
}
v___jp_3122_:
{
lean_object* v_ref_3123_; lean_object* v___x_3124_; 
v_ref_3123_ = lean_ctor_get(v___y_3096_, 2);
lean_inc(v___y_3097_);
lean_inc_ref(v___y_3096_);
lean_inc(v_fst_3099_);
v___x_3124_ = lean_apply_4(v_msg_3094_, v_fst_3099_, v___y_3096_, v___y_3097_, lean_box(0));
if (lean_ptr_tag(v___x_3124_) == 0)
{
lean_object* v_a_3125_; 
v_a_3125_ = lean_ctor_get(v___x_3124_, 0);
lean_inc(v_a_3125_);
lean_dec_ref_known(v___x_3124_, 1);
v___y_3112_ = v_ref_3123_;
v_a_3113_ = v_a_3125_;
goto v___jp_3111_;
}
else
{
lean_object* v___x_3126_; 
lean_dec_ref_known(v___x_3124_, 1);
v___x_3126_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__1);
v___y_3112_ = v_ref_3123_;
v_a_3113_ = v___x_3126_;
goto v___jp_3111_;
}
}
v___jp_3127_:
{
if (v_clsEnabled_3092_ == 0)
{
if (v___y_3128_ == 0)
{
lean_object* v___x_3129_; lean_object* v_traceState_3130_; lean_object* v_env_3131_; lean_object* v_nextMacroScope_3132_; lean_object* v_ngen_3133_; lean_object* v_auxDeclNGen_3134_; lean_object* v_cache_3135_; lean_object* v_recordedDeps_3136_; lean_object* v_messages_3137_; lean_object* v_infoState_3138_; lean_object* v_snapshotTasks_3139_; lean_object* v___x_3141_; uint8_t v_isShared_3142_; uint8_t v_isSharedCheck_3158_; 
lean_dec(v_snd_3108_);
lean_dec(v_fst_3107_);
lean_dec_ref(v_msg_3094_);
lean_dec_ref(v_tag_3090_);
lean_dec(v_cls_3088_);
v___x_3129_ = lean_st_ref_take(v___y_3097_);
v_traceState_3130_ = lean_ctor_get(v___x_3129_, 4);
v_env_3131_ = lean_ctor_get(v___x_3129_, 0);
v_nextMacroScope_3132_ = lean_ctor_get(v___x_3129_, 1);
v_ngen_3133_ = lean_ctor_get(v___x_3129_, 2);
v_auxDeclNGen_3134_ = lean_ctor_get(v___x_3129_, 3);
v_cache_3135_ = lean_ctor_get(v___x_3129_, 5);
v_recordedDeps_3136_ = lean_ctor_get(v___x_3129_, 6);
v_messages_3137_ = lean_ctor_get(v___x_3129_, 7);
v_infoState_3138_ = lean_ctor_get(v___x_3129_, 8);
v_snapshotTasks_3139_ = lean_ctor_get(v___x_3129_, 9);
v_isSharedCheck_3158_ = !lean_is_exclusive(v___x_3129_);
if (v_isSharedCheck_3158_ == 0)
{
v___x_3141_ = v___x_3129_;
v_isShared_3142_ = v_isSharedCheck_3158_;
goto v_resetjp_3140_;
}
else
{
lean_inc(v_snapshotTasks_3139_);
lean_inc(v_infoState_3138_);
lean_inc(v_messages_3137_);
lean_inc(v_recordedDeps_3136_);
lean_inc(v_cache_3135_);
lean_inc(v_traceState_3130_);
lean_inc(v_auxDeclNGen_3134_);
lean_inc(v_ngen_3133_);
lean_inc(v_nextMacroScope_3132_);
lean_inc(v_env_3131_);
lean_dec(v___x_3129_);
v___x_3141_ = lean_box(0);
v_isShared_3142_ = v_isSharedCheck_3158_;
goto v_resetjp_3140_;
}
v_resetjp_3140_:
{
uint64_t v_tid_3143_; lean_object* v_traces_3144_; lean_object* v___x_3146_; uint8_t v_isShared_3147_; uint8_t v_isSharedCheck_3157_; 
v_tid_3143_ = lean_ctor_get_uint64(v_traceState_3130_, sizeof(void*)*1);
v_traces_3144_ = lean_ctor_get(v_traceState_3130_, 0);
v_isSharedCheck_3157_ = !lean_is_exclusive(v_traceState_3130_);
if (v_isSharedCheck_3157_ == 0)
{
v___x_3146_ = v_traceState_3130_;
v_isShared_3147_ = v_isSharedCheck_3157_;
goto v_resetjp_3145_;
}
else
{
lean_inc(v_traces_3144_);
lean_dec(v_traceState_3130_);
v___x_3146_ = lean_box(0);
v_isShared_3147_ = v_isSharedCheck_3157_;
goto v_resetjp_3145_;
}
v_resetjp_3145_:
{
lean_object* v___x_3148_; lean_object* v___x_3150_; 
v___x_3148_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_3093_, v_traces_3144_);
lean_dec_ref(v_traces_3144_);
if (v_isShared_3147_ == 0)
{
lean_ctor_set(v___x_3146_, 0, v___x_3148_);
v___x_3150_ = v___x_3146_;
goto v_reusejp_3149_;
}
else
{
lean_object* v_reuseFailAlloc_3156_; 
v_reuseFailAlloc_3156_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_3156_, 0, v___x_3148_);
lean_ctor_set_uint64(v_reuseFailAlloc_3156_, sizeof(void*)*1, v_tid_3143_);
v___x_3150_ = v_reuseFailAlloc_3156_;
goto v_reusejp_3149_;
}
v_reusejp_3149_:
{
lean_object* v___x_3152_; 
if (v_isShared_3142_ == 0)
{
lean_ctor_set(v___x_3141_, 4, v___x_3150_);
v___x_3152_ = v___x_3141_;
goto v_reusejp_3151_;
}
else
{
lean_object* v_reuseFailAlloc_3155_; 
v_reuseFailAlloc_3155_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3155_, 0, v_env_3131_);
lean_ctor_set(v_reuseFailAlloc_3155_, 1, v_nextMacroScope_3132_);
lean_ctor_set(v_reuseFailAlloc_3155_, 2, v_ngen_3133_);
lean_ctor_set(v_reuseFailAlloc_3155_, 3, v_auxDeclNGen_3134_);
lean_ctor_set(v_reuseFailAlloc_3155_, 4, v___x_3150_);
lean_ctor_set(v_reuseFailAlloc_3155_, 5, v_cache_3135_);
lean_ctor_set(v_reuseFailAlloc_3155_, 6, v_recordedDeps_3136_);
lean_ctor_set(v_reuseFailAlloc_3155_, 7, v_messages_3137_);
lean_ctor_set(v_reuseFailAlloc_3155_, 8, v_infoState_3138_);
lean_ctor_set(v_reuseFailAlloc_3155_, 9, v_snapshotTasks_3139_);
v___x_3152_ = v_reuseFailAlloc_3155_;
goto v_reusejp_3151_;
}
v_reusejp_3151_:
{
lean_object* v___x_3153_; lean_object* v___x_3154_; 
v___x_3153_ = lean_st_ref_put(v___y_3097_, v___x_3152_);
v___x_3154_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__3___redArg(v_fst_3099_);
return v___x_3154_;
}
}
}
}
}
else
{
goto v___jp_3122_;
}
}
else
{
goto v___jp_3122_;
}
}
v___jp_3159_:
{
double v___x_3161_; double v___x_3162_; double v___x_3163_; uint8_t v___x_3164_; 
v___x_3161_ = lean_unbox_float(v_snd_3108_);
v___x_3162_ = lean_unbox_float(v_fst_3107_);
v___x_3163_ = lean_float_sub(v___x_3161_, v___x_3162_);
v___x_3164_ = lean_float_decLt(v___y_3160_, v___x_3163_);
v___y_3128_ = v___x_3164_;
goto v___jp_3127_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___boxed(lean_object* v_cls_3175_, lean_object* v_collapsed_3176_, lean_object* v_tag_3177_, lean_object* v_opts_3178_, lean_object* v_clsEnabled_3179_, lean_object* v_oldTraces_3180_, lean_object* v_msg_3181_, lean_object* v_resStartStop_3182_, lean_object* v___y_3183_, lean_object* v___y_3184_, lean_object* v___y_3185_){
_start:
{
uint8_t v_collapsed_boxed_3186_; uint8_t v_clsEnabled_boxed_3187_; lean_object* v_res_3188_; 
v_collapsed_boxed_3186_ = lean_unbox(v_collapsed_3176_);
v_clsEnabled_boxed_3187_ = lean_unbox(v_clsEnabled_3179_);
v_res_3188_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2(v_cls_3175_, v_collapsed_boxed_3186_, v_tag_3177_, v_opts_3178_, v_clsEnabled_boxed_3187_, v_oldTraces_3180_, v_msg_3181_, v_resStartStop_3182_, v___y_3183_, v___y_3184_);
lean_dec(v___y_3184_);
lean_dec_ref(v___y_3183_);
lean_dec_ref(v_opts_3178_);
return v_res_3188_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1(lean_object* v_decl_3191_, lean_object* v___x_3192_, uint8_t v___x_3193_, lean_object* v___x_3194_, lean_object* v___f_3195_, lean_object* v___y_3196_, lean_object* v___y_3197_){
_start:
{
lean_object* v___y_3200_; lean_object* v_a_3201_; lean_object* v___y_3214_; lean_object* v_a_3215_; lean_object* v_toCold_3227_; lean_object* v_options_3228_; uint8_t v_hasTrace_3229_; 
v_toCold_3227_ = lean_ctor_get(v___y_3196_, 0);
v_options_3228_ = lean_ctor_get(v_toCold_3227_, 2);
v_hasTrace_3229_ = lean_ctor_get_uint8(v_options_3228_, sizeof(void*)*1);
if (v_hasTrace_3229_ == 0)
{
lean_object* v_cancelTk_x3f_3230_; lean_object* v___x_3231_; 
lean_dec_ref(v___f_3195_);
lean_dec_ref(v___x_3194_);
lean_dec(v___x_3192_);
v_cancelTk_x3f_3230_ = lean_ctor_get(v_toCold_3227_, 10);
lean_inc(v_decl_3191_);
v___x_3231_ = l_Lean_warnIfUsesSorry(v_decl_3191_, v___y_3196_, v___y_3197_);
if (lean_ptr_tag(v___x_3231_) == 0)
{
lean_object* v___x_3232_; 
lean_dec_ref_known(v___x_3231_, 1);
lean_inc(v_decl_3191_);
v___x_3232_ = l_Lean_checkTrustEvalAsAxioms(v_decl_3191_, v___y_3196_, v___y_3197_);
if (lean_ptr_tag(v___x_3232_) == 0)
{
lean_object* v___x_3233_; lean_object* v_env_3234_; lean_object* v___x_3235_; lean_object* v___x_3236_; lean_object* v___x_3237_; 
lean_dec_ref_known(v___x_3232_, 1);
v___x_3233_ = lean_st_ref_get(v___y_3197_);
v_env_3234_ = lean_ctor_get(v___x_3233_, 0);
lean_inc_ref(v_env_3234_);
lean_dec(v___x_3233_);
v___x_3235_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_3196_);
v___x_3236_ = l___private_Lean_AddDecl_0__Lean_Environment_addDeclAux(v_env_3234_, v___x_3235_, v_decl_3191_, v_cancelTk_x3f_3230_);
lean_dec_ref(v___x_3235_);
v___x_3237_ = l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___redArg(v___x_3236_, v___y_3196_, v___y_3197_);
if (lean_ptr_tag(v___x_3237_) == 0)
{
lean_object* v_a_3238_; lean_object* v___x_3239_; 
lean_dec(v_decl_3191_);
v_a_3238_ = lean_ctor_get(v___x_3237_, 0);
lean_inc(v_a_3238_);
lean_dec_ref_known(v___x_3237_, 1);
v___x_3239_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v_a_3238_, v___y_3197_);
return v___x_3239_;
}
else
{
lean_object* v_a_3240_; lean_object* v___x_3242_; uint8_t v_isShared_3243_; uint8_t v_isSharedCheck_3247_; 
v_a_3240_ = lean_ctor_get(v___x_3237_, 0);
v_isSharedCheck_3247_ = !lean_is_exclusive(v___x_3237_);
if (v_isSharedCheck_3247_ == 0)
{
v___x_3242_ = v___x_3237_;
v_isShared_3243_ = v_isSharedCheck_3247_;
goto v_resetjp_3241_;
}
else
{
lean_inc(v_a_3240_);
lean_dec(v___x_3237_);
v___x_3242_ = lean_box(0);
v_isShared_3243_ = v_isSharedCheck_3247_;
goto v_resetjp_3241_;
}
v_resetjp_3241_:
{
lean_object* v___x_3245_; 
lean_inc(v_a_3240_);
if (v_isShared_3243_ == 0)
{
v___x_3245_ = v___x_3242_;
goto v_reusejp_3244_;
}
else
{
lean_object* v_reuseFailAlloc_3246_; 
v_reuseFailAlloc_3246_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3246_, 0, v_a_3240_);
v___x_3245_ = v_reuseFailAlloc_3246_;
goto v_reusejp_3244_;
}
v_reusejp_3244_:
{
v___y_3214_ = v___x_3245_;
v_a_3215_ = v_a_3240_;
goto v___jp_3213_;
}
}
}
}
else
{
lean_dec(v_decl_3191_);
return v___x_3232_;
}
}
else
{
lean_dec(v_decl_3191_);
return v___x_3231_;
}
}
else
{
lean_object* v_cancelTk_x3f_3248_; lean_object* v_inheritedTraceOptions_3249_; lean_object* v___x_3250_; lean_object* v___x_3251_; uint8_t v___x_3252_; lean_object* v___y_3254_; lean_object* v___y_3255_; lean_object* v_a_3256_; lean_object* v___y_3269_; lean_object* v___y_3270_; lean_object* v_a_3271_; lean_object* v___y_3274_; lean_object* v___y_3275_; lean_object* v_a_3276_; lean_object* v___y_3282_; lean_object* v___y_3283_; lean_object* v_a_3284_; lean_object* v___y_3294_; lean_object* v___y_3295_; lean_object* v_a_3296_; lean_object* v___y_3299_; lean_object* v___y_3300_; lean_object* v_a_3301_; 
v_cancelTk_x3f_3248_ = lean_ctor_get(v_toCold_3227_, 10);
v_inheritedTraceOptions_3249_ = lean_ctor_get(v_toCold_3227_, 11);
v___x_3250_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0));
lean_inc(v___x_3192_);
v___x_3251_ = l_Lean_Name_append(v___x_3250_, v___x_3192_);
v___x_3252_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3249_, v_options_3228_, v___x_3251_);
lean_dec(v___x_3251_);
if (v___x_3252_ == 0)
{
lean_object* v___x_3353_; uint8_t v___x_3354_; 
v___x_3353_ = l_Lean_trace_profiler;
v___x_3354_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v_options_3228_, v___x_3353_);
if (v___x_3354_ == 0)
{
lean_object* v___x_3355_; 
lean_dec_ref(v___f_3195_);
lean_dec_ref(v___x_3194_);
lean_dec(v___x_3192_);
lean_inc(v_decl_3191_);
v___x_3355_ = l_Lean_warnIfUsesSorry(v_decl_3191_, v___y_3196_, v___y_3197_);
if (lean_ptr_tag(v___x_3355_) == 0)
{
lean_object* v___x_3356_; 
lean_dec_ref_known(v___x_3355_, 1);
lean_inc(v_decl_3191_);
v___x_3356_ = l_Lean_checkTrustEvalAsAxioms(v_decl_3191_, v___y_3196_, v___y_3197_);
if (lean_ptr_tag(v___x_3356_) == 0)
{
lean_object* v___x_3357_; lean_object* v_env_3358_; lean_object* v___x_3359_; lean_object* v___x_3360_; lean_object* v___x_3361_; 
lean_dec_ref_known(v___x_3356_, 1);
v___x_3357_ = lean_st_ref_get(v___y_3197_);
v_env_3358_ = lean_ctor_get(v___x_3357_, 0);
lean_inc_ref(v_env_3358_);
lean_dec(v___x_3357_);
v___x_3359_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_3196_);
v___x_3360_ = l___private_Lean_AddDecl_0__Lean_Environment_addDeclAux(v_env_3358_, v___x_3359_, v_decl_3191_, v_cancelTk_x3f_3248_);
lean_dec_ref(v___x_3359_);
v___x_3361_ = l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___redArg(v___x_3360_, v___y_3196_, v___y_3197_);
if (lean_ptr_tag(v___x_3361_) == 0)
{
lean_object* v_a_3362_; lean_object* v___x_3363_; 
lean_dec(v_decl_3191_);
v_a_3362_ = lean_ctor_get(v___x_3361_, 0);
lean_inc(v_a_3362_);
lean_dec_ref_known(v___x_3361_, 1);
v___x_3363_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v_a_3362_, v___y_3197_);
return v___x_3363_;
}
else
{
lean_object* v_a_3364_; lean_object* v___x_3366_; uint8_t v_isShared_3367_; uint8_t v_isSharedCheck_3371_; 
v_a_3364_ = lean_ctor_get(v___x_3361_, 0);
v_isSharedCheck_3371_ = !lean_is_exclusive(v___x_3361_);
if (v_isSharedCheck_3371_ == 0)
{
v___x_3366_ = v___x_3361_;
v_isShared_3367_ = v_isSharedCheck_3371_;
goto v_resetjp_3365_;
}
else
{
lean_inc(v_a_3364_);
lean_dec(v___x_3361_);
v___x_3366_ = lean_box(0);
v_isShared_3367_ = v_isSharedCheck_3371_;
goto v_resetjp_3365_;
}
v_resetjp_3365_:
{
lean_object* v___x_3369_; 
lean_inc(v_a_3364_);
if (v_isShared_3367_ == 0)
{
v___x_3369_ = v___x_3366_;
goto v_reusejp_3368_;
}
else
{
lean_object* v_reuseFailAlloc_3370_; 
v_reuseFailAlloc_3370_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3370_, 0, v_a_3364_);
v___x_3369_ = v_reuseFailAlloc_3370_;
goto v_reusejp_3368_;
}
v_reusejp_3368_:
{
v___y_3200_ = v___x_3369_;
v_a_3201_ = v_a_3364_;
goto v___jp_3199_;
}
}
}
}
else
{
lean_dec(v_decl_3191_);
return v___x_3356_;
}
}
else
{
lean_dec(v_decl_3191_);
return v___x_3355_;
}
}
else
{
goto v___jp_3306_;
}
}
else
{
goto v___jp_3306_;
}
v___jp_3253_:
{
lean_object* v___x_3257_; double v___x_3258_; double v___x_3259_; double v___x_3260_; double v___x_3261_; double v___x_3262_; lean_object* v___x_3263_; lean_object* v___x_3264_; lean_object* v___x_3265_; lean_object* v___x_3266_; lean_object* v___x_3267_; 
v___x_3257_ = lean_io_mono_nanos_now();
v___x_3258_ = lean_float_of_nat(v___y_3255_);
lean_dec(v___y_3255_);
v___x_3259_ = lean_float_of_bits(4741671816366391296ULL);
v___x_3260_ = lean_float_div(v___x_3258_, v___x_3259_);
v___x_3261_ = lean_float_of_nat(v___x_3257_);
lean_dec(v___x_3257_);
v___x_3262_ = lean_float_div(v___x_3261_, v___x_3259_);
v___x_3263_ = lean_box_float(v___x_3260_);
v___x_3264_ = lean_box_float(v___x_3262_);
v___x_3265_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3265_, 0, v___x_3263_);
lean_ctor_set(v___x_3265_, 1, v___x_3264_);
v___x_3266_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3266_, 0, v_a_3256_);
lean_ctor_set(v___x_3266_, 1, v___x_3265_);
v___x_3267_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2(v___x_3192_, v___x_3193_, v___x_3194_, v_options_3228_, v___x_3252_, v___y_3254_, v___f_3195_, v___x_3266_, v___y_3196_, v___y_3197_);
return v___x_3267_;
}
v___jp_3268_:
{
lean_object* v___x_3272_; 
v___x_3272_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3272_, 0, v_a_3271_);
v___y_3254_ = v___y_3270_;
v___y_3255_ = v___y_3269_;
v_a_3256_ = v___x_3272_;
goto v___jp_3253_;
}
v___jp_3273_:
{
uint8_t v___x_3277_; 
v___x_3277_ = l_Lean_Exception_isInterrupt(v_a_3276_);
if (v___x_3277_ == 0)
{
uint8_t v___x_3278_; 
lean_inc_ref(v_a_3276_);
v___x_3278_ = l_Lean_Exception_isRuntime(v_a_3276_);
if (v___x_3278_ == 0)
{
lean_object* v___x_3279_; 
v___x_3279_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom(v_decl_3191_, v___y_3196_, v___y_3197_);
if (lean_ptr_tag(v___x_3279_) == 0)
{
lean_dec_ref_known(v___x_3279_, 1);
v___y_3269_ = v___y_3275_;
v___y_3270_ = v___y_3274_;
v_a_3271_ = v_a_3276_;
goto v___jp_3268_;
}
else
{
lean_object* v_a_3280_; 
lean_dec_ref(v_a_3276_);
v_a_3280_ = lean_ctor_get(v___x_3279_, 0);
lean_inc(v_a_3280_);
lean_dec_ref_known(v___x_3279_, 1);
v___y_3269_ = v___y_3275_;
v___y_3270_ = v___y_3274_;
v_a_3271_ = v_a_3280_;
goto v___jp_3268_;
}
}
else
{
lean_dec(v_decl_3191_);
v___y_3269_ = v___y_3275_;
v___y_3270_ = v___y_3274_;
v_a_3271_ = v_a_3276_;
goto v___jp_3268_;
}
}
else
{
lean_dec(v_decl_3191_);
v___y_3269_ = v___y_3275_;
v___y_3270_ = v___y_3274_;
v_a_3271_ = v_a_3276_;
goto v___jp_3268_;
}
}
v___jp_3281_:
{
lean_object* v___x_3285_; double v___x_3286_; double v___x_3287_; lean_object* v___x_3288_; lean_object* v___x_3289_; lean_object* v___x_3290_; lean_object* v___x_3291_; lean_object* v___x_3292_; 
v___x_3285_ = lean_io_get_num_heartbeats();
v___x_3286_ = lean_float_of_nat(v___y_3283_);
lean_dec(v___y_3283_);
v___x_3287_ = lean_float_of_nat(v___x_3285_);
lean_dec(v___x_3285_);
v___x_3288_ = lean_box_float(v___x_3286_);
v___x_3289_ = lean_box_float(v___x_3287_);
v___x_3290_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3290_, 0, v___x_3288_);
lean_ctor_set(v___x_3290_, 1, v___x_3289_);
v___x_3291_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3291_, 0, v_a_3284_);
lean_ctor_set(v___x_3291_, 1, v___x_3290_);
v___x_3292_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2(v___x_3192_, v___x_3193_, v___x_3194_, v_options_3228_, v___x_3252_, v___y_3282_, v___f_3195_, v___x_3291_, v___y_3196_, v___y_3197_);
return v___x_3292_;
}
v___jp_3293_:
{
lean_object* v___x_3297_; 
v___x_3297_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3297_, 0, v_a_3296_);
v___y_3282_ = v___y_3294_;
v___y_3283_ = v___y_3295_;
v_a_3284_ = v___x_3297_;
goto v___jp_3281_;
}
v___jp_3298_:
{
uint8_t v___x_3302_; 
v___x_3302_ = l_Lean_Exception_isInterrupt(v_a_3301_);
if (v___x_3302_ == 0)
{
uint8_t v___x_3303_; 
lean_inc_ref(v_a_3301_);
v___x_3303_ = l_Lean_Exception_isRuntime(v_a_3301_);
if (v___x_3303_ == 0)
{
lean_object* v___x_3304_; 
v___x_3304_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom(v_decl_3191_, v___y_3196_, v___y_3197_);
if (lean_ptr_tag(v___x_3304_) == 0)
{
lean_dec_ref_known(v___x_3304_, 1);
v___y_3294_ = v___y_3299_;
v___y_3295_ = v___y_3300_;
v_a_3296_ = v_a_3301_;
goto v___jp_3293_;
}
else
{
lean_object* v_a_3305_; 
lean_dec_ref(v_a_3301_);
v_a_3305_ = lean_ctor_get(v___x_3304_, 0);
lean_inc(v_a_3305_);
lean_dec_ref_known(v___x_3304_, 1);
v___y_3294_ = v___y_3299_;
v___y_3295_ = v___y_3300_;
v_a_3296_ = v_a_3305_;
goto v___jp_3293_;
}
}
else
{
lean_dec(v_decl_3191_);
v___y_3294_ = v___y_3299_;
v___y_3295_ = v___y_3300_;
v_a_3296_ = v_a_3301_;
goto v___jp_3293_;
}
}
else
{
lean_dec(v_decl_3191_);
v___y_3294_ = v___y_3299_;
v___y_3295_ = v___y_3300_;
v_a_3296_ = v_a_3301_;
goto v___jp_3293_;
}
}
v___jp_3306_:
{
lean_object* v___x_3307_; lean_object* v_a_3308_; lean_object* v___x_3309_; uint8_t v___x_3310_; 
v___x_3307_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg(v___y_3197_);
v_a_3308_ = lean_ctor_get(v___x_3307_, 0);
lean_inc(v_a_3308_);
lean_dec_ref(v___x_3307_);
v___x_3309_ = l_Lean_trace_profiler_useHeartbeats;
v___x_3310_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v_options_3228_, v___x_3309_);
if (v___x_3310_ == 0)
{
lean_object* v___x_3311_; lean_object* v___x_3312_; 
v___x_3311_ = lean_io_mono_nanos_now();
lean_inc(v_decl_3191_);
v___x_3312_ = l_Lean_warnIfUsesSorry(v_decl_3191_, v___y_3196_, v___y_3197_);
if (lean_ptr_tag(v___x_3312_) == 0)
{
lean_object* v___x_3313_; 
lean_dec_ref_known(v___x_3312_, 1);
lean_inc(v_decl_3191_);
v___x_3313_ = l_Lean_checkTrustEvalAsAxioms(v_decl_3191_, v___y_3196_, v___y_3197_);
if (lean_ptr_tag(v___x_3313_) == 0)
{
lean_object* v___x_3314_; lean_object* v_env_3315_; lean_object* v___x_3316_; lean_object* v___x_3317_; lean_object* v___x_3318_; 
lean_dec_ref_known(v___x_3313_, 1);
v___x_3314_ = lean_st_ref_get(v___y_3197_);
v_env_3315_ = lean_ctor_get(v___x_3314_, 0);
lean_inc_ref(v_env_3315_);
lean_dec(v___x_3314_);
v___x_3316_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_3196_);
v___x_3317_ = l___private_Lean_AddDecl_0__Lean_Environment_addDeclAux(v_env_3315_, v___x_3316_, v_decl_3191_, v_cancelTk_x3f_3248_);
lean_dec_ref(v___x_3316_);
v___x_3318_ = l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___redArg(v___x_3317_, v___y_3196_, v___y_3197_);
if (lean_ptr_tag(v___x_3318_) == 0)
{
lean_object* v_a_3319_; lean_object* v___x_3320_; lean_object* v_a_3321_; lean_object* v___x_3323_; uint8_t v_isShared_3324_; uint8_t v_isSharedCheck_3328_; 
lean_dec(v_decl_3191_);
v_a_3319_ = lean_ctor_get(v___x_3318_, 0);
lean_inc(v_a_3319_);
lean_dec_ref_known(v___x_3318_, 1);
v___x_3320_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v_a_3319_, v___y_3197_);
v_a_3321_ = lean_ctor_get(v___x_3320_, 0);
v_isSharedCheck_3328_ = !lean_is_exclusive(v___x_3320_);
if (v_isSharedCheck_3328_ == 0)
{
v___x_3323_ = v___x_3320_;
v_isShared_3324_ = v_isSharedCheck_3328_;
goto v_resetjp_3322_;
}
else
{
lean_inc(v_a_3321_);
lean_dec(v___x_3320_);
v___x_3323_ = lean_box(0);
v_isShared_3324_ = v_isSharedCheck_3328_;
goto v_resetjp_3322_;
}
v_resetjp_3322_:
{
lean_object* v___x_3326_; 
if (v_isShared_3324_ == 0)
{
lean_ctor_set_tag(v___x_3323_, 1);
v___x_3326_ = v___x_3323_;
goto v_reusejp_3325_;
}
else
{
lean_object* v_reuseFailAlloc_3327_; 
v_reuseFailAlloc_3327_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3327_, 0, v_a_3321_);
v___x_3326_ = v_reuseFailAlloc_3327_;
goto v_reusejp_3325_;
}
v_reusejp_3325_:
{
v___y_3254_ = v_a_3308_;
v___y_3255_ = v___x_3311_;
v_a_3256_ = v___x_3326_;
goto v___jp_3253_;
}
}
}
else
{
lean_object* v_a_3329_; 
v_a_3329_ = lean_ctor_get(v___x_3318_, 0);
lean_inc(v_a_3329_);
lean_dec_ref_known(v___x_3318_, 1);
v___y_3274_ = v_a_3308_;
v___y_3275_ = v___x_3311_;
v_a_3276_ = v_a_3329_;
goto v___jp_3273_;
}
}
else
{
lean_object* v_a_3330_; 
lean_dec(v_decl_3191_);
v_a_3330_ = lean_ctor_get(v___x_3313_, 0);
lean_inc(v_a_3330_);
lean_dec_ref_known(v___x_3313_, 1);
v___y_3269_ = v___x_3311_;
v___y_3270_ = v_a_3308_;
v_a_3271_ = v_a_3330_;
goto v___jp_3268_;
}
}
else
{
lean_object* v_a_3331_; 
lean_dec(v_decl_3191_);
v_a_3331_ = lean_ctor_get(v___x_3312_, 0);
lean_inc(v_a_3331_);
lean_dec_ref_known(v___x_3312_, 1);
v___y_3269_ = v___x_3311_;
v___y_3270_ = v_a_3308_;
v_a_3271_ = v_a_3331_;
goto v___jp_3268_;
}
}
else
{
lean_object* v___x_3332_; lean_object* v___x_3333_; 
v___x_3332_ = lean_io_get_num_heartbeats();
lean_inc(v_decl_3191_);
v___x_3333_ = l_Lean_warnIfUsesSorry(v_decl_3191_, v___y_3196_, v___y_3197_);
if (lean_ptr_tag(v___x_3333_) == 0)
{
lean_object* v___x_3334_; 
lean_dec_ref_known(v___x_3333_, 1);
lean_inc(v_decl_3191_);
v___x_3334_ = l_Lean_checkTrustEvalAsAxioms(v_decl_3191_, v___y_3196_, v___y_3197_);
if (lean_ptr_tag(v___x_3334_) == 0)
{
lean_object* v___x_3335_; lean_object* v_env_3336_; lean_object* v___x_3337_; lean_object* v___x_3338_; lean_object* v___x_3339_; 
lean_dec_ref_known(v___x_3334_, 1);
v___x_3335_ = lean_st_ref_get(v___y_3197_);
v_env_3336_ = lean_ctor_get(v___x_3335_, 0);
lean_inc_ref(v_env_3336_);
lean_dec(v___x_3335_);
v___x_3337_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_3196_);
v___x_3338_ = l___private_Lean_AddDecl_0__Lean_Environment_addDeclAux(v_env_3336_, v___x_3337_, v_decl_3191_, v_cancelTk_x3f_3248_);
lean_dec_ref(v___x_3337_);
v___x_3339_ = l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___redArg(v___x_3338_, v___y_3196_, v___y_3197_);
if (lean_ptr_tag(v___x_3339_) == 0)
{
lean_object* v_a_3340_; lean_object* v___x_3341_; lean_object* v_a_3342_; lean_object* v___x_3344_; uint8_t v_isShared_3345_; uint8_t v_isSharedCheck_3349_; 
lean_dec(v_decl_3191_);
v_a_3340_ = lean_ctor_get(v___x_3339_, 0);
lean_inc(v_a_3340_);
lean_dec_ref_known(v___x_3339_, 1);
v___x_3341_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v_a_3340_, v___y_3197_);
v_a_3342_ = lean_ctor_get(v___x_3341_, 0);
v_isSharedCheck_3349_ = !lean_is_exclusive(v___x_3341_);
if (v_isSharedCheck_3349_ == 0)
{
v___x_3344_ = v___x_3341_;
v_isShared_3345_ = v_isSharedCheck_3349_;
goto v_resetjp_3343_;
}
else
{
lean_inc(v_a_3342_);
lean_dec(v___x_3341_);
v___x_3344_ = lean_box(0);
v_isShared_3345_ = v_isSharedCheck_3349_;
goto v_resetjp_3343_;
}
v_resetjp_3343_:
{
lean_object* v___x_3347_; 
if (v_isShared_3345_ == 0)
{
lean_ctor_set_tag(v___x_3344_, 1);
v___x_3347_ = v___x_3344_;
goto v_reusejp_3346_;
}
else
{
lean_object* v_reuseFailAlloc_3348_; 
v_reuseFailAlloc_3348_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3348_, 0, v_a_3342_);
v___x_3347_ = v_reuseFailAlloc_3348_;
goto v_reusejp_3346_;
}
v_reusejp_3346_:
{
v___y_3282_ = v_a_3308_;
v___y_3283_ = v___x_3332_;
v_a_3284_ = v___x_3347_;
goto v___jp_3281_;
}
}
}
else
{
lean_object* v_a_3350_; 
v_a_3350_ = lean_ctor_get(v___x_3339_, 0);
lean_inc(v_a_3350_);
lean_dec_ref_known(v___x_3339_, 1);
v___y_3299_ = v_a_3308_;
v___y_3300_ = v___x_3332_;
v_a_3301_ = v_a_3350_;
goto v___jp_3298_;
}
}
else
{
lean_object* v_a_3351_; 
lean_dec(v_decl_3191_);
v_a_3351_ = lean_ctor_get(v___x_3334_, 0);
lean_inc(v_a_3351_);
lean_dec_ref_known(v___x_3334_, 1);
v___y_3294_ = v_a_3308_;
v___y_3295_ = v___x_3332_;
v_a_3296_ = v_a_3351_;
goto v___jp_3293_;
}
}
else
{
lean_object* v_a_3352_; 
lean_dec(v_decl_3191_);
v_a_3352_ = lean_ctor_get(v___x_3333_, 0);
lean_inc(v_a_3352_);
lean_dec_ref_known(v___x_3333_, 1);
v___y_3294_ = v_a_3308_;
v___y_3295_ = v___x_3332_;
v_a_3296_ = v_a_3352_;
goto v___jp_3293_;
}
}
}
}
v___jp_3199_:
{
uint8_t v___x_3202_; 
v___x_3202_ = l_Lean_Exception_isInterrupt(v_a_3201_);
if (v___x_3202_ == 0)
{
uint8_t v___x_3203_; 
lean_inc_ref(v_a_3201_);
v___x_3203_ = l_Lean_Exception_isRuntime(v_a_3201_);
if (v___x_3203_ == 0)
{
lean_object* v___x_3204_; 
lean_dec_ref(v___y_3200_);
v___x_3204_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom(v_decl_3191_, v___y_3196_, v___y_3197_);
if (lean_ptr_tag(v___x_3204_) == 0)
{
lean_object* v___x_3206_; uint8_t v_isShared_3207_; uint8_t v_isSharedCheck_3211_; 
v_isSharedCheck_3211_ = !lean_is_exclusive(v___x_3204_);
if (v_isSharedCheck_3211_ == 0)
{
lean_object* v_unused_3212_; 
v_unused_3212_ = lean_ctor_get(v___x_3204_, 0);
lean_dec(v_unused_3212_);
v___x_3206_ = v___x_3204_;
v_isShared_3207_ = v_isSharedCheck_3211_;
goto v_resetjp_3205_;
}
else
{
lean_dec(v___x_3204_);
v___x_3206_ = lean_box(0);
v_isShared_3207_ = v_isSharedCheck_3211_;
goto v_resetjp_3205_;
}
v_resetjp_3205_:
{
lean_object* v___x_3209_; 
if (v_isShared_3207_ == 0)
{
lean_ctor_set_tag(v___x_3206_, 1);
lean_ctor_set(v___x_3206_, 0, v_a_3201_);
v___x_3209_ = v___x_3206_;
goto v_reusejp_3208_;
}
else
{
lean_object* v_reuseFailAlloc_3210_; 
v_reuseFailAlloc_3210_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3210_, 0, v_a_3201_);
v___x_3209_ = v_reuseFailAlloc_3210_;
goto v_reusejp_3208_;
}
v_reusejp_3208_:
{
return v___x_3209_;
}
}
}
else
{
lean_dec_ref(v_a_3201_);
return v___x_3204_;
}
}
else
{
lean_dec_ref(v_a_3201_);
lean_dec(v_decl_3191_);
return v___y_3200_;
}
}
else
{
lean_dec_ref(v_a_3201_);
lean_dec(v_decl_3191_);
return v___y_3200_;
}
}
v___jp_3213_:
{
uint8_t v___x_3216_; 
v___x_3216_ = l_Lean_Exception_isInterrupt(v_a_3215_);
if (v___x_3216_ == 0)
{
uint8_t v___x_3217_; 
lean_inc_ref(v_a_3215_);
v___x_3217_ = l_Lean_Exception_isRuntime(v_a_3215_);
if (v___x_3217_ == 0)
{
lean_object* v___x_3218_; 
lean_dec_ref(v___y_3214_);
v___x_3218_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom(v_decl_3191_, v___y_3196_, v___y_3197_);
if (lean_ptr_tag(v___x_3218_) == 0)
{
lean_object* v___x_3220_; uint8_t v_isShared_3221_; uint8_t v_isSharedCheck_3225_; 
v_isSharedCheck_3225_ = !lean_is_exclusive(v___x_3218_);
if (v_isSharedCheck_3225_ == 0)
{
lean_object* v_unused_3226_; 
v_unused_3226_ = lean_ctor_get(v___x_3218_, 0);
lean_dec(v_unused_3226_);
v___x_3220_ = v___x_3218_;
v_isShared_3221_ = v_isSharedCheck_3225_;
goto v_resetjp_3219_;
}
else
{
lean_dec(v___x_3218_);
v___x_3220_ = lean_box(0);
v_isShared_3221_ = v_isSharedCheck_3225_;
goto v_resetjp_3219_;
}
v_resetjp_3219_:
{
lean_object* v___x_3223_; 
if (v_isShared_3221_ == 0)
{
lean_ctor_set_tag(v___x_3220_, 1);
lean_ctor_set(v___x_3220_, 0, v_a_3215_);
v___x_3223_ = v___x_3220_;
goto v_reusejp_3222_;
}
else
{
lean_object* v_reuseFailAlloc_3224_; 
v_reuseFailAlloc_3224_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3224_, 0, v_a_3215_);
v___x_3223_ = v_reuseFailAlloc_3224_;
goto v_reusejp_3222_;
}
v_reusejp_3222_:
{
return v___x_3223_;
}
}
}
else
{
lean_dec_ref(v_a_3215_);
return v___x_3218_;
}
}
else
{
lean_dec_ref(v_a_3215_);
lean_dec(v_decl_3191_);
return v___y_3214_;
}
}
else
{
lean_dec_ref(v_a_3215_);
lean_dec(v_decl_3191_);
return v___y_3214_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___boxed(lean_object* v_decl_3372_, lean_object* v___x_3373_, lean_object* v___x_3374_, lean_object* v___x_3375_, lean_object* v___f_3376_, lean_object* v___y_3377_, lean_object* v___y_3378_, lean_object* v___y_3379_){
_start:
{
uint8_t v___x_7310__boxed_3380_; lean_object* v_res_3381_; 
v___x_7310__boxed_3380_ = lean_unbox(v___x_3374_);
v_res_3381_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1(v_decl_3372_, v___x_3373_, v___x_7310__boxed_3380_, v___x_3375_, v___f_3376_, v___y_3377_, v___y_3378_);
lean_dec(v___y_3378_);
lean_dec_ref(v___y_3377_);
return v_res_3381_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(lean_object* v_decl_3386_, lean_object* v_a_3387_, lean_object* v_a_3388_){
_start:
{
lean_object* v___f_3390_; lean_object* v___x_3391_; lean_object* v___x_3392_; lean_object* v___x_3393_; uint8_t v___x_3394_; lean_object* v___x_3395_; lean_object* v___x_3396_; lean_object* v___f_3397_; lean_object* v___x_3398_; lean_object* v___x_3399_; 
lean_inc(v_decl_3386_);
v___f_3390_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__0___boxed), 5, 1);
lean_closure_set(v___f_3390_, 0, v_decl_3386_);
v___x_3391_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_3387_);
v___x_3392_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___closed__0));
v___x_3393_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___closed__2));
v___x_3394_ = 1;
v___x_3395_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___closed__0));
v___x_3396_ = lean_box(v___x_3394_);
v___f_3397_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___boxed), 8, 5);
lean_closure_set(v___f_3397_, 0, v_decl_3386_);
lean_closure_set(v___f_3397_, 1, v___x_3393_);
lean_closure_set(v___f_3397_, 2, v___x_3396_);
lean_closure_set(v___f_3397_, 3, v___x_3395_);
lean_closure_set(v___f_3397_, 4, v___f_3390_);
v___x_3398_ = lean_box(0);
v___x_3399_ = l_Lean_profileitM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__3___redArg(v___x_3392_, v___x_3391_, v___f_3397_, v___x_3398_, v_a_3387_, v_a_3388_);
lean_dec_ref(v___x_3391_);
return v___x_3399_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___boxed(lean_object* v_decl_3400_, lean_object* v_a_3401_, lean_object* v_a_3402_, lean_object* v_a_3403_){
_start:
{
lean_object* v_res_3404_; 
v_res_3404_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_3400_, v_a_3401_, v_a_3402_);
lean_dec(v_a_3402_);
lean_dec_ref(v_a_3401_);
return v_res_3404_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__3(lean_object* v_00_u03b1_3405_, lean_object* v_x_3406_, lean_object* v___y_3407_, lean_object* v___y_3408_){
_start:
{
lean_object* v___x_3410_; 
v___x_3410_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__3___redArg(v_x_3406_);
return v___x_3410_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__3___boxed(lean_object* v_00_u03b1_3411_, lean_object* v_x_3412_, lean_object* v___y_3413_, lean_object* v___y_3414_, lean_object* v___y_3415_){
_start:
{
lean_object* v_res_3416_; 
v_res_3416_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__3(v_00_u03b1_3411_, v_x_3412_, v___y_3413_, v___y_3414_);
lean_dec(v___y_3414_);
lean_dec_ref(v___y_3413_);
return v_res_3416_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__0(lean_object* v___y_3417_, lean_object* v_a_3418_, lean_object* v_ref_3419_, lean_object* v_a_x3f_3420_){
_start:
{
lean_object* v___x_3422_; lean_object* v_env_3423_; lean_object* v___x_3424_; 
v___x_3422_ = lean_st_ref_get(v___y_3417_);
v_env_3423_ = lean_ctor_get(v___x_3422_, 0);
lean_inc_ref(v_env_3423_);
lean_dec(v___x_3422_);
v___x_3424_ = l_Lean_Environment_AddConstAsyncResult_commitCheckEnv(v_a_3418_, v_env_3423_);
if (lean_ptr_tag(v___x_3424_) == 0)
{
lean_object* v_a_3425_; lean_object* v___x_3427_; uint8_t v_isShared_3428_; uint8_t v_isSharedCheck_3432_; 
lean_dec(v_ref_3419_);
v_a_3425_ = lean_ctor_get(v___x_3424_, 0);
v_isSharedCheck_3432_ = !lean_is_exclusive(v___x_3424_);
if (v_isSharedCheck_3432_ == 0)
{
v___x_3427_ = v___x_3424_;
v_isShared_3428_ = v_isSharedCheck_3432_;
goto v_resetjp_3426_;
}
else
{
lean_inc(v_a_3425_);
lean_dec(v___x_3424_);
v___x_3427_ = lean_box(0);
v_isShared_3428_ = v_isSharedCheck_3432_;
goto v_resetjp_3426_;
}
v_resetjp_3426_:
{
lean_object* v___x_3430_; 
if (v_isShared_3428_ == 0)
{
v___x_3430_ = v___x_3427_;
goto v_reusejp_3429_;
}
else
{
lean_object* v_reuseFailAlloc_3431_; 
v_reuseFailAlloc_3431_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3431_, 0, v_a_3425_);
v___x_3430_ = v_reuseFailAlloc_3431_;
goto v_reusejp_3429_;
}
v_reusejp_3429_:
{
return v___x_3430_;
}
}
}
else
{
lean_object* v_a_3433_; lean_object* v___x_3435_; uint8_t v_isShared_3436_; uint8_t v_isSharedCheck_3444_; 
v_a_3433_ = lean_ctor_get(v___x_3424_, 0);
v_isSharedCheck_3444_ = !lean_is_exclusive(v___x_3424_);
if (v_isSharedCheck_3444_ == 0)
{
v___x_3435_ = v___x_3424_;
v_isShared_3436_ = v_isSharedCheck_3444_;
goto v_resetjp_3434_;
}
else
{
lean_inc(v_a_3433_);
lean_dec(v___x_3424_);
v___x_3435_ = lean_box(0);
v_isShared_3436_ = v_isSharedCheck_3444_;
goto v_resetjp_3434_;
}
v_resetjp_3434_:
{
lean_object* v___x_3437_; lean_object* v___x_3438_; lean_object* v___x_3439_; lean_object* v___x_3440_; lean_object* v___x_3442_; 
v___x_3437_ = lean_io_error_to_string(v_a_3433_);
v___x_3438_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3438_, 0, v___x_3437_);
v___x_3439_ = l_Lean_MessageData_ofFormat(v___x_3438_);
v___x_3440_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3440_, 0, v_ref_3419_);
lean_ctor_set(v___x_3440_, 1, v___x_3439_);
if (v_isShared_3436_ == 0)
{
lean_ctor_set(v___x_3435_, 0, v___x_3440_);
v___x_3442_ = v___x_3435_;
goto v_reusejp_3441_;
}
else
{
lean_object* v_reuseFailAlloc_3443_; 
v_reuseFailAlloc_3443_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3443_, 0, v___x_3440_);
v___x_3442_ = v_reuseFailAlloc_3443_;
goto v_reusejp_3441_;
}
v_reusejp_3441_:
{
return v___x_3442_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__0___boxed(lean_object* v___y_3445_, lean_object* v_a_3446_, lean_object* v_ref_3447_, lean_object* v_a_x3f_3448_, lean_object* v___y_3449_){
_start:
{
lean_object* v_res_3450_; 
v_res_3450_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__0(v___y_3445_, v_a_3446_, v_ref_3447_, v_a_x3f_3448_);
lean_dec(v_a_x3f_3448_);
lean_dec(v___y_3445_);
return v_res_3450_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__1(lean_object* v___y_3451_, lean_object* v___y_3452_, lean_object* v_a_3453_, lean_object* v_a_x3f_3454_){
_start:
{
lean_object* v___x_3456_; lean_object* v_env_3457_; lean_object* v_ref_3458_; lean_object* v___x_3459_; 
v___x_3456_ = lean_st_ref_get(v___y_3451_);
v_env_3457_ = lean_ctor_get(v___x_3456_, 0);
lean_inc_ref(v_env_3457_);
lean_dec(v___x_3456_);
v_ref_3458_ = lean_ctor_get(v___y_3452_, 2);
v___x_3459_ = l_Lean_Environment_AddConstAsyncResult_commitCheckEnv(v_a_3453_, v_env_3457_);
if (lean_ptr_tag(v___x_3459_) == 0)
{
lean_object* v_a_3460_; lean_object* v___x_3462_; uint8_t v_isShared_3463_; uint8_t v_isSharedCheck_3467_; 
v_a_3460_ = lean_ctor_get(v___x_3459_, 0);
v_isSharedCheck_3467_ = !lean_is_exclusive(v___x_3459_);
if (v_isSharedCheck_3467_ == 0)
{
v___x_3462_ = v___x_3459_;
v_isShared_3463_ = v_isSharedCheck_3467_;
goto v_resetjp_3461_;
}
else
{
lean_inc(v_a_3460_);
lean_dec(v___x_3459_);
v___x_3462_ = lean_box(0);
v_isShared_3463_ = v_isSharedCheck_3467_;
goto v_resetjp_3461_;
}
v_resetjp_3461_:
{
lean_object* v___x_3465_; 
if (v_isShared_3463_ == 0)
{
v___x_3465_ = v___x_3462_;
goto v_reusejp_3464_;
}
else
{
lean_object* v_reuseFailAlloc_3466_; 
v_reuseFailAlloc_3466_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3466_, 0, v_a_3460_);
v___x_3465_ = v_reuseFailAlloc_3466_;
goto v_reusejp_3464_;
}
v_reusejp_3464_:
{
return v___x_3465_;
}
}
}
else
{
lean_object* v_a_3468_; lean_object* v___x_3470_; uint8_t v_isShared_3471_; uint8_t v_isSharedCheck_3479_; 
v_a_3468_ = lean_ctor_get(v___x_3459_, 0);
v_isSharedCheck_3479_ = !lean_is_exclusive(v___x_3459_);
if (v_isSharedCheck_3479_ == 0)
{
v___x_3470_ = v___x_3459_;
v_isShared_3471_ = v_isSharedCheck_3479_;
goto v_resetjp_3469_;
}
else
{
lean_inc(v_a_3468_);
lean_dec(v___x_3459_);
v___x_3470_ = lean_box(0);
v_isShared_3471_ = v_isSharedCheck_3479_;
goto v_resetjp_3469_;
}
v_resetjp_3469_:
{
lean_object* v___x_3472_; lean_object* v___x_3473_; lean_object* v___x_3474_; lean_object* v___x_3475_; lean_object* v___x_3477_; 
v___x_3472_ = lean_io_error_to_string(v_a_3468_);
v___x_3473_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3473_, 0, v___x_3472_);
v___x_3474_ = l_Lean_MessageData_ofFormat(v___x_3473_);
lean_inc(v_ref_3458_);
v___x_3475_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3475_, 0, v_ref_3458_);
lean_ctor_set(v___x_3475_, 1, v___x_3474_);
if (v_isShared_3471_ == 0)
{
lean_ctor_set(v___x_3470_, 0, v___x_3475_);
v___x_3477_ = v___x_3470_;
goto v_reusejp_3476_;
}
else
{
lean_object* v_reuseFailAlloc_3478_; 
v_reuseFailAlloc_3478_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3478_, 0, v___x_3475_);
v___x_3477_ = v_reuseFailAlloc_3478_;
goto v_reusejp_3476_;
}
v_reusejp_3476_:
{
return v___x_3477_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__1___boxed(lean_object* v___y_3480_, lean_object* v___y_3481_, lean_object* v_a_3482_, lean_object* v_a_x3f_3483_, lean_object* v___y_3484_){
_start:
{
lean_object* v_res_3485_; 
v_res_3485_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__1(v___y_3480_, v___y_3481_, v_a_3482_, v_a_x3f_3483_);
lean_dec(v_a_x3f_3483_);
lean_dec_ref(v___y_3481_);
lean_dec(v___y_3480_);
return v_res_3485_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__2(lean_object* v_a_3486_, lean_object* v_asyncEnv_3487_, lean_object* v_decl_3488_, lean_object* v_x_3489_, lean_object* v___y_3490_, lean_object* v___y_3491_){
_start:
{
lean_object* v___x_3493_; lean_object* v_r_3494_; 
v___x_3493_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v_asyncEnv_3487_, v___y_3491_);
lean_dec_ref(v___x_3493_);
v_r_3494_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_3488_, v___y_3490_, v___y_3491_);
if (lean_ptr_tag(v_r_3494_) == 0)
{
lean_object* v_a_3495_; lean_object* v___x_3497_; uint8_t v_isShared_3498_; uint8_t v_isSharedCheck_3511_; 
v_a_3495_ = lean_ctor_get(v_r_3494_, 0);
v_isSharedCheck_3511_ = !lean_is_exclusive(v_r_3494_);
if (v_isSharedCheck_3511_ == 0)
{
v___x_3497_ = v_r_3494_;
v_isShared_3498_ = v_isSharedCheck_3511_;
goto v_resetjp_3496_;
}
else
{
lean_inc(v_a_3495_);
lean_dec(v_r_3494_);
v___x_3497_ = lean_box(0);
v_isShared_3498_ = v_isSharedCheck_3511_;
goto v_resetjp_3496_;
}
v_resetjp_3496_:
{
lean_object* v___x_3500_; 
lean_inc(v_a_3495_);
if (v_isShared_3498_ == 0)
{
lean_ctor_set_tag(v___x_3497_, 1);
v___x_3500_ = v___x_3497_;
goto v_reusejp_3499_;
}
else
{
lean_object* v_reuseFailAlloc_3510_; 
v_reuseFailAlloc_3510_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3510_, 0, v_a_3495_);
v___x_3500_ = v_reuseFailAlloc_3510_;
goto v_reusejp_3499_;
}
v_reusejp_3499_:
{
lean_object* v___x_3501_; 
v___x_3501_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__1(v___y_3491_, v___y_3490_, v_a_3486_, v___x_3500_);
lean_dec_ref(v___x_3500_);
if (lean_ptr_tag(v___x_3501_) == 0)
{
lean_object* v___x_3503_; uint8_t v_isShared_3504_; uint8_t v_isSharedCheck_3508_; 
v_isSharedCheck_3508_ = !lean_is_exclusive(v___x_3501_);
if (v_isSharedCheck_3508_ == 0)
{
lean_object* v_unused_3509_; 
v_unused_3509_ = lean_ctor_get(v___x_3501_, 0);
lean_dec(v_unused_3509_);
v___x_3503_ = v___x_3501_;
v_isShared_3504_ = v_isSharedCheck_3508_;
goto v_resetjp_3502_;
}
else
{
lean_dec(v___x_3501_);
v___x_3503_ = lean_box(0);
v_isShared_3504_ = v_isSharedCheck_3508_;
goto v_resetjp_3502_;
}
v_resetjp_3502_:
{
lean_object* v___x_3506_; 
if (v_isShared_3504_ == 0)
{
lean_ctor_set(v___x_3503_, 0, v_a_3495_);
v___x_3506_ = v___x_3503_;
goto v_reusejp_3505_;
}
else
{
lean_object* v_reuseFailAlloc_3507_; 
v_reuseFailAlloc_3507_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3507_, 0, v_a_3495_);
v___x_3506_ = v_reuseFailAlloc_3507_;
goto v_reusejp_3505_;
}
v_reusejp_3505_:
{
return v___x_3506_;
}
}
}
else
{
lean_dec(v_a_3495_);
return v___x_3501_;
}
}
}
}
else
{
lean_object* v_a_3512_; lean_object* v___x_3513_; lean_object* v___x_3514_; 
v_a_3512_ = lean_ctor_get(v_r_3494_, 0);
lean_inc(v_a_3512_);
lean_dec_ref_known(v_r_3494_, 1);
v___x_3513_ = lean_box(0);
v___x_3514_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__1(v___y_3491_, v___y_3490_, v_a_3486_, v___x_3513_);
if (lean_ptr_tag(v___x_3514_) == 0)
{
lean_object* v___x_3516_; uint8_t v_isShared_3517_; uint8_t v_isSharedCheck_3521_; 
v_isSharedCheck_3521_ = !lean_is_exclusive(v___x_3514_);
if (v_isSharedCheck_3521_ == 0)
{
lean_object* v_unused_3522_; 
v_unused_3522_ = lean_ctor_get(v___x_3514_, 0);
lean_dec(v_unused_3522_);
v___x_3516_ = v___x_3514_;
v_isShared_3517_ = v_isSharedCheck_3521_;
goto v_resetjp_3515_;
}
else
{
lean_dec(v___x_3514_);
v___x_3516_ = lean_box(0);
v_isShared_3517_ = v_isSharedCheck_3521_;
goto v_resetjp_3515_;
}
v_resetjp_3515_:
{
lean_object* v___x_3519_; 
if (v_isShared_3517_ == 0)
{
lean_ctor_set_tag(v___x_3516_, 1);
lean_ctor_set(v___x_3516_, 0, v_a_3512_);
v___x_3519_ = v___x_3516_;
goto v_reusejp_3518_;
}
else
{
lean_object* v_reuseFailAlloc_3520_; 
v_reuseFailAlloc_3520_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3520_, 0, v_a_3512_);
v___x_3519_ = v_reuseFailAlloc_3520_;
goto v_reusejp_3518_;
}
v_reusejp_3518_:
{
return v___x_3519_;
}
}
}
else
{
lean_dec(v_a_3512_);
return v___x_3514_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__2___boxed(lean_object* v_a_3523_, lean_object* v_asyncEnv_3524_, lean_object* v_decl_3525_, lean_object* v_x_3526_, lean_object* v___y_3527_, lean_object* v___y_3528_, lean_object* v___y_3529_){
_start:
{
lean_object* v_res_3530_; 
v_res_3530_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__2(v_a_3523_, v_asyncEnv_3524_, v_decl_3525_, v_x_3526_, v___y_3527_, v___y_3528_);
lean_dec(v___y_3528_);
lean_dec_ref(v___y_3527_);
lean_dec_ref(v_x_3526_);
return v_res_3530_;
}
}
static lean_object* _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__3___closed__1(void){
_start:
{
lean_object* v___x_3532_; lean_object* v___x_3533_; 
v___x_3532_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__3___closed__0));
v___x_3533_ = l_Lean_stringToMessageData(v___x_3532_);
return v___x_3533_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__3(lean_object* v_decl_3534_, lean_object* v_x_3535_, lean_object* v___y_3536_, lean_object* v___y_3537_){
_start:
{
lean_object* v___x_3539_; lean_object* v___x_3540_; lean_object* v___x_3541_; lean_object* v___x_3542_; lean_object* v___x_3543_; lean_object* v___x_3544_; lean_object* v___x_3545_; 
v___x_3539_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__3___closed__1, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__3___closed__1_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__3___closed__1);
v___x_3540_ = l_Lean_Declaration_getNames(v_decl_3534_);
v___x_3541_ = lean_box(0);
v___x_3542_ = l_List_mapTR_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__0(v___x_3540_, v___x_3541_);
v___x_3543_ = l_Lean_MessageData_ofList(v___x_3542_);
v___x_3544_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3544_, 0, v___x_3539_);
lean_ctor_set(v___x_3544_, 1, v___x_3543_);
v___x_3545_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3545_, 0, v___x_3544_);
return v___x_3545_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__3___boxed(lean_object* v_decl_3546_, lean_object* v_x_3547_, lean_object* v___y_3548_, lean_object* v___y_3549_, lean_object* v___y_3550_){
_start:
{
lean_object* v_res_3551_; 
v_res_3551_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__3(v_decl_3546_, v_x_3547_, v___y_3548_, v___y_3549_);
lean_dec(v___y_3549_);
lean_dec_ref(v___y_3548_);
lean_dec_ref(v_x_3547_);
return v_res_3551_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(lean_object* v_cls_3554_, lean_object* v_msg_3555_, lean_object* v___y_3556_, lean_object* v___y_3557_){
_start:
{
lean_object* v_ref_3559_; lean_object* v___x_3560_; lean_object* v_a_3561_; lean_object* v___x_3563_; uint8_t v_isShared_3564_; uint8_t v_isSharedCheck_3606_; 
v_ref_3559_ = lean_ctor_get(v___y_3556_, 2);
v___x_3560_ = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15(v_msg_3555_, v___y_3556_, v___y_3557_);
v_a_3561_ = lean_ctor_get(v___x_3560_, 0);
v_isSharedCheck_3606_ = !lean_is_exclusive(v___x_3560_);
if (v_isSharedCheck_3606_ == 0)
{
v___x_3563_ = v___x_3560_;
v_isShared_3564_ = v_isSharedCheck_3606_;
goto v_resetjp_3562_;
}
else
{
lean_inc(v_a_3561_);
lean_dec(v___x_3560_);
v___x_3563_ = lean_box(0);
v_isShared_3564_ = v_isSharedCheck_3606_;
goto v_resetjp_3562_;
}
v_resetjp_3562_:
{
lean_object* v___x_3565_; lean_object* v_traceState_3566_; lean_object* v_env_3567_; lean_object* v_nextMacroScope_3568_; lean_object* v_ngen_3569_; lean_object* v_auxDeclNGen_3570_; lean_object* v_cache_3571_; lean_object* v_recordedDeps_3572_; lean_object* v_messages_3573_; lean_object* v_infoState_3574_; lean_object* v_snapshotTasks_3575_; lean_object* v___x_3577_; uint8_t v_isShared_3578_; uint8_t v_isSharedCheck_3605_; 
v___x_3565_ = lean_st_ref_take(v___y_3557_);
v_traceState_3566_ = lean_ctor_get(v___x_3565_, 4);
v_env_3567_ = lean_ctor_get(v___x_3565_, 0);
v_nextMacroScope_3568_ = lean_ctor_get(v___x_3565_, 1);
v_ngen_3569_ = lean_ctor_get(v___x_3565_, 2);
v_auxDeclNGen_3570_ = lean_ctor_get(v___x_3565_, 3);
v_cache_3571_ = lean_ctor_get(v___x_3565_, 5);
v_recordedDeps_3572_ = lean_ctor_get(v___x_3565_, 6);
v_messages_3573_ = lean_ctor_get(v___x_3565_, 7);
v_infoState_3574_ = lean_ctor_get(v___x_3565_, 8);
v_snapshotTasks_3575_ = lean_ctor_get(v___x_3565_, 9);
v_isSharedCheck_3605_ = !lean_is_exclusive(v___x_3565_);
if (v_isSharedCheck_3605_ == 0)
{
v___x_3577_ = v___x_3565_;
v_isShared_3578_ = v_isSharedCheck_3605_;
goto v_resetjp_3576_;
}
else
{
lean_inc(v_snapshotTasks_3575_);
lean_inc(v_infoState_3574_);
lean_inc(v_messages_3573_);
lean_inc(v_recordedDeps_3572_);
lean_inc(v_cache_3571_);
lean_inc(v_traceState_3566_);
lean_inc(v_auxDeclNGen_3570_);
lean_inc(v_ngen_3569_);
lean_inc(v_nextMacroScope_3568_);
lean_inc(v_env_3567_);
lean_dec(v___x_3565_);
v___x_3577_ = lean_box(0);
v_isShared_3578_ = v_isSharedCheck_3605_;
goto v_resetjp_3576_;
}
v_resetjp_3576_:
{
uint64_t v_tid_3579_; lean_object* v_traces_3580_; lean_object* v___x_3582_; uint8_t v_isShared_3583_; uint8_t v_isSharedCheck_3604_; 
v_tid_3579_ = lean_ctor_get_uint64(v_traceState_3566_, sizeof(void*)*1);
v_traces_3580_ = lean_ctor_get(v_traceState_3566_, 0);
v_isSharedCheck_3604_ = !lean_is_exclusive(v_traceState_3566_);
if (v_isSharedCheck_3604_ == 0)
{
v___x_3582_ = v_traceState_3566_;
v_isShared_3583_ = v_isSharedCheck_3604_;
goto v_resetjp_3581_;
}
else
{
lean_inc(v_traces_3580_);
lean_dec(v_traceState_3566_);
v___x_3582_ = lean_box(0);
v_isShared_3583_ = v_isSharedCheck_3604_;
goto v_resetjp_3581_;
}
v_resetjp_3581_:
{
lean_object* v___x_3584_; lean_object* v___x_3585_; double v___x_3586_; uint8_t v___x_3587_; lean_object* v___x_3588_; lean_object* v___x_3589_; lean_object* v___x_3590_; lean_object* v___x_3591_; lean_object* v___x_3592_; lean_object* v___x_3593_; lean_object* v___x_3595_; 
v___x_3584_ = lean_box(0);
v___x_3585_ = lean_box(0);
v___x_3586_ = lean_float_of_bits(0ULL);
v___x_3587_ = 0;
v___x_3588_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___closed__0));
v___x_3589_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_3589_, 0, v_cls_3554_);
lean_ctor_set(v___x_3589_, 1, v___x_3585_);
lean_ctor_set(v___x_3589_, 2, v___x_3588_);
lean_ctor_set_float(v___x_3589_, sizeof(void*)*3, v___x_3586_);
lean_ctor_set_float(v___x_3589_, sizeof(void*)*3 + 8, v___x_3586_);
lean_ctor_set_uint8(v___x_3589_, sizeof(void*)*3 + 16, v___x_3587_);
v___x_3590_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0___closed__0));
v___x_3591_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v___x_3591_, 0, v___x_3589_);
lean_ctor_set(v___x_3591_, 1, v_a_3561_);
lean_ctor_set(v___x_3591_, 2, v___x_3590_);
lean_inc(v_ref_3559_);
v___x_3592_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3592_, 0, v_ref_3559_);
lean_ctor_set(v___x_3592_, 1, v___x_3591_);
v___x_3593_ = l_Lean_PersistentArray_push___redArg(v_traces_3580_, v___x_3592_);
if (v_isShared_3583_ == 0)
{
lean_ctor_set(v___x_3582_, 0, v___x_3593_);
v___x_3595_ = v___x_3582_;
goto v_reusejp_3594_;
}
else
{
lean_object* v_reuseFailAlloc_3603_; 
v_reuseFailAlloc_3603_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_3603_, 0, v___x_3593_);
lean_ctor_set_uint64(v_reuseFailAlloc_3603_, sizeof(void*)*1, v_tid_3579_);
v___x_3595_ = v_reuseFailAlloc_3603_;
goto v_reusejp_3594_;
}
v_reusejp_3594_:
{
lean_object* v___x_3597_; 
if (v_isShared_3578_ == 0)
{
lean_ctor_set(v___x_3577_, 4, v___x_3595_);
v___x_3597_ = v___x_3577_;
goto v_reusejp_3596_;
}
else
{
lean_object* v_reuseFailAlloc_3602_; 
v_reuseFailAlloc_3602_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3602_, 0, v_env_3567_);
lean_ctor_set(v_reuseFailAlloc_3602_, 1, v_nextMacroScope_3568_);
lean_ctor_set(v_reuseFailAlloc_3602_, 2, v_ngen_3569_);
lean_ctor_set(v_reuseFailAlloc_3602_, 3, v_auxDeclNGen_3570_);
lean_ctor_set(v_reuseFailAlloc_3602_, 4, v___x_3595_);
lean_ctor_set(v_reuseFailAlloc_3602_, 5, v_cache_3571_);
lean_ctor_set(v_reuseFailAlloc_3602_, 6, v_recordedDeps_3572_);
lean_ctor_set(v_reuseFailAlloc_3602_, 7, v_messages_3573_);
lean_ctor_set(v_reuseFailAlloc_3602_, 8, v_infoState_3574_);
lean_ctor_set(v_reuseFailAlloc_3602_, 9, v_snapshotTasks_3575_);
v___x_3597_ = v_reuseFailAlloc_3602_;
goto v_reusejp_3596_;
}
v_reusejp_3596_:
{
lean_object* v___x_3598_; lean_object* v___x_3600_; 
v___x_3598_ = lean_st_ref_put(v___y_3557_, v___x_3597_);
if (v_isShared_3564_ == 0)
{
lean_ctor_set(v___x_3563_, 0, v___x_3584_);
v___x_3600_ = v___x_3563_;
goto v_reusejp_3599_;
}
else
{
lean_object* v_reuseFailAlloc_3601_; 
v_reuseFailAlloc_3601_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3601_, 0, v___x_3584_);
v___x_3600_ = v_reuseFailAlloc_3601_;
goto v_reusejp_3599_;
}
v_reusejp_3599_:
{
return v___x_3600_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0___boxed(lean_object* v_cls_3607_, lean_object* v_msg_3608_, lean_object* v___y_3609_, lean_object* v___y_3610_, lean_object* v___y_3611_){
_start:
{
lean_object* v_res_3612_; 
v_res_3612_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_3607_, v_msg_3608_, v___y_3609_, v___y_3610_);
lean_dec(v___y_3610_);
lean_dec_ref(v___y_3609_);
return v_res_3612_;
}
}
static lean_object* _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4___closed__1(void){
_start:
{
lean_object* v___x_3614_; lean_object* v___x_3615_; 
v___x_3614_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4___closed__0));
v___x_3615_ = l_Lean_stringToMessageData(v___x_3614_);
return v___x_3615_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4(lean_object* v_decl_3616_, lean_object* v_cls_3617_, lean_object* v_x_3618_, lean_object* v___y_3619_, lean_object* v___y_3620_){
_start:
{
lean_object* v_toCold_3622_; lean_object* v_options_3623_; uint8_t v_hasTrace_3624_; 
v_toCold_3622_ = lean_ctor_get(v___y_3619_, 0);
v_options_3623_ = lean_ctor_get(v_toCold_3622_, 2);
v_hasTrace_3624_ = lean_ctor_get_uint8(v_options_3623_, sizeof(void*)*1);
if (v_hasTrace_3624_ == 0)
{
lean_object* v___x_3625_; 
lean_dec(v_cls_3617_);
v___x_3625_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_3616_, v___y_3619_, v___y_3620_);
return v___x_3625_;
}
else
{
lean_object* v_inheritedTraceOptions_3626_; lean_object* v___x_3627_; lean_object* v___x_3628_; uint8_t v___x_3629_; 
v_inheritedTraceOptions_3626_ = lean_ctor_get(v_toCold_3622_, 11);
v___x_3627_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0));
lean_inc(v_cls_3617_);
v___x_3628_ = l_Lean_Name_append(v___x_3627_, v_cls_3617_);
v___x_3629_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3626_, v_options_3623_, v___x_3628_);
lean_dec(v___x_3628_);
if (v___x_3629_ == 0)
{
lean_object* v___x_3630_; 
lean_dec(v_cls_3617_);
v___x_3630_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_3616_, v___y_3619_, v___y_3620_);
return v___x_3630_;
}
else
{
lean_object* v___x_3631_; lean_object* v___x_3632_; 
v___x_3631_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4___closed__1, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4___closed__1_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4___closed__1);
v___x_3632_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_3617_, v___x_3631_, v___y_3619_, v___y_3620_);
if (lean_ptr_tag(v___x_3632_) == 0)
{
lean_object* v___x_3633_; 
lean_dec_ref_known(v___x_3632_, 1);
v___x_3633_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_3616_, v___y_3619_, v___y_3620_);
return v___x_3633_;
}
else
{
lean_dec(v_decl_3616_);
return v___x_3632_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4___boxed(lean_object* v_decl_3634_, lean_object* v_cls_3635_, lean_object* v_x_3636_, lean_object* v___y_3637_, lean_object* v___y_3638_, lean_object* v___y_3639_){
_start:
{
lean_object* v_res_3640_; 
v_res_3640_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4(v_decl_3634_, v_cls_3635_, v_x_3636_, v___y_3637_, v___y_3638_);
lean_dec(v___y_3638_);
lean_dec_ref(v___y_3637_);
lean_dec(v_x_3636_);
return v_res_3640_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3___redArg(lean_object* v_opt_3641_, lean_object* v___y_3642_){
_start:
{
lean_object* v___x_3644_; uint8_t v___x_3645_; lean_object* v___x_3646_; lean_object* v___x_3647_; 
v___x_3644_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_3642_);
v___x_3645_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v___x_3644_, v_opt_3641_);
lean_dec_ref(v___x_3644_);
v___x_3646_ = lean_box(v___x_3645_);
v___x_3647_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3647_, 0, v___x_3646_);
return v___x_3647_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3___redArg___boxed(lean_object* v_opt_3648_, lean_object* v___y_3649_, lean_object* v___y_3650_){
_start:
{
lean_object* v_res_3651_; 
v_res_3651_ = l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3___redArg(v_opt_3648_, v___y_3649_);
lean_dec_ref(v___y_3649_);
lean_dec_ref(v_opt_3648_);
return v_res_3651_;
}
}
LEAN_EXPORT uint8_t l_List_all___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__2(lean_object* v_x_3652_){
_start:
{
if (!lean_is_scalar(v_x_3652_))
{
lean_object* v_head_3654_; lean_object* v_tail_3655_; uint8_t v___x_3656_; 
v_head_3654_ = lean_ctor_get(v_x_3652_, 0);
v_tail_3655_ = lean_ctor_get(v_x_3652_, 1);
v___x_3656_ = l_Lean_isPrivateName(v_head_3654_);
if (v___x_3656_ == 0)
{
return v___x_3656_;
}
else
{
v_x_3652_ = v_tail_3655_;
goto _start;
}
}
else
{
uint8_t v___x_3653_; 
v___x_3653_ = 1;
return v___x_3653_;
}
}
}
LEAN_EXPORT lean_object* l_List_all___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__2___boxed(lean_object* v_x_3658_){
_start:
{
uint8_t v_res_3659_; lean_object* v_r_3660_; 
v_res_3659_ = l_List_all___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__2(v_x_3658_);
lean_dec(v_x_3658_);
v_r_3660_ = lean_box(v_res_3659_);
return v_r_3660_;
}
}
static lean_object* _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3(void){
_start:
{
lean_object* v___x_3666_; lean_object* v___x_3667_; 
v___x_3666_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__2));
v___x_3667_ = l_Lean_stringToMessageData(v___x_3666_);
return v___x_3667_;
}
}
static lean_object* _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5(void){
_start:
{
lean_object* v___x_3669_; lean_object* v___x_3670_; 
v___x_3669_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__4));
v___x_3670_ = l_Lean_stringToMessageData(v___x_3669_);
return v___x_3670_;
}
}
static lean_object* _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7(void){
_start:
{
lean_object* v___x_3672_; lean_object* v___x_3673_; 
v___x_3672_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__6));
v___x_3673_ = l_Lean_stringToMessageData(v___x_3672_);
return v___x_3673_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9(lean_object* v_decl_3674_, uint8_t v_hasTrace_3675_, uint8_t v___x_3676_, lean_object* v_cls_3677_, lean_object* v___x_3678_, lean_object* v___x_3679_, lean_object* v_____x_3680_, lean_object* v_exportedInfo_x3f_3681_, lean_object* v___y_3682_, lean_object* v___y_3683_){
_start:
{
lean_object* v___y_3686_; lean_object* v___y_3687_; lean_object* v_a_3688_; lean_object* v___y_3699_; lean_object* v___y_3700_; lean_object* v___y_3701_; lean_object* v___y_3702_; lean_object* v___y_3703_; lean_object* v___y_3704_; lean_object* v___y_3705_; lean_object* v___y_3706_; lean_object* v___y_3707_; lean_object* v___y_3708_; lean_object* v___y_3709_; lean_object* v_snd_3780_; lean_object* v_fst_3781_; lean_object* v___x_3783_; uint8_t v_isShared_3784_; uint8_t v_isSharedCheck_3912_; 
v_snd_3780_ = lean_ctor_get(v_____x_3680_, 1);
v_fst_3781_ = lean_ctor_get(v_____x_3680_, 0);
v_isSharedCheck_3912_ = !lean_is_exclusive(v_____x_3680_);
if (v_isSharedCheck_3912_ == 0)
{
v___x_3783_ = v_____x_3680_;
v_isShared_3784_ = v_isSharedCheck_3912_;
goto v_resetjp_3782_;
}
else
{
lean_inc(v_snd_3780_);
lean_inc(v_fst_3781_);
lean_dec(v_____x_3680_);
v___x_3783_ = lean_box(0);
v_isShared_3784_ = v_isSharedCheck_3912_;
goto v_resetjp_3782_;
}
v___jp_3685_:
{
lean_object* v___x_3689_; lean_object* v___x_3691_; uint8_t v_isShared_3692_; uint8_t v_isSharedCheck_3696_; 
v___x_3689_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_3686_, v___y_3687_);
v_isSharedCheck_3696_ = !lean_is_exclusive(v___x_3689_);
if (v_isSharedCheck_3696_ == 0)
{
lean_object* v_unused_3697_; 
v_unused_3697_ = lean_ctor_get(v___x_3689_, 0);
lean_dec(v_unused_3697_);
v___x_3691_ = v___x_3689_;
v_isShared_3692_ = v_isSharedCheck_3696_;
goto v_resetjp_3690_;
}
else
{
lean_dec(v___x_3689_);
v___x_3691_ = lean_box(0);
v_isShared_3692_ = v_isSharedCheck_3696_;
goto v_resetjp_3690_;
}
v_resetjp_3690_:
{
lean_object* v___x_3694_; 
if (v_isShared_3692_ == 0)
{
lean_ctor_set_tag(v___x_3691_, 1);
lean_ctor_set(v___x_3691_, 0, v_a_3688_);
v___x_3694_ = v___x_3691_;
goto v_reusejp_3693_;
}
else
{
lean_object* v_reuseFailAlloc_3695_; 
v_reuseFailAlloc_3695_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3695_, 0, v_a_3688_);
v___x_3694_ = v_reuseFailAlloc_3695_;
goto v_reusejp_3693_;
}
v_reusejp_3693_:
{
return v___x_3694_;
}
}
}
v___jp_3698_:
{
lean_object* v___x_3710_; 
lean_inc_ref(v___y_3701_);
v___x_3710_ = l_Lean_Environment_AddConstAsyncResult_commitConst(v___y_3699_, v___y_3701_, v___y_3706_, v___y_3709_);
if (lean_ptr_tag(v___x_3710_) == 0)
{
lean_object* v___x_3711_; lean_object* v___x_3713_; uint8_t v_isShared_3714_; uint8_t v_isSharedCheck_3766_; 
lean_dec_ref_known(v___x_3710_, 1);
lean_dec(v___y_3703_);
lean_inc_ref(v___y_3705_);
v___x_3711_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_3705_, v___y_3707_);
v_isSharedCheck_3766_ = !lean_is_exclusive(v___x_3711_);
if (v_isSharedCheck_3766_ == 0)
{
lean_object* v_unused_3767_; 
v_unused_3767_ = lean_ctor_get(v___x_3711_, 0);
lean_dec(v_unused_3767_);
v___x_3713_ = v___x_3711_;
v_isShared_3714_ = v_isSharedCheck_3766_;
goto v_resetjp_3712_;
}
else
{
lean_dec(v___x_3711_);
v___x_3713_ = lean_box(0);
v_isShared_3714_ = v_isSharedCheck_3766_;
goto v_resetjp_3712_;
}
v_resetjp_3712_:
{
lean_object* v___x_3715_; lean_object* v___x_3716_; uint8_t v___x_3717_; 
v___x_3715_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_3700_);
v___x_3716_ = l_Lean_Elab_async;
v___x_3717_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v___x_3715_, v___x_3716_);
lean_dec_ref(v___x_3715_);
if (v___x_3717_ == 0)
{
lean_object* v___x_3718_; lean_object* v_r_3719_; 
lean_del_object(v___x_3713_);
lean_dec_ref(v___y_3704_);
lean_dec_ref(v___y_3702_);
v___x_3718_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_3701_, v___y_3707_);
lean_dec_ref(v___x_3718_);
v_r_3719_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_3674_, v___y_3700_, v___y_3707_);
if (lean_ptr_tag(v_r_3719_) == 0)
{
lean_object* v_a_3720_; lean_object* v___x_3722_; uint8_t v_isShared_3723_; uint8_t v_isSharedCheck_3738_; 
v_a_3720_ = lean_ctor_get(v_r_3719_, 0);
v_isSharedCheck_3738_ = !lean_is_exclusive(v_r_3719_);
if (v_isSharedCheck_3738_ == 0)
{
v___x_3722_ = v_r_3719_;
v_isShared_3723_ = v_isSharedCheck_3738_;
goto v_resetjp_3721_;
}
else
{
lean_inc(v_a_3720_);
lean_dec(v_r_3719_);
v___x_3722_ = lean_box(0);
v_isShared_3723_ = v_isSharedCheck_3738_;
goto v_resetjp_3721_;
}
v_resetjp_3721_:
{
lean_object* v___x_3725_; 
lean_inc(v_a_3720_);
if (v_isShared_3723_ == 0)
{
lean_ctor_set_tag(v___x_3722_, 1);
v___x_3725_ = v___x_3722_;
goto v_reusejp_3724_;
}
else
{
lean_object* v_reuseFailAlloc_3737_; 
v_reuseFailAlloc_3737_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3737_, 0, v_a_3720_);
v___x_3725_ = v_reuseFailAlloc_3737_;
goto v_reusejp_3724_;
}
v_reusejp_3724_:
{
lean_object* v___x_3726_; 
v___x_3726_ = lean_apply_2(v___y_3708_, v___x_3725_, lean_box(0));
if (lean_ptr_tag(v___x_3726_) == 0)
{
lean_object* v___x_3727_; lean_object* v___x_3729_; uint8_t v_isShared_3730_; uint8_t v_isSharedCheck_3734_; 
lean_dec_ref_known(v___x_3726_, 1);
v___x_3727_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_3705_, v___y_3707_);
v_isSharedCheck_3734_ = !lean_is_exclusive(v___x_3727_);
if (v_isSharedCheck_3734_ == 0)
{
lean_object* v_unused_3735_; 
v_unused_3735_ = lean_ctor_get(v___x_3727_, 0);
lean_dec(v_unused_3735_);
v___x_3729_ = v___x_3727_;
v_isShared_3730_ = v_isSharedCheck_3734_;
goto v_resetjp_3728_;
}
else
{
lean_dec(v___x_3727_);
v___x_3729_ = lean_box(0);
v_isShared_3730_ = v_isSharedCheck_3734_;
goto v_resetjp_3728_;
}
v_resetjp_3728_:
{
lean_object* v___x_3732_; 
if (v_isShared_3730_ == 0)
{
lean_ctor_set(v___x_3729_, 0, v_a_3720_);
v___x_3732_ = v___x_3729_;
goto v_reusejp_3731_;
}
else
{
lean_object* v_reuseFailAlloc_3733_; 
v_reuseFailAlloc_3733_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3733_, 0, v_a_3720_);
v___x_3732_ = v_reuseFailAlloc_3733_;
goto v_reusejp_3731_;
}
v_reusejp_3731_:
{
return v___x_3732_;
}
}
}
else
{
lean_object* v_a_3736_; 
lean_dec(v_a_3720_);
v_a_3736_ = lean_ctor_get(v___x_3726_, 0);
lean_inc(v_a_3736_);
lean_dec_ref_known(v___x_3726_, 1);
v___y_3686_ = v___y_3705_;
v___y_3687_ = v___y_3707_;
v_a_3688_ = v_a_3736_;
goto v___jp_3685_;
}
}
}
}
else
{
lean_object* v_a_3739_; lean_object* v___x_3740_; lean_object* v___x_3741_; 
v_a_3739_ = lean_ctor_get(v_r_3719_, 0);
lean_inc(v_a_3739_);
lean_dec_ref_known(v_r_3719_, 1);
v___x_3740_ = lean_box(0);
v___x_3741_ = lean_apply_2(v___y_3708_, v___x_3740_, lean_box(0));
if (lean_ptr_tag(v___x_3741_) == 0)
{
lean_dec_ref_known(v___x_3741_, 1);
v___y_3686_ = v___y_3705_;
v___y_3687_ = v___y_3707_;
v_a_3688_ = v_a_3739_;
goto v___jp_3685_;
}
else
{
lean_object* v_a_3742_; 
lean_dec(v_a_3739_);
v_a_3742_ = lean_ctor_get(v___x_3741_, 0);
lean_inc(v_a_3742_);
lean_dec_ref_known(v___x_3741_, 1);
v___y_3686_ = v___y_3705_;
v___y_3687_ = v___y_3707_;
v_a_3688_ = v_a_3742_;
goto v___jp_3685_;
}
}
}
else
{
lean_object* v___x_3743_; lean_object* v___x_3745_; 
lean_dec_ref(v___y_3708_);
lean_dec_ref(v___y_3705_);
lean_dec_ref(v___y_3701_);
lean_dec(v_decl_3674_);
v___x_3743_ = l_IO_CancelToken_new();
if (v_isShared_3714_ == 0)
{
lean_ctor_set_tag(v___x_3713_, 1);
lean_ctor_set(v___x_3713_, 0, v___x_3743_);
v___x_3745_ = v___x_3713_;
goto v_reusejp_3744_;
}
else
{
lean_object* v_reuseFailAlloc_3765_; 
v_reuseFailAlloc_3765_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3765_, 0, v___x_3743_);
v___x_3745_ = v_reuseFailAlloc_3765_;
goto v_reusejp_3744_;
}
v_reusejp_3744_:
{
lean_object* v___x_3746_; lean_object* v___x_3747_; lean_object* v___x_3748_; lean_object* v___x_3749_; 
v___x_3746_ = lean_unsigned_to_nat(0u);
v___x_3747_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__1));
v___x_3748_ = l_Lean_Name_toString(v___x_3747_, v_hasTrace_3675_);
lean_inc_ref(v___x_3745_);
v___x_3749_ = l_Lean_Core_wrapAsyncAsSnapshot___redArg(v___y_3702_, v___x_3745_, v___x_3748_, v___y_3700_, v___y_3707_);
if (lean_ptr_tag(v___x_3749_) == 0)
{
lean_object* v_a_3750_; lean_object* v_checked_3751_; lean_object* v___x_3752_; lean_object* v___x_3753_; lean_object* v___x_3754_; lean_object* v___x_3755_; lean_object* v___x_3756_; 
v_a_3750_ = lean_ctor_get(v___x_3749_, 0);
lean_inc(v_a_3750_);
lean_dec_ref_known(v___x_3749_, 1);
v_checked_3751_ = lean_ctor_get(v___y_3704_, 2);
lean_inc_ref(v_checked_3751_);
lean_dec_ref(v___y_3704_);
v___x_3752_ = lean_io_map_task(v_a_3750_, v_checked_3751_, v___x_3746_, v___x_3676_);
v___x_3753_ = lean_box(0);
v___x_3754_ = lean_box(2);
v___x_3755_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3755_, 0, v___x_3753_);
lean_ctor_set(v___x_3755_, 1, v___x_3754_);
lean_ctor_set(v___x_3755_, 2, v___x_3745_);
lean_ctor_set(v___x_3755_, 3, v___x_3752_);
v___x_3756_ = l_Lean_Core_logSnapshotTask___redArg(v___x_3755_, v___y_3707_);
return v___x_3756_;
}
else
{
lean_object* v_a_3757_; lean_object* v___x_3759_; uint8_t v_isShared_3760_; uint8_t v_isSharedCheck_3764_; 
lean_dec_ref(v___x_3745_);
lean_dec_ref(v___y_3704_);
v_a_3757_ = lean_ctor_get(v___x_3749_, 0);
v_isSharedCheck_3764_ = !lean_is_exclusive(v___x_3749_);
if (v_isSharedCheck_3764_ == 0)
{
v___x_3759_ = v___x_3749_;
v_isShared_3760_ = v_isSharedCheck_3764_;
goto v_resetjp_3758_;
}
else
{
lean_inc(v_a_3757_);
lean_dec(v___x_3749_);
v___x_3759_ = lean_box(0);
v_isShared_3760_ = v_isSharedCheck_3764_;
goto v_resetjp_3758_;
}
v_resetjp_3758_:
{
lean_object* v___x_3762_; 
if (v_isShared_3760_ == 0)
{
v___x_3762_ = v___x_3759_;
goto v_reusejp_3761_;
}
else
{
lean_object* v_reuseFailAlloc_3763_; 
v_reuseFailAlloc_3763_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3763_, 0, v_a_3757_);
v___x_3762_ = v_reuseFailAlloc_3763_;
goto v_reusejp_3761_;
}
v_reusejp_3761_:
{
return v___x_3762_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_3768_; lean_object* v___x_3770_; uint8_t v_isShared_3771_; uint8_t v_isSharedCheck_3779_; 
lean_dec_ref(v___y_3708_);
lean_dec_ref(v___y_3705_);
lean_dec_ref(v___y_3704_);
lean_dec_ref(v___y_3702_);
lean_dec_ref(v___y_3701_);
lean_dec(v_decl_3674_);
v_a_3768_ = lean_ctor_get(v___x_3710_, 0);
v_isSharedCheck_3779_ = !lean_is_exclusive(v___x_3710_);
if (v_isSharedCheck_3779_ == 0)
{
v___x_3770_ = v___x_3710_;
v_isShared_3771_ = v_isSharedCheck_3779_;
goto v_resetjp_3769_;
}
else
{
lean_inc(v_a_3768_);
lean_dec(v___x_3710_);
v___x_3770_ = lean_box(0);
v_isShared_3771_ = v_isSharedCheck_3779_;
goto v_resetjp_3769_;
}
v_resetjp_3769_:
{
lean_object* v___x_3772_; lean_object* v___x_3773_; lean_object* v___x_3774_; lean_object* v___x_3775_; lean_object* v___x_3777_; 
v___x_3772_ = lean_io_error_to_string(v_a_3768_);
v___x_3773_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3773_, 0, v___x_3772_);
v___x_3774_ = l_Lean_MessageData_ofFormat(v___x_3773_);
v___x_3775_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3775_, 0, v___y_3703_);
lean_ctor_set(v___x_3775_, 1, v___x_3774_);
if (v_isShared_3771_ == 0)
{
lean_ctor_set(v___x_3770_, 0, v___x_3775_);
v___x_3777_ = v___x_3770_;
goto v_reusejp_3776_;
}
else
{
lean_object* v_reuseFailAlloc_3778_; 
v_reuseFailAlloc_3778_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3778_, 0, v___x_3775_);
v___x_3777_ = v_reuseFailAlloc_3778_;
goto v_reusejp_3776_;
}
v_reusejp_3776_:
{
return v___x_3777_;
}
}
}
}
v_resetjp_3782_:
{
lean_object* v_fst_3785_; lean_object* v_snd_3786_; lean_object* v___x_3788_; uint8_t v_isShared_3789_; uint8_t v_isSharedCheck_3911_; 
v_fst_3785_ = lean_ctor_get(v_snd_3780_, 0);
v_snd_3786_ = lean_ctor_get(v_snd_3780_, 1);
v_isSharedCheck_3911_ = !lean_is_exclusive(v_snd_3780_);
if (v_isSharedCheck_3911_ == 0)
{
v___x_3788_ = v_snd_3780_;
v_isShared_3789_ = v_isSharedCheck_3911_;
goto v_resetjp_3787_;
}
else
{
lean_inc(v_snd_3786_);
lean_inc(v_fst_3785_);
lean_dec(v_snd_3780_);
v___x_3788_ = lean_box(0);
v_isShared_3789_ = v_isSharedCheck_3911_;
goto v_resetjp_3787_;
}
v_resetjp_3787_:
{
lean_object* v___y_3791_; lean_object* v___y_3792_; lean_object* v___y_3793_; lean_object* v___y_3794_; lean_object* v___y_3795_; lean_object* v_exportedInfo_x3f_3820_; lean_object* v___y_3821_; lean_object* v___y_3822_; lean_object* v___y_3832_; lean_object* v___y_3833_; lean_object* v___y_3836_; lean_object* v___y_3837_; lean_object* v___y_3840_; lean_object* v___y_3841_; lean_object* v___x_3901_; lean_object* v_env_3902_; uint8_t v___x_3903_; 
v___x_3901_ = lean_st_ref_get(v___y_3683_);
v_env_3902_ = lean_ctor_get(v___x_3901_, 0);
lean_inc_ref(v_env_3902_);
lean_dec(v___x_3901_);
v___x_3903_ = l_Lean_Environment_containsOnBranch(v_env_3902_, v_fst_3781_);
lean_dec_ref(v_env_3902_);
if (v___x_3903_ == 0)
{
lean_del_object(v___x_3783_);
v___y_3840_ = v___y_3682_;
v___y_3841_ = v___y_3683_;
goto v___jp_3839_;
}
else
{
lean_object* v___x_3904_; lean_object* v_env_3905_; lean_object* v___x_3906_; lean_object* v___x_3908_; 
lean_del_object(v___x_3788_);
lean_dec(v_snd_3786_);
lean_dec(v_fst_3785_);
lean_dec(v_exportedInfo_x3f_3681_);
lean_dec(v___x_3679_);
lean_dec_ref(v___x_3678_);
lean_dec(v_cls_3677_);
lean_dec(v_decl_3674_);
v___x_3904_ = lean_st_ref_get(v___y_3683_);
v_env_3905_ = lean_ctor_get(v___x_3904_, 0);
lean_inc_ref(v_env_3905_);
lean_dec(v___x_3904_);
v___x_3906_ = lean_elab_environment_to_kernel_env(v_env_3905_);
lean_dec_ref(v_env_3905_);
if (v_isShared_3784_ == 0)
{
lean_ctor_set_tag(v___x_3783_, 1);
lean_ctor_set(v___x_3783_, 1, v_fst_3781_);
lean_ctor_set(v___x_3783_, 0, v___x_3906_);
v___x_3908_ = v___x_3783_;
goto v_reusejp_3907_;
}
else
{
lean_object* v_reuseFailAlloc_3910_; 
v_reuseFailAlloc_3910_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3910_, 0, v___x_3906_);
lean_ctor_set(v_reuseFailAlloc_3910_, 1, v_fst_3781_);
v___x_3908_ = v_reuseFailAlloc_3910_;
goto v_reusejp_3907_;
}
v_reusejp_3907_:
{
lean_object* v___x_3909_; 
v___x_3909_ = l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0___redArg(v___x_3908_, v___y_3682_, v___y_3683_);
return v___x_3909_;
}
}
v___jp_3790_:
{
lean_object* v_ref_3796_; uint8_t v___x_3797_; lean_object* v___x_3798_; 
v_ref_3796_ = lean_ctor_get(v___y_3791_, 2);
v___x_3797_ = lean_unbox(v_snd_3786_);
lean_dec(v_snd_3786_);
lean_inc_ref(v___y_3794_);
v___x_3798_ = l_Lean_Environment_addConstAsync(v___y_3794_, v_fst_3781_, v___x_3797_, v___y_3795_, v___x_3676_, v_hasTrace_3675_);
if (lean_ptr_tag(v___x_3798_) == 0)
{
lean_object* v_a_3799_; lean_object* v_mainEnv_3800_; lean_object* v_asyncEnv_3801_; lean_object* v___f_3802_; lean_object* v___f_3803_; lean_object* v___x_3804_; 
lean_del_object(v___x_3788_);
v_a_3799_ = lean_ctor_get(v___x_3798_, 0);
lean_inc_n(v_a_3799_, 3);
lean_dec_ref_known(v___x_3798_, 1);
v_mainEnv_3800_ = lean_ctor_get(v_a_3799_, 0);
lean_inc_ref(v_mainEnv_3800_);
v_asyncEnv_3801_ = lean_ctor_get(v_a_3799_, 1);
lean_inc_ref_n(v_asyncEnv_3801_, 2);
lean_inc(v_ref_3796_);
lean_inc(v___y_3793_);
v___f_3802_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__0___boxed), 5, 3);
lean_closure_set(v___f_3802_, 0, v___y_3793_);
lean_closure_set(v___f_3802_, 1, v_a_3799_);
lean_closure_set(v___f_3802_, 2, v_ref_3796_);
lean_inc(v_decl_3674_);
v___f_3803_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__2___boxed), 7, 3);
lean_closure_set(v___f_3803_, 0, v_a_3799_);
lean_closure_set(v___f_3803_, 1, v_asyncEnv_3801_);
lean_closure_set(v___f_3803_, 2, v_decl_3674_);
v___x_3804_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3804_, 0, v_fst_3785_);
if (!lean_is_scalar(v___y_3792_))
{
lean_inc(v_ref_3796_);
v___y_3699_ = v_a_3799_;
v___y_3700_ = v___y_3791_;
v___y_3701_ = v_asyncEnv_3801_;
v___y_3702_ = v___f_3803_;
v___y_3703_ = v_ref_3796_;
v___y_3704_ = v___y_3794_;
v___y_3705_ = v_mainEnv_3800_;
v___y_3706_ = v___x_3804_;
v___y_3707_ = v___y_3793_;
v___y_3708_ = v___f_3802_;
v___y_3709_ = v___y_3792_;
goto v___jp_3698_;
}
else
{
lean_inc_ref(v___x_3804_);
lean_inc(v_ref_3796_);
v___y_3699_ = v_a_3799_;
v___y_3700_ = v___y_3791_;
v___y_3701_ = v_asyncEnv_3801_;
v___y_3702_ = v___f_3803_;
v___y_3703_ = v_ref_3796_;
v___y_3704_ = v___y_3794_;
v___y_3705_ = v_mainEnv_3800_;
v___y_3706_ = v___x_3804_;
v___y_3707_ = v___y_3793_;
v___y_3708_ = v___f_3802_;
v___y_3709_ = v___x_3804_;
goto v___jp_3698_;
}
}
else
{
lean_object* v_a_3805_; lean_object* v___x_3807_; uint8_t v_isShared_3808_; uint8_t v_isSharedCheck_3818_; 
lean_dec_ref(v___y_3794_);
lean_dec(v___y_3792_);
lean_dec(v_fst_3785_);
lean_dec(v_decl_3674_);
v_a_3805_ = lean_ctor_get(v___x_3798_, 0);
v_isSharedCheck_3818_ = !lean_is_exclusive(v___x_3798_);
if (v_isSharedCheck_3818_ == 0)
{
v___x_3807_ = v___x_3798_;
v_isShared_3808_ = v_isSharedCheck_3818_;
goto v_resetjp_3806_;
}
else
{
lean_inc(v_a_3805_);
lean_dec(v___x_3798_);
v___x_3807_ = lean_box(0);
v_isShared_3808_ = v_isSharedCheck_3818_;
goto v_resetjp_3806_;
}
v_resetjp_3806_:
{
lean_object* v___x_3809_; lean_object* v___x_3810_; lean_object* v___x_3811_; lean_object* v___x_3813_; 
v___x_3809_ = lean_io_error_to_string(v_a_3805_);
v___x_3810_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3810_, 0, v___x_3809_);
v___x_3811_ = l_Lean_MessageData_ofFormat(v___x_3810_);
lean_inc(v_ref_3796_);
if (v_isShared_3789_ == 0)
{
lean_ctor_set(v___x_3788_, 1, v___x_3811_);
lean_ctor_set(v___x_3788_, 0, v_ref_3796_);
v___x_3813_ = v___x_3788_;
goto v_reusejp_3812_;
}
else
{
lean_object* v_reuseFailAlloc_3817_; 
v_reuseFailAlloc_3817_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3817_, 0, v_ref_3796_);
lean_ctor_set(v_reuseFailAlloc_3817_, 1, v___x_3811_);
v___x_3813_ = v_reuseFailAlloc_3817_;
goto v_reusejp_3812_;
}
v_reusejp_3812_:
{
lean_object* v___x_3815_; 
if (v_isShared_3808_ == 0)
{
lean_ctor_set(v___x_3807_, 0, v___x_3813_);
v___x_3815_ = v___x_3807_;
goto v_reusejp_3814_;
}
else
{
lean_object* v_reuseFailAlloc_3816_; 
v_reuseFailAlloc_3816_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3816_, 0, v___x_3813_);
v___x_3815_ = v_reuseFailAlloc_3816_;
goto v_reusejp_3814_;
}
v_reusejp_3814_:
{
return v___x_3815_;
}
}
}
}
}
v___jp_3819_:
{
lean_object* v___x_3823_; 
v___x_3823_ = lean_st_ref_get(v___y_3822_);
if (!lean_is_scalar(v_exportedInfo_x3f_3820_))
{
lean_object* v_env_3826_; lean_object* v_val_3827_; uint8_t v___x_3828_; lean_object* v___x_3829_; lean_object* v___x_3830_; 
v_env_3826_ = lean_ctor_get(v___x_3823_, 0);
lean_inc_ref(v_env_3826_);
lean_dec(v___x_3823_);
v_val_3827_ = lean_ctor_get(v_exportedInfo_x3f_3820_, 0);
v___x_3828_ = l_Lean_ConstantKind_ofConstantInfo(v_val_3827_);
v___x_3829_ = lean_box(v___x_3828_);
v___x_3830_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3830_, 0, v___x_3829_);
v___y_3791_ = v___y_3821_;
v___y_3792_ = v_exportedInfo_x3f_3820_;
v___y_3793_ = v___y_3822_;
v___y_3794_ = v_env_3826_;
v___y_3795_ = v___x_3830_;
goto v___jp_3790_;
}
else
{
lean_object* v_env_3824_; lean_object* v___x_3825_; 
v_env_3824_ = lean_ctor_get(v___x_3823_, 0);
lean_inc_ref(v_env_3824_);
lean_dec(v___x_3823_);
v___x_3825_ = lean_box(0);
v___y_3791_ = v___y_3821_;
v___y_3792_ = v_exportedInfo_x3f_3820_;
v___y_3793_ = v___y_3822_;
v___y_3794_ = v_env_3824_;
v___y_3795_ = v___x_3825_;
goto v___jp_3790_;
}
}
v___jp_3831_:
{
lean_object* v___x_3834_; 
lean_inc(v_fst_3785_);
v___x_3834_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3834_, 0, v_fst_3785_);
v_exportedInfo_x3f_3820_ = v___x_3834_;
v___y_3821_ = v___y_3832_;
v___y_3822_ = v___y_3833_;
goto v___jp_3819_;
}
v___jp_3835_:
{
lean_object* v___x_3838_; 
lean_inc(v_fst_3785_);
v___x_3838_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3838_, 0, v_fst_3785_);
v_exportedInfo_x3f_3820_ = v___x_3838_;
v___y_3821_ = v___y_3836_;
v___y_3822_ = v___y_3837_;
goto v___jp_3819_;
}
v___jp_3839_:
{
lean_object* v___x_3842_; uint8_t v___x_3843_; 
lean_inc(v_decl_3674_);
v___x_3842_ = l_Lean_Declaration_getTopLevelNames(v_decl_3674_);
v___x_3843_ = l_List_all___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__2(v___x_3842_);
lean_dec(v___x_3842_);
if (v___x_3843_ == 0)
{
lean_dec(v___x_3679_);
if (!lean_is_scalar(v_exportedInfo_x3f_3681_))
{
lean_object* v___x_3853_; lean_object* v_env_3854_; lean_object* v___x_3855_; lean_object* v___x_3856_; uint8_t v___x_3857_; lean_object* v___x_3858_; 
lean_dec(v_cls_3677_);
v___x_3853_ = lean_st_ref_get(v___y_3841_);
v_env_3854_ = lean_ctor_get(v___x_3853_, 0);
lean_inc_ref(v_env_3854_);
lean_dec(v___x_3853_);
v___x_3855_ = l___private_Lean_OriginalConstKind_0__Lean_privateConstKindsExt;
v___x_3856_ = lean_box(1);
v___x_3857_ = 0;
lean_inc(v_fst_3781_);
v___x_3858_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v___x_3855_, v_env_3854_, v_fst_3781_, v___x_3856_, v___x_3857_);
lean_dec_ref(v_env_3854_);
if (!lean_is_scalar(v___x_3858_))
{
lean_dec_ref_known(v___x_3858_, 1);
lean_dec_ref(v___x_3678_);
v_exportedInfo_x3f_3820_ = v_exportedInfo_x3f_3681_;
v___y_3821_ = v___y_3840_;
v___y_3822_ = v___y_3841_;
goto v___jp_3819_;
}
else
{
lean_object* v___x_3859_; lean_object* v_env_3860_; lean_object* v_nextMacroScope_3861_; lean_object* v_ngen_3862_; lean_object* v_auxDeclNGen_3863_; lean_object* v_traceState_3864_; lean_object* v_recordedDeps_3865_; lean_object* v_messages_3866_; lean_object* v_infoState_3867_; lean_object* v_snapshotTasks_3868_; lean_object* v___x_3870_; uint8_t v_isShared_3871_; uint8_t v_isSharedCheck_3877_; 
v___x_3859_ = lean_st_ref_take(v___y_3841_);
v_env_3860_ = lean_ctor_get(v___x_3859_, 0);
v_nextMacroScope_3861_ = lean_ctor_get(v___x_3859_, 1);
v_ngen_3862_ = lean_ctor_get(v___x_3859_, 2);
v_auxDeclNGen_3863_ = lean_ctor_get(v___x_3859_, 3);
v_traceState_3864_ = lean_ctor_get(v___x_3859_, 4);
v_recordedDeps_3865_ = lean_ctor_get(v___x_3859_, 6);
v_messages_3866_ = lean_ctor_get(v___x_3859_, 7);
v_infoState_3867_ = lean_ctor_get(v___x_3859_, 8);
v_snapshotTasks_3868_ = lean_ctor_get(v___x_3859_, 9);
v_isSharedCheck_3877_ = !lean_is_exclusive(v___x_3859_);
if (v_isSharedCheck_3877_ == 0)
{
lean_object* v_unused_3878_; 
v_unused_3878_ = lean_ctor_get(v___x_3859_, 5);
lean_dec(v_unused_3878_);
v___x_3870_ = v___x_3859_;
v_isShared_3871_ = v_isSharedCheck_3877_;
goto v_resetjp_3869_;
}
else
{
lean_inc(v_snapshotTasks_3868_);
lean_inc(v_infoState_3867_);
lean_inc(v_messages_3866_);
lean_inc(v_recordedDeps_3865_);
lean_inc(v_traceState_3864_);
lean_inc(v_auxDeclNGen_3863_);
lean_inc(v_ngen_3862_);
lean_inc(v_nextMacroScope_3861_);
lean_inc(v_env_3860_);
lean_dec(v___x_3859_);
v___x_3870_ = lean_box(0);
v_isShared_3871_ = v_isSharedCheck_3877_;
goto v_resetjp_3869_;
}
v_resetjp_3869_:
{
lean_object* v___x_3872_; lean_object* v___x_3874_; 
lean_inc(v_snd_3786_);
lean_inc(v_fst_3781_);
v___x_3872_ = l_Lean_MapDeclarationExtension_insert___redArg(v___x_3855_, v_env_3860_, v_fst_3781_, v_snd_3786_, v___x_3843_);
if (v_isShared_3871_ == 0)
{
lean_ctor_set(v___x_3870_, 5, v___x_3678_);
lean_ctor_set(v___x_3870_, 0, v___x_3872_);
v___x_3874_ = v___x_3870_;
goto v_reusejp_3873_;
}
else
{
lean_object* v_reuseFailAlloc_3876_; 
v_reuseFailAlloc_3876_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3876_, 0, v___x_3872_);
lean_ctor_set(v_reuseFailAlloc_3876_, 1, v_nextMacroScope_3861_);
lean_ctor_set(v_reuseFailAlloc_3876_, 2, v_ngen_3862_);
lean_ctor_set(v_reuseFailAlloc_3876_, 3, v_auxDeclNGen_3863_);
lean_ctor_set(v_reuseFailAlloc_3876_, 4, v_traceState_3864_);
lean_ctor_set(v_reuseFailAlloc_3876_, 5, v___x_3678_);
lean_ctor_set(v_reuseFailAlloc_3876_, 6, v_recordedDeps_3865_);
lean_ctor_set(v_reuseFailAlloc_3876_, 7, v_messages_3866_);
lean_ctor_set(v_reuseFailAlloc_3876_, 8, v_infoState_3867_);
lean_ctor_set(v_reuseFailAlloc_3876_, 9, v_snapshotTasks_3868_);
v___x_3874_ = v_reuseFailAlloc_3876_;
goto v_reusejp_3873_;
}
v_reusejp_3873_:
{
lean_object* v___x_3875_; 
v___x_3875_ = lean_st_ref_put(v___y_3841_, v___x_3874_);
v_exportedInfo_x3f_3820_ = v_exportedInfo_x3f_3681_;
v___y_3821_ = v___y_3840_;
v___y_3822_ = v___y_3841_;
goto v___jp_3819_;
}
}
}
}
else
{
lean_object* v_toCold_3844_; lean_object* v_options_3845_; uint8_t v_hasTrace_3846_; 
lean_dec_ref(v___x_3678_);
v_toCold_3844_ = lean_ctor_get(v___y_3840_, 0);
v_options_3845_ = lean_ctor_get(v_toCold_3844_, 2);
v_hasTrace_3846_ = lean_ctor_get_uint8(v_options_3845_, sizeof(void*)*1);
if (v_hasTrace_3846_ == 0)
{
lean_dec(v_cls_3677_);
v___y_3832_ = v___y_3840_;
v___y_3833_ = v___y_3841_;
goto v___jp_3831_;
}
else
{
lean_object* v_inheritedTraceOptions_3847_; lean_object* v___x_3848_; lean_object* v___x_3849_; uint8_t v___x_3850_; 
v_inheritedTraceOptions_3847_ = lean_ctor_get(v_toCold_3844_, 11);
v___x_3848_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0));
lean_inc(v_cls_3677_);
v___x_3849_ = l_Lean_Name_append(v___x_3848_, v_cls_3677_);
v___x_3850_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3847_, v_options_3845_, v___x_3849_);
lean_dec(v___x_3849_);
if (v___x_3850_ == 0)
{
lean_dec(v_cls_3677_);
v___y_3832_ = v___y_3840_;
v___y_3833_ = v___y_3841_;
goto v___jp_3831_;
}
else
{
lean_object* v___x_3851_; lean_object* v___x_3852_; 
v___x_3851_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3);
v___x_3852_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_3677_, v___x_3851_, v___y_3840_, v___y_3841_);
if (lean_ptr_tag(v___x_3852_) == 0)
{
lean_dec_ref_known(v___x_3852_, 1);
v___y_3832_ = v___y_3840_;
v___y_3833_ = v___y_3841_;
goto v___jp_3831_;
}
else
{
lean_del_object(v___x_3788_);
lean_dec(v_snd_3786_);
lean_dec(v_fst_3785_);
lean_dec(v_fst_3781_);
lean_dec(v_decl_3674_);
return v___x_3852_;
}
}
}
}
}
else
{
lean_object* v___x_3879_; lean_object* v___x_3880_; lean_object* v_a_3881_; uint8_t v___x_3882_; 
lean_dec(v_exportedInfo_x3f_3681_);
lean_dec_ref(v___x_3678_);
v___x_3879_ = l_Lean_ResolveName_backward_privateInPublic;
v___x_3880_ = l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3___redArg(v___x_3879_, v___y_3840_);
v_a_3881_ = lean_ctor_get(v___x_3880_, 0);
lean_inc(v_a_3881_);
lean_dec_ref(v___x_3880_);
v___x_3882_ = lean_unbox(v_a_3881_);
lean_dec(v_a_3881_);
if (v___x_3882_ == 0)
{
lean_object* v_toCold_3883_; lean_object* v_options_3884_; uint8_t v_hasTrace_3885_; 
v_toCold_3883_ = lean_ctor_get(v___y_3840_, 0);
v_options_3884_ = lean_ctor_get(v_toCold_3883_, 2);
v_hasTrace_3885_ = lean_ctor_get_uint8(v_options_3884_, sizeof(void*)*1);
if (v_hasTrace_3885_ == 0)
{
lean_dec(v_cls_3677_);
v_exportedInfo_x3f_3820_ = v___x_3679_;
v___y_3821_ = v___y_3840_;
v___y_3822_ = v___y_3841_;
goto v___jp_3819_;
}
else
{
lean_object* v_inheritedTraceOptions_3886_; lean_object* v___x_3887_; lean_object* v___x_3888_; uint8_t v___x_3889_; 
v_inheritedTraceOptions_3886_ = lean_ctor_get(v_toCold_3883_, 11);
v___x_3887_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0));
lean_inc(v_cls_3677_);
v___x_3888_ = l_Lean_Name_append(v___x_3887_, v_cls_3677_);
v___x_3889_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3886_, v_options_3884_, v___x_3888_);
lean_dec(v___x_3888_);
if (v___x_3889_ == 0)
{
lean_dec(v_cls_3677_);
v_exportedInfo_x3f_3820_ = v___x_3679_;
v___y_3821_ = v___y_3840_;
v___y_3822_ = v___y_3841_;
goto v___jp_3819_;
}
else
{
lean_object* v___x_3890_; lean_object* v___x_3891_; 
v___x_3890_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5);
v___x_3891_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_3677_, v___x_3890_, v___y_3840_, v___y_3841_);
if (lean_ptr_tag(v___x_3891_) == 0)
{
lean_dec_ref_known(v___x_3891_, 1);
v_exportedInfo_x3f_3820_ = v___x_3679_;
v___y_3821_ = v___y_3840_;
v___y_3822_ = v___y_3841_;
goto v___jp_3819_;
}
else
{
lean_del_object(v___x_3788_);
lean_dec(v_snd_3786_);
lean_dec(v_fst_3785_);
lean_dec(v_fst_3781_);
lean_dec(v___x_3679_);
lean_dec(v_decl_3674_);
return v___x_3891_;
}
}
}
}
else
{
lean_object* v_toCold_3892_; lean_object* v_options_3893_; uint8_t v_hasTrace_3894_; 
lean_dec(v___x_3679_);
v_toCold_3892_ = lean_ctor_get(v___y_3840_, 0);
v_options_3893_ = lean_ctor_get(v_toCold_3892_, 2);
v_hasTrace_3894_ = lean_ctor_get_uint8(v_options_3893_, sizeof(void*)*1);
if (v_hasTrace_3894_ == 0)
{
lean_dec(v_cls_3677_);
v___y_3836_ = v___y_3840_;
v___y_3837_ = v___y_3841_;
goto v___jp_3835_;
}
else
{
lean_object* v_inheritedTraceOptions_3895_; lean_object* v___x_3896_; lean_object* v___x_3897_; uint8_t v___x_3898_; 
v_inheritedTraceOptions_3895_ = lean_ctor_get(v_toCold_3892_, 11);
v___x_3896_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0));
lean_inc(v_cls_3677_);
v___x_3897_ = l_Lean_Name_append(v___x_3896_, v_cls_3677_);
v___x_3898_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3895_, v_options_3893_, v___x_3897_);
lean_dec(v___x_3897_);
if (v___x_3898_ == 0)
{
lean_dec(v_cls_3677_);
v___y_3836_ = v___y_3840_;
v___y_3837_ = v___y_3841_;
goto v___jp_3835_;
}
else
{
lean_object* v___x_3899_; lean_object* v___x_3900_; 
v___x_3899_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7);
v___x_3900_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_3677_, v___x_3899_, v___y_3840_, v___y_3841_);
if (lean_ptr_tag(v___x_3900_) == 0)
{
lean_dec_ref_known(v___x_3900_, 1);
v___y_3836_ = v___y_3840_;
v___y_3837_ = v___y_3841_;
goto v___jp_3835_;
}
else
{
lean_del_object(v___x_3788_);
lean_dec(v_snd_3786_);
lean_dec(v_fst_3785_);
lean_dec(v_fst_3781_);
lean_dec(v_decl_3674_);
return v___x_3900_;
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
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___boxed(lean_object* v_decl_3913_, lean_object* v_hasTrace_3914_, lean_object* v___x_3915_, lean_object* v_cls_3916_, lean_object* v___x_3917_, lean_object* v___x_3918_, lean_object* v_____x_3919_, lean_object* v_exportedInfo_x3f_3920_, lean_object* v___y_3921_, lean_object* v___y_3922_, lean_object* v___y_3923_){
_start:
{
uint8_t v_hasTrace_boxed_3924_; uint8_t v___x_53443__boxed_3925_; lean_object* v_res_3926_; 
v_hasTrace_boxed_3924_ = lean_unbox(v_hasTrace_3914_);
v___x_53443__boxed_3925_ = lean_unbox(v___x_3915_);
v_res_3926_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9(v_decl_3913_, v_hasTrace_boxed_3924_, v___x_53443__boxed_3925_, v_cls_3916_, v___x_3917_, v___x_3918_, v_____x_3919_, v_exportedInfo_x3f_3920_, v___y_3921_, v___y_3922_);
lean_dec(v___y_3922_);
lean_dec_ref(v___y_3921_);
return v_res_3926_;
}
}
static lean_object* _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1(void){
_start:
{
lean_object* v___x_3928_; lean_object* v___x_3929_; 
v___x_3928_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__0));
v___x_3929_ = l_Lean_stringToMessageData(v___x_3928_);
return v___x_3929_;
}
}
static lean_object* _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3(void){
_start:
{
lean_object* v___x_3931_; lean_object* v___x_3932_; 
v___x_3931_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__2));
v___x_3932_ = l_Lean_stringToMessageData(v___x_3931_);
return v___x_3932_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5(lean_object* v___f_3933_, uint8_t v___x_3934_, uint8_t v_forceExpose_3935_, lean_object* v___x_3936_, lean_object* v_cls_3937_, lean_object* v_defn_3938_, lean_object* v___y_3939_, lean_object* v___y_3940_){
_start:
{
lean_object* v_exportedInfo_x3f_3943_; lean_object* v___y_3944_; lean_object* v___y_3945_; lean_object* v___y_3955_; lean_object* v___y_3956_; lean_object* v___y_3957_; uint8_t v___y_3958_; uint8_t v___y_3963_; lean_object* v___x_3968_; lean_object* v_env_3969_; lean_object* v___x_3970_; 
v___x_3968_ = lean_st_ref_get(v___y_3940_);
v_env_3969_ = lean_ctor_get(v___x_3968_, 0);
lean_inc_ref(v_env_3969_);
lean_dec(v___x_3968_);
v___x_3970_ = lean_st_ref_get(v___y_3940_);
if (v_forceExpose_3935_ == 0)
{
lean_object* v_env_3971_; lean_object* v___x_3972_; uint8_t v_isModule_3973_; 
v_env_3971_ = lean_ctor_get(v___x_3970_, 0);
lean_inc_ref(v_env_3971_);
lean_dec(v___x_3970_);
v___x_3972_ = l_Lean_Environment_header(v_env_3969_);
lean_dec_ref(v_env_3969_);
v_isModule_3973_ = lean_ctor_get_uint8(v___x_3972_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_3972_);
if (v_isModule_3973_ == 0)
{
lean_dec_ref(v_env_3971_);
lean_dec(v_cls_3937_);
v_exportedInfo_x3f_3943_ = v___x_3936_;
v___y_3944_ = v___y_3939_;
v___y_3945_ = v___y_3940_;
goto v___jp_3942_;
}
else
{
uint8_t v_isExporting_3974_; 
v_isExporting_3974_ = lean_ctor_get_uint8(v_env_3971_, sizeof(void*)*13);
lean_dec_ref(v_env_3971_);
if (v_isExporting_3974_ == 0)
{
lean_object* v_toCold_3975_; lean_object* v_options_3976_; uint8_t v_hasTrace_3977_; 
lean_dec(v___x_3936_);
v_toCold_3975_ = lean_ctor_get(v___y_3939_, 0);
v_options_3976_ = lean_ctor_get(v_toCold_3975_, 2);
v_hasTrace_3977_ = lean_ctor_get_uint8(v_options_3976_, sizeof(void*)*1);
if (v_hasTrace_3977_ == 0)
{
lean_dec(v_cls_3937_);
v___y_3963_ = v_isModule_3973_;
goto v___jp_3962_;
}
else
{
lean_object* v_inheritedTraceOptions_3978_; lean_object* v___x_3979_; lean_object* v___x_3980_; uint8_t v___x_3981_; 
v_inheritedTraceOptions_3978_ = lean_ctor_get(v_toCold_3975_, 11);
v___x_3979_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0));
lean_inc(v_cls_3937_);
v___x_3980_ = l_Lean_Name_append(v___x_3979_, v_cls_3937_);
v___x_3981_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3978_, v_options_3976_, v___x_3980_);
lean_dec(v___x_3980_);
if (v___x_3981_ == 0)
{
lean_dec(v_cls_3937_);
v___y_3963_ = v_isModule_3973_;
goto v___jp_3962_;
}
else
{
lean_object* v_toConstantVal_3982_; lean_object* v_name_3983_; lean_object* v___x_3984_; lean_object* v___x_3985_; lean_object* v___x_3986_; lean_object* v___x_3987_; lean_object* v___x_3988_; lean_object* v___x_3989_; 
v_toConstantVal_3982_ = lean_ctor_get(v_defn_3938_, 0);
v_name_3983_ = lean_ctor_get(v_toConstantVal_3982_, 0);
v___x_3984_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1);
lean_inc(v_name_3983_);
v___x_3985_ = l_Lean_MessageData_ofName(v_name_3983_);
v___x_3986_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3986_, 0, v___x_3984_);
lean_ctor_set(v___x_3986_, 1, v___x_3985_);
v___x_3987_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3);
v___x_3988_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3988_, 0, v___x_3986_);
lean_ctor_set(v___x_3988_, 1, v___x_3987_);
v___x_3989_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_3937_, v___x_3988_, v___y_3939_, v___y_3940_);
if (lean_ptr_tag(v___x_3989_) == 0)
{
lean_dec_ref_known(v___x_3989_, 1);
v___y_3963_ = v_isModule_3973_;
goto v___jp_3962_;
}
else
{
lean_dec_ref(v_defn_3938_);
lean_dec_ref(v___f_3933_);
return v___x_3989_;
}
}
}
}
else
{
lean_dec(v_cls_3937_);
v_exportedInfo_x3f_3943_ = v___x_3936_;
v___y_3944_ = v___y_3939_;
v___y_3945_ = v___y_3940_;
goto v___jp_3942_;
}
}
}
else
{
lean_dec(v___x_3970_);
lean_dec_ref(v_env_3969_);
lean_dec(v_cls_3937_);
v_exportedInfo_x3f_3943_ = v___x_3936_;
v___y_3944_ = v___y_3939_;
v___y_3945_ = v___y_3940_;
goto v___jp_3942_;
}
v___jp_3942_:
{
lean_object* v_toConstantVal_3946_; lean_object* v_name_3947_; lean_object* v___x_3948_; uint8_t v___x_3949_; lean_object* v___x_3950_; lean_object* v___x_3951_; lean_object* v___x_3952_; lean_object* v___x_3953_; 
v_toConstantVal_3946_ = lean_ctor_get(v_defn_3938_, 0);
v_name_3947_ = lean_ctor_get(v_toConstantVal_3946_, 0);
lean_inc(v_name_3947_);
v___x_3948_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3948_, 0, v_defn_3938_);
v___x_3949_ = 0;
v___x_3950_ = lean_box(v___x_3949_);
v___x_3951_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3951_, 0, v___x_3948_);
lean_ctor_set(v___x_3951_, 1, v___x_3950_);
v___x_3952_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3952_, 0, v_name_3947_);
lean_ctor_set(v___x_3952_, 1, v___x_3951_);
lean_inc(v___y_3945_);
lean_inc_ref(v___y_3944_);
v___x_3953_ = lean_apply_5(v___f_3933_, v___x_3952_, v_exportedInfo_x3f_3943_, v___y_3944_, v___y_3945_, lean_box(0));
return v___x_3953_;
}
v___jp_3954_:
{
lean_object* v___x_3959_; lean_object* v___x_3960_; lean_object* v___x_3961_; 
v___x_3959_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3959_, 0, v___y_3955_);
lean_ctor_set_uint8(v___x_3959_, sizeof(void*)*1, v___y_3958_);
v___x_3960_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3960_, 0, v___x_3959_);
v___x_3961_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3961_, 0, v___x_3960_);
v_exportedInfo_x3f_3943_ = v___x_3961_;
v___y_3944_ = v___y_3956_;
v___y_3945_ = v___y_3957_;
goto v___jp_3942_;
}
v___jp_3962_:
{
lean_object* v_toConstantVal_3964_; uint8_t v_safety_3965_; uint8_t v___x_3966_; uint8_t v___x_3967_; 
v_toConstantVal_3964_ = lean_ctor_get(v_defn_3938_, 0);
v_safety_3965_ = lean_ctor_get_uint8(v_defn_3938_, sizeof(void*)*4);
v___x_3966_ = 1;
v___x_3967_ = l_Lean_instBEqDefinitionSafety_beq(v_safety_3965_, v___x_3966_);
if (v___x_3967_ == 0)
{
lean_inc_ref(v_toConstantVal_3964_);
v___y_3955_ = v_toConstantVal_3964_;
v___y_3956_ = v___y_3939_;
v___y_3957_ = v___y_3940_;
v___y_3958_ = v___y_3963_;
goto v___jp_3954_;
}
else
{
lean_inc_ref(v_toConstantVal_3964_);
v___y_3955_ = v_toConstantVal_3964_;
v___y_3956_ = v___y_3939_;
v___y_3957_ = v___y_3940_;
v___y_3958_ = v___x_3934_;
goto v___jp_3954_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___boxed(lean_object* v___f_3990_, lean_object* v___x_3991_, lean_object* v_forceExpose_3992_, lean_object* v___x_3993_, lean_object* v_cls_3994_, lean_object* v_defn_3995_, lean_object* v___y_3996_, lean_object* v___y_3997_, lean_object* v___y_3998_){
_start:
{
uint8_t v___x_53911__boxed_3999_; uint8_t v_forceExpose_boxed_4000_; lean_object* v_res_4001_; 
v___x_53911__boxed_3999_ = lean_unbox(v___x_3991_);
v_forceExpose_boxed_4000_ = lean_unbox(v_forceExpose_3992_);
v_res_4001_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5(v___f_3990_, v___x_53911__boxed_3999_, v_forceExpose_boxed_4000_, v___x_3993_, v_cls_3994_, v_defn_3995_, v___y_3996_, v___y_3997_);
lean_dec(v___y_3997_);
lean_dec_ref(v___y_3996_);
return v_res_4001_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__6(lean_object* v_val_4002_, lean_object* v___f_4003_, lean_object* v_____r_4004_, lean_object* v_exportedInfo_x3f_4005_, lean_object* v___y_4006_, lean_object* v___y_4007_){
_start:
{
lean_object* v_toConstantVal_4009_; lean_object* v_name_4010_; lean_object* v___x_4011_; uint8_t v___x_4012_; lean_object* v___x_4013_; lean_object* v___x_4014_; lean_object* v___x_4015_; lean_object* v___x_4016_; 
v_toConstantVal_4009_ = lean_ctor_get(v_val_4002_, 0);
v_name_4010_ = lean_ctor_get(v_toConstantVal_4009_, 0);
lean_inc(v_name_4010_);
v___x_4011_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_4011_, 0, v_val_4002_);
v___x_4012_ = 1;
v___x_4013_ = lean_box(v___x_4012_);
v___x_4014_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4014_, 0, v___x_4011_);
lean_ctor_set(v___x_4014_, 1, v___x_4013_);
v___x_4015_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4015_, 0, v_name_4010_);
lean_ctor_set(v___x_4015_, 1, v___x_4014_);
lean_inc(v___y_4007_);
lean_inc_ref(v___y_4006_);
v___x_4016_ = lean_apply_5(v___f_4003_, v___x_4015_, v_exportedInfo_x3f_4005_, v___y_4006_, v___y_4007_, lean_box(0));
return v___x_4016_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__6___boxed(lean_object* v_val_4017_, lean_object* v___f_4018_, lean_object* v_____r_4019_, lean_object* v_exportedInfo_x3f_4020_, lean_object* v___y_4021_, lean_object* v___y_4022_, lean_object* v___y_4023_){
_start:
{
lean_object* v_res_4024_; 
v_res_4024_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__6(v_val_4017_, v___f_4018_, v_____r_4019_, v_exportedInfo_x3f_4020_, v___y_4021_, v___y_4022_);
lean_dec(v___y_4022_);
lean_dec_ref(v___y_4021_);
return v_res_4024_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__7(lean_object* v_val_4025_, uint8_t v___x_4026_, lean_object* v___f_4027_, lean_object* v_____r_4028_, lean_object* v___y_4029_, lean_object* v___y_4030_){
_start:
{
lean_object* v_toConstantVal_4032_; lean_object* v___x_4033_; lean_object* v___x_4034_; lean_object* v___x_4035_; lean_object* v___x_4036_; lean_object* v___x_4037_; 
v_toConstantVal_4032_ = lean_ctor_get(v_val_4025_, 0);
lean_inc_ref(v_toConstantVal_4032_);
v___x_4033_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4033_, 0, v_toConstantVal_4032_);
lean_ctor_set_uint8(v___x_4033_, sizeof(void*)*1, v___x_4026_);
v___x_4034_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4034_, 0, v___x_4033_);
v___x_4035_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4035_, 0, v___x_4034_);
v___x_4036_ = lean_box(0);
lean_inc(v___y_4030_);
lean_inc_ref(v___y_4029_);
v___x_4037_ = lean_apply_5(v___f_4027_, v___x_4036_, v___x_4035_, v___y_4029_, v___y_4030_, lean_box(0));
return v___x_4037_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__7___boxed(lean_object* v_val_4038_, lean_object* v___x_4039_, lean_object* v___f_4040_, lean_object* v_____r_4041_, lean_object* v___y_4042_, lean_object* v___y_4043_, lean_object* v___y_4044_){
_start:
{
uint8_t v___x_54036__boxed_4045_; lean_object* v_res_4046_; 
v___x_54036__boxed_4045_ = lean_unbox(v___x_4039_);
v_res_4046_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__7(v_val_4038_, v___x_54036__boxed_4045_, v___f_4040_, v_____r_4041_, v___y_4042_, v___y_4043_);
lean_dec(v___y_4043_);
lean_dec_ref(v___y_4042_);
lean_dec_ref(v_val_4038_);
return v_res_4046_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__8(lean_object* v_val_4047_, lean_object* v___f_4048_, lean_object* v_____r_4049_, lean_object* v_exportedInfo_x3f_4050_, lean_object* v___y_4051_, lean_object* v___y_4052_){
_start:
{
lean_object* v_toConstantVal_4054_; lean_object* v_name_4055_; lean_object* v___x_4056_; uint8_t v___x_4057_; lean_object* v___x_4058_; lean_object* v___x_4059_; lean_object* v___x_4060_; lean_object* v___x_4061_; 
v_toConstantVal_4054_ = lean_ctor_get(v_val_4047_, 0);
v_name_4055_ = lean_ctor_get(v_toConstantVal_4054_, 0);
lean_inc(v_name_4055_);
v___x_4056_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4056_, 0, v_val_4047_);
v___x_4057_ = 3;
v___x_4058_ = lean_box(v___x_4057_);
v___x_4059_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4059_, 0, v___x_4056_);
lean_ctor_set(v___x_4059_, 1, v___x_4058_);
v___x_4060_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4060_, 0, v_name_4055_);
lean_ctor_set(v___x_4060_, 1, v___x_4059_);
lean_inc(v___y_4052_);
lean_inc_ref(v___y_4051_);
v___x_4061_ = lean_apply_5(v___f_4048_, v___x_4060_, v_exportedInfo_x3f_4050_, v___y_4051_, v___y_4052_, lean_box(0));
return v___x_4061_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__8___boxed(lean_object* v_val_4062_, lean_object* v___f_4063_, lean_object* v_____r_4064_, lean_object* v_exportedInfo_x3f_4065_, lean_object* v___y_4066_, lean_object* v___y_4067_, lean_object* v___y_4068_){
_start:
{
lean_object* v_res_4069_; 
v_res_4069_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__8(v_val_4062_, v___f_4063_, v_____r_4064_, v_exportedInfo_x3f_4065_, v___y_4066_, v___y_4067_);
lean_dec(v___y_4067_);
lean_dec_ref(v___y_4066_);
return v_res_4069_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__10(lean_object* v_val_4070_, lean_object* v___f_4071_, lean_object* v_____r_4072_, lean_object* v___y_4073_, lean_object* v___y_4074_){
_start:
{
lean_object* v_toConstantVal_4076_; uint8_t v_isUnsafe_4077_; lean_object* v___x_4078_; lean_object* v___x_4079_; lean_object* v___x_4080_; lean_object* v___x_4081_; lean_object* v___x_4082_; 
v_toConstantVal_4076_ = lean_ctor_get(v_val_4070_, 0);
v_isUnsafe_4077_ = lean_ctor_get_uint8(v_val_4070_, sizeof(void*)*3);
lean_inc_ref(v_toConstantVal_4076_);
v___x_4078_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4078_, 0, v_toConstantVal_4076_);
lean_ctor_set_uint8(v___x_4078_, sizeof(void*)*1, v_isUnsafe_4077_);
v___x_4079_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4079_, 0, v___x_4078_);
v___x_4080_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4080_, 0, v___x_4079_);
v___x_4081_ = lean_box(0);
lean_inc(v___y_4074_);
lean_inc_ref(v___y_4073_);
v___x_4082_ = lean_apply_5(v___f_4071_, v___x_4081_, v___x_4080_, v___y_4073_, v___y_4074_, lean_box(0));
return v___x_4082_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__10___boxed(lean_object* v_val_4083_, lean_object* v___f_4084_, lean_object* v_____r_4085_, lean_object* v___y_4086_, lean_object* v___y_4087_, lean_object* v___y_4088_){
_start:
{
lean_object* v_res_4089_; 
v_res_4089_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__10(v_val_4083_, v___f_4084_, v_____r_4085_, v___y_4086_, v___y_4087_);
lean_dec(v___y_4087_);
lean_dec_ref(v___y_4086_);
lean_dec_ref(v_val_4083_);
return v_res_4089_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__14(lean_object* v_decl_4090_, uint8_t v___x_4091_, lean_object* v_cls_4092_, lean_object* v___x_4093_, lean_object* v___x_4094_, lean_object* v_____x_4095_, lean_object* v_exportedInfo_x3f_4096_, lean_object* v___y_4097_, lean_object* v___y_4098_){
_start:
{
lean_object* v___y_4101_; lean_object* v___y_4102_; lean_object* v_a_4103_; lean_object* v___y_4114_; lean_object* v___y_4115_; lean_object* v___y_4116_; uint8_t v___y_4117_; lean_object* v___y_4118_; lean_object* v___y_4119_; lean_object* v___y_4120_; lean_object* v___y_4121_; lean_object* v___y_4122_; lean_object* v___y_4123_; lean_object* v___y_4124_; lean_object* v___y_4125_; lean_object* v_snd_4196_; lean_object* v_fst_4197_; lean_object* v___x_4199_; uint8_t v_isShared_4200_; uint8_t v_isSharedCheck_4329_; 
v_snd_4196_ = lean_ctor_get(v_____x_4095_, 1);
v_fst_4197_ = lean_ctor_get(v_____x_4095_, 0);
v_isSharedCheck_4329_ = !lean_is_exclusive(v_____x_4095_);
if (v_isSharedCheck_4329_ == 0)
{
v___x_4199_ = v_____x_4095_;
v_isShared_4200_ = v_isSharedCheck_4329_;
goto v_resetjp_4198_;
}
else
{
lean_inc(v_snd_4196_);
lean_inc(v_fst_4197_);
lean_dec(v_____x_4095_);
v___x_4199_ = lean_box(0);
v_isShared_4200_ = v_isSharedCheck_4329_;
goto v_resetjp_4198_;
}
v___jp_4100_:
{
lean_object* v___x_4104_; lean_object* v___x_4106_; uint8_t v_isShared_4107_; uint8_t v_isSharedCheck_4111_; 
v___x_4104_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_4101_, v___y_4102_);
v_isSharedCheck_4111_ = !lean_is_exclusive(v___x_4104_);
if (v_isSharedCheck_4111_ == 0)
{
lean_object* v_unused_4112_; 
v_unused_4112_ = lean_ctor_get(v___x_4104_, 0);
lean_dec(v_unused_4112_);
v___x_4106_ = v___x_4104_;
v_isShared_4107_ = v_isSharedCheck_4111_;
goto v_resetjp_4105_;
}
else
{
lean_dec(v___x_4104_);
v___x_4106_ = lean_box(0);
v_isShared_4107_ = v_isSharedCheck_4111_;
goto v_resetjp_4105_;
}
v_resetjp_4105_:
{
lean_object* v___x_4109_; 
if (v_isShared_4107_ == 0)
{
lean_ctor_set_tag(v___x_4106_, 1);
lean_ctor_set(v___x_4106_, 0, v_a_4103_);
v___x_4109_ = v___x_4106_;
goto v_reusejp_4108_;
}
else
{
lean_object* v_reuseFailAlloc_4110_; 
v_reuseFailAlloc_4110_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4110_, 0, v_a_4103_);
v___x_4109_ = v_reuseFailAlloc_4110_;
goto v_reusejp_4108_;
}
v_reusejp_4108_:
{
return v___x_4109_;
}
}
}
v___jp_4113_:
{
lean_object* v___x_4126_; 
lean_inc_ref(v___y_4122_);
v___x_4126_ = l_Lean_Environment_AddConstAsyncResult_commitConst(v___y_4119_, v___y_4122_, v___y_4124_, v___y_4125_);
if (lean_ptr_tag(v___x_4126_) == 0)
{
lean_object* v___x_4127_; lean_object* v___x_4129_; uint8_t v_isShared_4130_; uint8_t v_isSharedCheck_4182_; 
lean_dec_ref_known(v___x_4126_, 1);
lean_dec(v___y_4116_);
lean_inc_ref(v___y_4114_);
v___x_4127_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_4114_, v___y_4115_);
v_isSharedCheck_4182_ = !lean_is_exclusive(v___x_4127_);
if (v_isSharedCheck_4182_ == 0)
{
lean_object* v_unused_4183_; 
v_unused_4183_ = lean_ctor_get(v___x_4127_, 0);
lean_dec(v_unused_4183_);
v___x_4129_ = v___x_4127_;
v_isShared_4130_ = v_isSharedCheck_4182_;
goto v_resetjp_4128_;
}
else
{
lean_dec(v___x_4127_);
v___x_4129_ = lean_box(0);
v_isShared_4130_ = v_isSharedCheck_4182_;
goto v_resetjp_4128_;
}
v_resetjp_4128_:
{
lean_object* v___x_4131_; lean_object* v___x_4132_; uint8_t v___x_4133_; 
v___x_4131_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_4118_);
v___x_4132_ = l_Lean_Elab_async;
v___x_4133_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v___x_4131_, v___x_4132_);
lean_dec_ref(v___x_4131_);
if (v___x_4133_ == 0)
{
lean_object* v___x_4134_; lean_object* v_r_4135_; 
lean_del_object(v___x_4129_);
lean_dec_ref(v___y_4123_);
lean_dec_ref(v___y_4120_);
v___x_4134_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_4122_, v___y_4115_);
lean_dec_ref(v___x_4134_);
v_r_4135_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_4090_, v___y_4118_, v___y_4115_);
if (lean_ptr_tag(v_r_4135_) == 0)
{
lean_object* v_a_4136_; lean_object* v___x_4138_; uint8_t v_isShared_4139_; uint8_t v_isSharedCheck_4154_; 
v_a_4136_ = lean_ctor_get(v_r_4135_, 0);
v_isSharedCheck_4154_ = !lean_is_exclusive(v_r_4135_);
if (v_isSharedCheck_4154_ == 0)
{
v___x_4138_ = v_r_4135_;
v_isShared_4139_ = v_isSharedCheck_4154_;
goto v_resetjp_4137_;
}
else
{
lean_inc(v_a_4136_);
lean_dec(v_r_4135_);
v___x_4138_ = lean_box(0);
v_isShared_4139_ = v_isSharedCheck_4154_;
goto v_resetjp_4137_;
}
v_resetjp_4137_:
{
lean_object* v___x_4141_; 
lean_inc(v_a_4136_);
if (v_isShared_4139_ == 0)
{
lean_ctor_set_tag(v___x_4138_, 1);
v___x_4141_ = v___x_4138_;
goto v_reusejp_4140_;
}
else
{
lean_object* v_reuseFailAlloc_4153_; 
v_reuseFailAlloc_4153_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4153_, 0, v_a_4136_);
v___x_4141_ = v_reuseFailAlloc_4153_;
goto v_reusejp_4140_;
}
v_reusejp_4140_:
{
lean_object* v___x_4142_; 
v___x_4142_ = lean_apply_2(v___y_4121_, v___x_4141_, lean_box(0));
if (lean_ptr_tag(v___x_4142_) == 0)
{
lean_object* v___x_4143_; lean_object* v___x_4145_; uint8_t v_isShared_4146_; uint8_t v_isSharedCheck_4150_; 
lean_dec_ref_known(v___x_4142_, 1);
v___x_4143_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_4114_, v___y_4115_);
v_isSharedCheck_4150_ = !lean_is_exclusive(v___x_4143_);
if (v_isSharedCheck_4150_ == 0)
{
lean_object* v_unused_4151_; 
v_unused_4151_ = lean_ctor_get(v___x_4143_, 0);
lean_dec(v_unused_4151_);
v___x_4145_ = v___x_4143_;
v_isShared_4146_ = v_isSharedCheck_4150_;
goto v_resetjp_4144_;
}
else
{
lean_dec(v___x_4143_);
v___x_4145_ = lean_box(0);
v_isShared_4146_ = v_isSharedCheck_4150_;
goto v_resetjp_4144_;
}
v_resetjp_4144_:
{
lean_object* v___x_4148_; 
if (v_isShared_4146_ == 0)
{
lean_ctor_set(v___x_4145_, 0, v_a_4136_);
v___x_4148_ = v___x_4145_;
goto v_reusejp_4147_;
}
else
{
lean_object* v_reuseFailAlloc_4149_; 
v_reuseFailAlloc_4149_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4149_, 0, v_a_4136_);
v___x_4148_ = v_reuseFailAlloc_4149_;
goto v_reusejp_4147_;
}
v_reusejp_4147_:
{
return v___x_4148_;
}
}
}
else
{
lean_object* v_a_4152_; 
lean_dec(v_a_4136_);
v_a_4152_ = lean_ctor_get(v___x_4142_, 0);
lean_inc(v_a_4152_);
lean_dec_ref_known(v___x_4142_, 1);
v___y_4101_ = v___y_4114_;
v___y_4102_ = v___y_4115_;
v_a_4103_ = v_a_4152_;
goto v___jp_4100_;
}
}
}
}
else
{
lean_object* v_a_4155_; lean_object* v___x_4156_; lean_object* v___x_4157_; 
v_a_4155_ = lean_ctor_get(v_r_4135_, 0);
lean_inc(v_a_4155_);
lean_dec_ref_known(v_r_4135_, 1);
v___x_4156_ = lean_box(0);
v___x_4157_ = lean_apply_2(v___y_4121_, v___x_4156_, lean_box(0));
if (lean_ptr_tag(v___x_4157_) == 0)
{
lean_dec_ref_known(v___x_4157_, 1);
v___y_4101_ = v___y_4114_;
v___y_4102_ = v___y_4115_;
v_a_4103_ = v_a_4155_;
goto v___jp_4100_;
}
else
{
lean_object* v_a_4158_; 
lean_dec(v_a_4155_);
v_a_4158_ = lean_ctor_get(v___x_4157_, 0);
lean_inc(v_a_4158_);
lean_dec_ref_known(v___x_4157_, 1);
v___y_4101_ = v___y_4114_;
v___y_4102_ = v___y_4115_;
v_a_4103_ = v_a_4158_;
goto v___jp_4100_;
}
}
}
else
{
lean_object* v___x_4159_; lean_object* v___x_4161_; 
lean_dec_ref(v___y_4122_);
lean_dec_ref(v___y_4121_);
lean_dec_ref(v___y_4114_);
lean_dec(v_decl_4090_);
v___x_4159_ = l_IO_CancelToken_new();
if (v_isShared_4130_ == 0)
{
lean_ctor_set_tag(v___x_4129_, 1);
lean_ctor_set(v___x_4129_, 0, v___x_4159_);
v___x_4161_ = v___x_4129_;
goto v_reusejp_4160_;
}
else
{
lean_object* v_reuseFailAlloc_4181_; 
v_reuseFailAlloc_4181_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4181_, 0, v___x_4159_);
v___x_4161_ = v_reuseFailAlloc_4181_;
goto v_reusejp_4160_;
}
v_reusejp_4160_:
{
lean_object* v___x_4162_; lean_object* v___x_4163_; lean_object* v___x_4164_; lean_object* v___x_4165_; 
v___x_4162_ = lean_unsigned_to_nat(0u);
v___x_4163_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__1));
v___x_4164_ = l_Lean_Name_toString(v___x_4163_, v___x_4091_);
lean_inc_ref(v___x_4161_);
v___x_4165_ = l_Lean_Core_wrapAsyncAsSnapshot___redArg(v___y_4120_, v___x_4161_, v___x_4164_, v___y_4118_, v___y_4115_);
if (lean_ptr_tag(v___x_4165_) == 0)
{
lean_object* v_a_4166_; lean_object* v_checked_4167_; lean_object* v___x_4168_; lean_object* v___x_4169_; lean_object* v___x_4170_; lean_object* v___x_4171_; lean_object* v___x_4172_; 
v_a_4166_ = lean_ctor_get(v___x_4165_, 0);
lean_inc(v_a_4166_);
lean_dec_ref_known(v___x_4165_, 1);
v_checked_4167_ = lean_ctor_get(v___y_4123_, 2);
lean_inc_ref(v_checked_4167_);
lean_dec_ref(v___y_4123_);
v___x_4168_ = lean_io_map_task(v_a_4166_, v_checked_4167_, v___x_4162_, v___y_4117_);
v___x_4169_ = lean_box(0);
v___x_4170_ = lean_box(2);
v___x_4171_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_4171_, 0, v___x_4169_);
lean_ctor_set(v___x_4171_, 1, v___x_4170_);
lean_ctor_set(v___x_4171_, 2, v___x_4161_);
lean_ctor_set(v___x_4171_, 3, v___x_4168_);
v___x_4172_ = l_Lean_Core_logSnapshotTask___redArg(v___x_4171_, v___y_4115_);
return v___x_4172_;
}
else
{
lean_object* v_a_4173_; lean_object* v___x_4175_; uint8_t v_isShared_4176_; uint8_t v_isSharedCheck_4180_; 
lean_dec_ref(v___x_4161_);
lean_dec_ref(v___y_4123_);
v_a_4173_ = lean_ctor_get(v___x_4165_, 0);
v_isSharedCheck_4180_ = !lean_is_exclusive(v___x_4165_);
if (v_isSharedCheck_4180_ == 0)
{
v___x_4175_ = v___x_4165_;
v_isShared_4176_ = v_isSharedCheck_4180_;
goto v_resetjp_4174_;
}
else
{
lean_inc(v_a_4173_);
lean_dec(v___x_4165_);
v___x_4175_ = lean_box(0);
v_isShared_4176_ = v_isSharedCheck_4180_;
goto v_resetjp_4174_;
}
v_resetjp_4174_:
{
lean_object* v___x_4178_; 
if (v_isShared_4176_ == 0)
{
v___x_4178_ = v___x_4175_;
goto v_reusejp_4177_;
}
else
{
lean_object* v_reuseFailAlloc_4179_; 
v_reuseFailAlloc_4179_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4179_, 0, v_a_4173_);
v___x_4178_ = v_reuseFailAlloc_4179_;
goto v_reusejp_4177_;
}
v_reusejp_4177_:
{
return v___x_4178_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_4184_; lean_object* v___x_4186_; uint8_t v_isShared_4187_; uint8_t v_isSharedCheck_4195_; 
lean_dec_ref(v___y_4123_);
lean_dec_ref(v___y_4122_);
lean_dec_ref(v___y_4121_);
lean_dec_ref(v___y_4120_);
lean_dec_ref(v___y_4114_);
lean_dec(v_decl_4090_);
v_a_4184_ = lean_ctor_get(v___x_4126_, 0);
v_isSharedCheck_4195_ = !lean_is_exclusive(v___x_4126_);
if (v_isSharedCheck_4195_ == 0)
{
v___x_4186_ = v___x_4126_;
v_isShared_4187_ = v_isSharedCheck_4195_;
goto v_resetjp_4185_;
}
else
{
lean_inc(v_a_4184_);
lean_dec(v___x_4126_);
v___x_4186_ = lean_box(0);
v_isShared_4187_ = v_isSharedCheck_4195_;
goto v_resetjp_4185_;
}
v_resetjp_4185_:
{
lean_object* v___x_4188_; lean_object* v___x_4189_; lean_object* v___x_4190_; lean_object* v___x_4191_; lean_object* v___x_4193_; 
v___x_4188_ = lean_io_error_to_string(v_a_4184_);
v___x_4189_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4189_, 0, v___x_4188_);
v___x_4190_ = l_Lean_MessageData_ofFormat(v___x_4189_);
v___x_4191_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4191_, 0, v___y_4116_);
lean_ctor_set(v___x_4191_, 1, v___x_4190_);
if (v_isShared_4187_ == 0)
{
lean_ctor_set(v___x_4186_, 0, v___x_4191_);
v___x_4193_ = v___x_4186_;
goto v_reusejp_4192_;
}
else
{
lean_object* v_reuseFailAlloc_4194_; 
v_reuseFailAlloc_4194_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4194_, 0, v___x_4191_);
v___x_4193_ = v_reuseFailAlloc_4194_;
goto v_reusejp_4192_;
}
v_reusejp_4192_:
{
return v___x_4193_;
}
}
}
}
v_resetjp_4198_:
{
lean_object* v_fst_4201_; lean_object* v_snd_4202_; lean_object* v___x_4204_; uint8_t v_isShared_4205_; uint8_t v_isSharedCheck_4328_; 
v_fst_4201_ = lean_ctor_get(v_snd_4196_, 0);
v_snd_4202_ = lean_ctor_get(v_snd_4196_, 1);
v_isSharedCheck_4328_ = !lean_is_exclusive(v_snd_4196_);
if (v_isSharedCheck_4328_ == 0)
{
v___x_4204_ = v_snd_4196_;
v_isShared_4205_ = v_isSharedCheck_4328_;
goto v_resetjp_4203_;
}
else
{
lean_inc(v_snd_4202_);
lean_inc(v_fst_4201_);
lean_dec(v_snd_4196_);
v___x_4204_ = lean_box(0);
v_isShared_4205_ = v_isSharedCheck_4328_;
goto v_resetjp_4203_;
}
v_resetjp_4203_:
{
lean_object* v___y_4207_; lean_object* v___y_4208_; lean_object* v___y_4209_; lean_object* v___y_4210_; lean_object* v___y_4211_; lean_object* v_exportedInfo_x3f_4237_; lean_object* v___y_4238_; lean_object* v___y_4239_; lean_object* v___y_4249_; lean_object* v___y_4250_; lean_object* v___y_4253_; lean_object* v___y_4254_; lean_object* v___y_4257_; lean_object* v___y_4258_; lean_object* v___x_4318_; lean_object* v_env_4319_; uint8_t v___x_4320_; 
v___x_4318_ = lean_st_ref_get(v___y_4098_);
v_env_4319_ = lean_ctor_get(v___x_4318_, 0);
lean_inc_ref(v_env_4319_);
lean_dec(v___x_4318_);
v___x_4320_ = l_Lean_Environment_containsOnBranch(v_env_4319_, v_fst_4197_);
lean_dec_ref(v_env_4319_);
if (v___x_4320_ == 0)
{
lean_del_object(v___x_4199_);
v___y_4257_ = v___y_4097_;
v___y_4258_ = v___y_4098_;
goto v___jp_4256_;
}
else
{
lean_object* v___x_4321_; lean_object* v_env_4322_; lean_object* v___x_4323_; lean_object* v___x_4325_; 
lean_del_object(v___x_4204_);
lean_dec(v_snd_4202_);
lean_dec(v_fst_4201_);
lean_dec(v_exportedInfo_x3f_4096_);
lean_dec(v___x_4094_);
lean_dec_ref(v___x_4093_);
lean_dec(v_cls_4092_);
lean_dec(v_decl_4090_);
v___x_4321_ = lean_st_ref_get(v___y_4098_);
v_env_4322_ = lean_ctor_get(v___x_4321_, 0);
lean_inc_ref(v_env_4322_);
lean_dec(v___x_4321_);
v___x_4323_ = lean_elab_environment_to_kernel_env(v_env_4322_);
lean_dec_ref(v_env_4322_);
if (v_isShared_4200_ == 0)
{
lean_ctor_set_tag(v___x_4199_, 1);
lean_ctor_set(v___x_4199_, 1, v_fst_4197_);
lean_ctor_set(v___x_4199_, 0, v___x_4323_);
v___x_4325_ = v___x_4199_;
goto v_reusejp_4324_;
}
else
{
lean_object* v_reuseFailAlloc_4327_; 
v_reuseFailAlloc_4327_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4327_, 0, v___x_4323_);
lean_ctor_set(v_reuseFailAlloc_4327_, 1, v_fst_4197_);
v___x_4325_ = v_reuseFailAlloc_4327_;
goto v_reusejp_4324_;
}
v_reusejp_4324_:
{
lean_object* v___x_4326_; 
v___x_4326_ = l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0___redArg(v___x_4325_, v___y_4097_, v___y_4098_);
return v___x_4326_;
}
}
v___jp_4206_:
{
lean_object* v_ref_4212_; uint8_t v___x_4213_; uint8_t v___x_4214_; lean_object* v___x_4215_; 
v_ref_4212_ = lean_ctor_get(v___y_4207_, 2);
v___x_4213_ = 0;
v___x_4214_ = lean_unbox(v_snd_4202_);
lean_dec(v_snd_4202_);
lean_inc_ref(v___y_4210_);
v___x_4215_ = l_Lean_Environment_addConstAsync(v___y_4210_, v_fst_4197_, v___x_4214_, v___y_4211_, v___x_4213_, v___x_4091_);
if (lean_ptr_tag(v___x_4215_) == 0)
{
lean_object* v_a_4216_; lean_object* v_mainEnv_4217_; lean_object* v_asyncEnv_4218_; lean_object* v___f_4219_; lean_object* v___f_4220_; lean_object* v___x_4221_; 
lean_del_object(v___x_4204_);
v_a_4216_ = lean_ctor_get(v___x_4215_, 0);
lean_inc_n(v_a_4216_, 3);
lean_dec_ref_known(v___x_4215_, 1);
v_mainEnv_4217_ = lean_ctor_get(v_a_4216_, 0);
lean_inc_ref(v_mainEnv_4217_);
v_asyncEnv_4218_ = lean_ctor_get(v_a_4216_, 1);
lean_inc_ref_n(v_asyncEnv_4218_, 2);
lean_inc(v_ref_4212_);
lean_inc(v___y_4208_);
v___f_4219_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__0___boxed), 5, 3);
lean_closure_set(v___f_4219_, 0, v___y_4208_);
lean_closure_set(v___f_4219_, 1, v_a_4216_);
lean_closure_set(v___f_4219_, 2, v_ref_4212_);
lean_inc(v_decl_4090_);
v___f_4220_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__2___boxed), 7, 3);
lean_closure_set(v___f_4220_, 0, v_a_4216_);
lean_closure_set(v___f_4220_, 1, v_asyncEnv_4218_);
lean_closure_set(v___f_4220_, 2, v_decl_4090_);
v___x_4221_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4221_, 0, v_fst_4201_);
if (!lean_is_scalar(v___y_4209_))
{
lean_inc(v_ref_4212_);
v___y_4114_ = v_mainEnv_4217_;
v___y_4115_ = v___y_4208_;
v___y_4116_ = v_ref_4212_;
v___y_4117_ = v___x_4213_;
v___y_4118_ = v___y_4207_;
v___y_4119_ = v_a_4216_;
v___y_4120_ = v___f_4220_;
v___y_4121_ = v___f_4219_;
v___y_4122_ = v_asyncEnv_4218_;
v___y_4123_ = v___y_4210_;
v___y_4124_ = v___x_4221_;
v___y_4125_ = v___y_4209_;
goto v___jp_4113_;
}
else
{
lean_inc_ref(v___x_4221_);
lean_inc(v_ref_4212_);
v___y_4114_ = v_mainEnv_4217_;
v___y_4115_ = v___y_4208_;
v___y_4116_ = v_ref_4212_;
v___y_4117_ = v___x_4213_;
v___y_4118_ = v___y_4207_;
v___y_4119_ = v_a_4216_;
v___y_4120_ = v___f_4220_;
v___y_4121_ = v___f_4219_;
v___y_4122_ = v_asyncEnv_4218_;
v___y_4123_ = v___y_4210_;
v___y_4124_ = v___x_4221_;
v___y_4125_ = v___x_4221_;
goto v___jp_4113_;
}
}
else
{
lean_object* v_a_4222_; lean_object* v___x_4224_; uint8_t v_isShared_4225_; uint8_t v_isSharedCheck_4235_; 
lean_dec_ref(v___y_4210_);
lean_dec(v___y_4209_);
lean_dec(v_fst_4201_);
lean_dec(v_decl_4090_);
v_a_4222_ = lean_ctor_get(v___x_4215_, 0);
v_isSharedCheck_4235_ = !lean_is_exclusive(v___x_4215_);
if (v_isSharedCheck_4235_ == 0)
{
v___x_4224_ = v___x_4215_;
v_isShared_4225_ = v_isSharedCheck_4235_;
goto v_resetjp_4223_;
}
else
{
lean_inc(v_a_4222_);
lean_dec(v___x_4215_);
v___x_4224_ = lean_box(0);
v_isShared_4225_ = v_isSharedCheck_4235_;
goto v_resetjp_4223_;
}
v_resetjp_4223_:
{
lean_object* v___x_4226_; lean_object* v___x_4227_; lean_object* v___x_4228_; lean_object* v___x_4230_; 
v___x_4226_ = lean_io_error_to_string(v_a_4222_);
v___x_4227_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4227_, 0, v___x_4226_);
v___x_4228_ = l_Lean_MessageData_ofFormat(v___x_4227_);
lean_inc(v_ref_4212_);
if (v_isShared_4205_ == 0)
{
lean_ctor_set(v___x_4204_, 1, v___x_4228_);
lean_ctor_set(v___x_4204_, 0, v_ref_4212_);
v___x_4230_ = v___x_4204_;
goto v_reusejp_4229_;
}
else
{
lean_object* v_reuseFailAlloc_4234_; 
v_reuseFailAlloc_4234_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4234_, 0, v_ref_4212_);
lean_ctor_set(v_reuseFailAlloc_4234_, 1, v___x_4228_);
v___x_4230_ = v_reuseFailAlloc_4234_;
goto v_reusejp_4229_;
}
v_reusejp_4229_:
{
lean_object* v___x_4232_; 
if (v_isShared_4225_ == 0)
{
lean_ctor_set(v___x_4224_, 0, v___x_4230_);
v___x_4232_ = v___x_4224_;
goto v_reusejp_4231_;
}
else
{
lean_object* v_reuseFailAlloc_4233_; 
v_reuseFailAlloc_4233_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4233_, 0, v___x_4230_);
v___x_4232_ = v_reuseFailAlloc_4233_;
goto v_reusejp_4231_;
}
v_reusejp_4231_:
{
return v___x_4232_;
}
}
}
}
}
v___jp_4236_:
{
lean_object* v___x_4240_; 
v___x_4240_ = lean_st_ref_get(v___y_4239_);
if (!lean_is_scalar(v_exportedInfo_x3f_4237_))
{
lean_object* v_env_4243_; lean_object* v_val_4244_; uint8_t v___x_4245_; lean_object* v___x_4246_; lean_object* v___x_4247_; 
v_env_4243_ = lean_ctor_get(v___x_4240_, 0);
lean_inc_ref(v_env_4243_);
lean_dec(v___x_4240_);
v_val_4244_ = lean_ctor_get(v_exportedInfo_x3f_4237_, 0);
v___x_4245_ = l_Lean_ConstantKind_ofConstantInfo(v_val_4244_);
v___x_4246_ = lean_box(v___x_4245_);
v___x_4247_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4247_, 0, v___x_4246_);
v___y_4207_ = v___y_4238_;
v___y_4208_ = v___y_4239_;
v___y_4209_ = v_exportedInfo_x3f_4237_;
v___y_4210_ = v_env_4243_;
v___y_4211_ = v___x_4247_;
goto v___jp_4206_;
}
else
{
lean_object* v_env_4241_; lean_object* v___x_4242_; 
v_env_4241_ = lean_ctor_get(v___x_4240_, 0);
lean_inc_ref(v_env_4241_);
lean_dec(v___x_4240_);
v___x_4242_ = lean_box(0);
v___y_4207_ = v___y_4238_;
v___y_4208_ = v___y_4239_;
v___y_4209_ = v_exportedInfo_x3f_4237_;
v___y_4210_ = v_env_4241_;
v___y_4211_ = v___x_4242_;
goto v___jp_4206_;
}
}
v___jp_4248_:
{
lean_object* v___x_4251_; 
lean_inc(v_fst_4201_);
v___x_4251_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4251_, 0, v_fst_4201_);
v_exportedInfo_x3f_4237_ = v___x_4251_;
v___y_4238_ = v___y_4249_;
v___y_4239_ = v___y_4250_;
goto v___jp_4236_;
}
v___jp_4252_:
{
lean_object* v___x_4255_; 
lean_inc(v_fst_4201_);
v___x_4255_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4255_, 0, v_fst_4201_);
v_exportedInfo_x3f_4237_ = v___x_4255_;
v___y_4238_ = v___y_4253_;
v___y_4239_ = v___y_4254_;
goto v___jp_4236_;
}
v___jp_4256_:
{
lean_object* v___x_4259_; uint8_t v___x_4260_; 
lean_inc(v_decl_4090_);
v___x_4259_ = l_Lean_Declaration_getTopLevelNames(v_decl_4090_);
v___x_4260_ = l_List_all___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__2(v___x_4259_);
lean_dec(v___x_4259_);
if (v___x_4260_ == 0)
{
lean_dec(v___x_4094_);
if (!lean_is_scalar(v_exportedInfo_x3f_4096_))
{
lean_object* v___x_4270_; lean_object* v_env_4271_; lean_object* v___x_4272_; lean_object* v___x_4273_; uint8_t v___x_4274_; lean_object* v___x_4275_; 
lean_dec(v_cls_4092_);
v___x_4270_ = lean_st_ref_get(v___y_4258_);
v_env_4271_ = lean_ctor_get(v___x_4270_, 0);
lean_inc_ref(v_env_4271_);
lean_dec(v___x_4270_);
v___x_4272_ = l___private_Lean_OriginalConstKind_0__Lean_privateConstKindsExt;
v___x_4273_ = lean_box(1);
v___x_4274_ = 0;
lean_inc(v_fst_4197_);
v___x_4275_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v___x_4272_, v_env_4271_, v_fst_4197_, v___x_4273_, v___x_4274_);
lean_dec_ref(v_env_4271_);
if (!lean_is_scalar(v___x_4275_))
{
lean_dec_ref_known(v___x_4275_, 1);
lean_dec_ref(v___x_4093_);
v_exportedInfo_x3f_4237_ = v_exportedInfo_x3f_4096_;
v___y_4238_ = v___y_4257_;
v___y_4239_ = v___y_4258_;
goto v___jp_4236_;
}
else
{
lean_object* v___x_4276_; lean_object* v_env_4277_; lean_object* v_nextMacroScope_4278_; lean_object* v_ngen_4279_; lean_object* v_auxDeclNGen_4280_; lean_object* v_traceState_4281_; lean_object* v_recordedDeps_4282_; lean_object* v_messages_4283_; lean_object* v_infoState_4284_; lean_object* v_snapshotTasks_4285_; lean_object* v___x_4287_; uint8_t v_isShared_4288_; uint8_t v_isSharedCheck_4294_; 
v___x_4276_ = lean_st_ref_take(v___y_4258_);
v_env_4277_ = lean_ctor_get(v___x_4276_, 0);
v_nextMacroScope_4278_ = lean_ctor_get(v___x_4276_, 1);
v_ngen_4279_ = lean_ctor_get(v___x_4276_, 2);
v_auxDeclNGen_4280_ = lean_ctor_get(v___x_4276_, 3);
v_traceState_4281_ = lean_ctor_get(v___x_4276_, 4);
v_recordedDeps_4282_ = lean_ctor_get(v___x_4276_, 6);
v_messages_4283_ = lean_ctor_get(v___x_4276_, 7);
v_infoState_4284_ = lean_ctor_get(v___x_4276_, 8);
v_snapshotTasks_4285_ = lean_ctor_get(v___x_4276_, 9);
v_isSharedCheck_4294_ = !lean_is_exclusive(v___x_4276_);
if (v_isSharedCheck_4294_ == 0)
{
lean_object* v_unused_4295_; 
v_unused_4295_ = lean_ctor_get(v___x_4276_, 5);
lean_dec(v_unused_4295_);
v___x_4287_ = v___x_4276_;
v_isShared_4288_ = v_isSharedCheck_4294_;
goto v_resetjp_4286_;
}
else
{
lean_inc(v_snapshotTasks_4285_);
lean_inc(v_infoState_4284_);
lean_inc(v_messages_4283_);
lean_inc(v_recordedDeps_4282_);
lean_inc(v_traceState_4281_);
lean_inc(v_auxDeclNGen_4280_);
lean_inc(v_ngen_4279_);
lean_inc(v_nextMacroScope_4278_);
lean_inc(v_env_4277_);
lean_dec(v___x_4276_);
v___x_4287_ = lean_box(0);
v_isShared_4288_ = v_isSharedCheck_4294_;
goto v_resetjp_4286_;
}
v_resetjp_4286_:
{
lean_object* v___x_4289_; lean_object* v___x_4291_; 
lean_inc(v_snd_4202_);
lean_inc(v_fst_4197_);
v___x_4289_ = l_Lean_MapDeclarationExtension_insert___redArg(v___x_4272_, v_env_4277_, v_fst_4197_, v_snd_4202_, v___x_4260_);
if (v_isShared_4288_ == 0)
{
lean_ctor_set(v___x_4287_, 5, v___x_4093_);
lean_ctor_set(v___x_4287_, 0, v___x_4289_);
v___x_4291_ = v___x_4287_;
goto v_reusejp_4290_;
}
else
{
lean_object* v_reuseFailAlloc_4293_; 
v_reuseFailAlloc_4293_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4293_, 0, v___x_4289_);
lean_ctor_set(v_reuseFailAlloc_4293_, 1, v_nextMacroScope_4278_);
lean_ctor_set(v_reuseFailAlloc_4293_, 2, v_ngen_4279_);
lean_ctor_set(v_reuseFailAlloc_4293_, 3, v_auxDeclNGen_4280_);
lean_ctor_set(v_reuseFailAlloc_4293_, 4, v_traceState_4281_);
lean_ctor_set(v_reuseFailAlloc_4293_, 5, v___x_4093_);
lean_ctor_set(v_reuseFailAlloc_4293_, 6, v_recordedDeps_4282_);
lean_ctor_set(v_reuseFailAlloc_4293_, 7, v_messages_4283_);
lean_ctor_set(v_reuseFailAlloc_4293_, 8, v_infoState_4284_);
lean_ctor_set(v_reuseFailAlloc_4293_, 9, v_snapshotTasks_4285_);
v___x_4291_ = v_reuseFailAlloc_4293_;
goto v_reusejp_4290_;
}
v_reusejp_4290_:
{
lean_object* v___x_4292_; 
v___x_4292_ = lean_st_ref_put(v___y_4258_, v___x_4291_);
v_exportedInfo_x3f_4237_ = v_exportedInfo_x3f_4096_;
v___y_4238_ = v___y_4257_;
v___y_4239_ = v___y_4258_;
goto v___jp_4236_;
}
}
}
}
else
{
lean_object* v_toCold_4261_; lean_object* v_options_4262_; uint8_t v_hasTrace_4263_; 
lean_dec_ref(v___x_4093_);
v_toCold_4261_ = lean_ctor_get(v___y_4257_, 0);
v_options_4262_ = lean_ctor_get(v_toCold_4261_, 2);
v_hasTrace_4263_ = lean_ctor_get_uint8(v_options_4262_, sizeof(void*)*1);
if (v_hasTrace_4263_ == 0)
{
lean_dec(v_cls_4092_);
v___y_4249_ = v___y_4257_;
v___y_4250_ = v___y_4258_;
goto v___jp_4248_;
}
else
{
lean_object* v_inheritedTraceOptions_4264_; lean_object* v___x_4265_; lean_object* v___x_4266_; uint8_t v___x_4267_; 
v_inheritedTraceOptions_4264_ = lean_ctor_get(v_toCold_4261_, 11);
v___x_4265_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0));
lean_inc(v_cls_4092_);
v___x_4266_ = l_Lean_Name_append(v___x_4265_, v_cls_4092_);
v___x_4267_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4264_, v_options_4262_, v___x_4266_);
lean_dec(v___x_4266_);
if (v___x_4267_ == 0)
{
lean_dec(v_cls_4092_);
v___y_4249_ = v___y_4257_;
v___y_4250_ = v___y_4258_;
goto v___jp_4248_;
}
else
{
lean_object* v___x_4268_; lean_object* v___x_4269_; 
v___x_4268_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3);
v___x_4269_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4092_, v___x_4268_, v___y_4257_, v___y_4258_);
if (lean_ptr_tag(v___x_4269_) == 0)
{
lean_dec_ref_known(v___x_4269_, 1);
v___y_4249_ = v___y_4257_;
v___y_4250_ = v___y_4258_;
goto v___jp_4248_;
}
else
{
lean_del_object(v___x_4204_);
lean_dec(v_snd_4202_);
lean_dec(v_fst_4201_);
lean_dec(v_fst_4197_);
lean_dec(v_decl_4090_);
return v___x_4269_;
}
}
}
}
}
else
{
lean_object* v___x_4296_; lean_object* v___x_4297_; lean_object* v_a_4298_; uint8_t v___x_4299_; 
lean_dec(v_exportedInfo_x3f_4096_);
lean_dec_ref(v___x_4093_);
v___x_4296_ = l_Lean_ResolveName_backward_privateInPublic;
v___x_4297_ = l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3___redArg(v___x_4296_, v___y_4257_);
v_a_4298_ = lean_ctor_get(v___x_4297_, 0);
lean_inc(v_a_4298_);
lean_dec_ref(v___x_4297_);
v___x_4299_ = lean_unbox(v_a_4298_);
lean_dec(v_a_4298_);
if (v___x_4299_ == 0)
{
lean_object* v_toCold_4300_; lean_object* v_options_4301_; uint8_t v_hasTrace_4302_; 
v_toCold_4300_ = lean_ctor_get(v___y_4257_, 0);
v_options_4301_ = lean_ctor_get(v_toCold_4300_, 2);
v_hasTrace_4302_ = lean_ctor_get_uint8(v_options_4301_, sizeof(void*)*1);
if (v_hasTrace_4302_ == 0)
{
lean_dec(v_cls_4092_);
v_exportedInfo_x3f_4237_ = v___x_4094_;
v___y_4238_ = v___y_4257_;
v___y_4239_ = v___y_4258_;
goto v___jp_4236_;
}
else
{
lean_object* v_inheritedTraceOptions_4303_; lean_object* v___x_4304_; lean_object* v___x_4305_; uint8_t v___x_4306_; 
v_inheritedTraceOptions_4303_ = lean_ctor_get(v_toCold_4300_, 11);
v___x_4304_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0));
lean_inc(v_cls_4092_);
v___x_4305_ = l_Lean_Name_append(v___x_4304_, v_cls_4092_);
v___x_4306_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4303_, v_options_4301_, v___x_4305_);
lean_dec(v___x_4305_);
if (v___x_4306_ == 0)
{
lean_dec(v_cls_4092_);
v_exportedInfo_x3f_4237_ = v___x_4094_;
v___y_4238_ = v___y_4257_;
v___y_4239_ = v___y_4258_;
goto v___jp_4236_;
}
else
{
lean_object* v___x_4307_; lean_object* v___x_4308_; 
v___x_4307_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5);
v___x_4308_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4092_, v___x_4307_, v___y_4257_, v___y_4258_);
if (lean_ptr_tag(v___x_4308_) == 0)
{
lean_dec_ref_known(v___x_4308_, 1);
v_exportedInfo_x3f_4237_ = v___x_4094_;
v___y_4238_ = v___y_4257_;
v___y_4239_ = v___y_4258_;
goto v___jp_4236_;
}
else
{
lean_del_object(v___x_4204_);
lean_dec(v_snd_4202_);
lean_dec(v_fst_4201_);
lean_dec(v_fst_4197_);
lean_dec(v___x_4094_);
lean_dec(v_decl_4090_);
return v___x_4308_;
}
}
}
}
else
{
lean_object* v_toCold_4309_; lean_object* v_options_4310_; uint8_t v_hasTrace_4311_; 
lean_dec(v___x_4094_);
v_toCold_4309_ = lean_ctor_get(v___y_4257_, 0);
v_options_4310_ = lean_ctor_get(v_toCold_4309_, 2);
v_hasTrace_4311_ = lean_ctor_get_uint8(v_options_4310_, sizeof(void*)*1);
if (v_hasTrace_4311_ == 0)
{
lean_dec(v_cls_4092_);
v___y_4253_ = v___y_4257_;
v___y_4254_ = v___y_4258_;
goto v___jp_4252_;
}
else
{
lean_object* v_inheritedTraceOptions_4312_; lean_object* v___x_4313_; lean_object* v___x_4314_; uint8_t v___x_4315_; 
v_inheritedTraceOptions_4312_ = lean_ctor_get(v_toCold_4309_, 11);
v___x_4313_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0));
lean_inc(v_cls_4092_);
v___x_4314_ = l_Lean_Name_append(v___x_4313_, v_cls_4092_);
v___x_4315_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4312_, v_options_4310_, v___x_4314_);
lean_dec(v___x_4314_);
if (v___x_4315_ == 0)
{
lean_dec(v_cls_4092_);
v___y_4253_ = v___y_4257_;
v___y_4254_ = v___y_4258_;
goto v___jp_4252_;
}
else
{
lean_object* v___x_4316_; lean_object* v___x_4317_; 
v___x_4316_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7);
v___x_4317_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4092_, v___x_4316_, v___y_4257_, v___y_4258_);
if (lean_ptr_tag(v___x_4317_) == 0)
{
lean_dec_ref_known(v___x_4317_, 1);
v___y_4253_ = v___y_4257_;
v___y_4254_ = v___y_4258_;
goto v___jp_4252_;
}
else
{
lean_del_object(v___x_4204_);
lean_dec(v_snd_4202_);
lean_dec(v_fst_4201_);
lean_dec(v_fst_4197_);
lean_dec(v_decl_4090_);
return v___x_4317_;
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
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__14___boxed(lean_object* v_decl_4330_, lean_object* v___x_4331_, lean_object* v_cls_4332_, lean_object* v___x_4333_, lean_object* v___x_4334_, lean_object* v_____x_4335_, lean_object* v_exportedInfo_x3f_4336_, lean_object* v___y_4337_, lean_object* v___y_4338_, lean_object* v___y_4339_){
_start:
{
uint8_t v___x_54167__boxed_4340_; lean_object* v_res_4341_; 
v___x_54167__boxed_4340_ = lean_unbox(v___x_4331_);
v_res_4341_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__14(v_decl_4330_, v___x_54167__boxed_4340_, v_cls_4332_, v___x_4333_, v___x_4334_, v_____x_4335_, v_exportedInfo_x3f_4336_, v___y_4337_, v___y_4338_);
lean_dec(v___y_4338_);
lean_dec_ref(v___y_4337_);
return v_res_4341_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__11(lean_object* v___f_4342_, uint8_t v_forceExpose_4343_, lean_object* v___x_4344_, lean_object* v_cls_4345_, lean_object* v_defn_4346_, lean_object* v___y_4347_, lean_object* v___y_4348_){
_start:
{
lean_object* v_exportedInfo_x3f_4351_; lean_object* v___y_4352_; lean_object* v___y_4353_; lean_object* v___y_4363_; lean_object* v___y_4364_; lean_object* v___y_4365_; uint8_t v___y_4366_; lean_object* v___x_4370_; lean_object* v_env_4371_; lean_object* v___x_4372_; 
v___x_4370_ = lean_st_ref_get(v___y_4348_);
v_env_4371_ = lean_ctor_get(v___x_4370_, 0);
lean_inc_ref(v_env_4371_);
lean_dec(v___x_4370_);
v___x_4372_ = lean_st_ref_get(v___y_4348_);
if (v_forceExpose_4343_ == 0)
{
lean_object* v_env_4373_; lean_object* v___x_4374_; uint8_t v_isModule_4375_; 
v_env_4373_ = lean_ctor_get(v___x_4372_, 0);
lean_inc_ref(v_env_4373_);
lean_dec(v___x_4372_);
v___x_4374_ = l_Lean_Environment_header(v_env_4371_);
lean_dec_ref(v_env_4371_);
v_isModule_4375_ = lean_ctor_get_uint8(v___x_4374_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_4374_);
if (v_isModule_4375_ == 0)
{
lean_dec_ref(v_env_4373_);
lean_dec(v_cls_4345_);
v_exportedInfo_x3f_4351_ = v___x_4344_;
v___y_4352_ = v___y_4347_;
v___y_4353_ = v___y_4348_;
goto v___jp_4350_;
}
else
{
uint8_t v_isExporting_4376_; lean_object* v___y_4378_; lean_object* v___y_4379_; 
v_isExporting_4376_ = lean_ctor_get_uint8(v_env_4373_, sizeof(void*)*13);
lean_dec_ref(v_env_4373_);
if (v_isExporting_4376_ == 0)
{
lean_object* v_toCold_4384_; lean_object* v_options_4385_; uint8_t v_hasTrace_4386_; 
lean_dec(v___x_4344_);
v_toCold_4384_ = lean_ctor_get(v___y_4347_, 0);
v_options_4385_ = lean_ctor_get(v_toCold_4384_, 2);
v_hasTrace_4386_ = lean_ctor_get_uint8(v_options_4385_, sizeof(void*)*1);
if (v_hasTrace_4386_ == 0)
{
lean_dec(v_cls_4345_);
v___y_4378_ = v___y_4347_;
v___y_4379_ = v___y_4348_;
goto v___jp_4377_;
}
else
{
lean_object* v_inheritedTraceOptions_4387_; lean_object* v___x_4388_; lean_object* v___x_4389_; uint8_t v___x_4390_; 
v_inheritedTraceOptions_4387_ = lean_ctor_get(v_toCold_4384_, 11);
v___x_4388_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0));
lean_inc(v_cls_4345_);
v___x_4389_ = l_Lean_Name_append(v___x_4388_, v_cls_4345_);
v___x_4390_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4387_, v_options_4385_, v___x_4389_);
lean_dec(v___x_4389_);
if (v___x_4390_ == 0)
{
lean_dec(v_cls_4345_);
v___y_4378_ = v___y_4347_;
v___y_4379_ = v___y_4348_;
goto v___jp_4377_;
}
else
{
lean_object* v_toConstantVal_4391_; lean_object* v_name_4392_; lean_object* v___x_4393_; lean_object* v___x_4394_; lean_object* v___x_4395_; lean_object* v___x_4396_; lean_object* v___x_4397_; lean_object* v___x_4398_; 
v_toConstantVal_4391_ = lean_ctor_get(v_defn_4346_, 0);
v_name_4392_ = lean_ctor_get(v_toConstantVal_4391_, 0);
v___x_4393_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1);
lean_inc(v_name_4392_);
v___x_4394_ = l_Lean_MessageData_ofName(v_name_4392_);
v___x_4395_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4395_, 0, v___x_4393_);
lean_ctor_set(v___x_4395_, 1, v___x_4394_);
v___x_4396_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3);
v___x_4397_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4397_, 0, v___x_4395_);
lean_ctor_set(v___x_4397_, 1, v___x_4396_);
v___x_4398_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4345_, v___x_4397_, v___y_4347_, v___y_4348_);
if (lean_ptr_tag(v___x_4398_) == 0)
{
lean_dec_ref_known(v___x_4398_, 1);
v___y_4378_ = v___y_4347_;
v___y_4379_ = v___y_4348_;
goto v___jp_4377_;
}
else
{
lean_dec_ref(v_defn_4346_);
lean_dec_ref(v___f_4342_);
return v___x_4398_;
}
}
}
}
else
{
lean_dec(v_cls_4345_);
v_exportedInfo_x3f_4351_ = v___x_4344_;
v___y_4352_ = v___y_4347_;
v___y_4353_ = v___y_4348_;
goto v___jp_4350_;
}
v___jp_4377_:
{
lean_object* v_toConstantVal_4380_; uint8_t v_safety_4381_; uint8_t v___x_4382_; uint8_t v___x_4383_; 
v_toConstantVal_4380_ = lean_ctor_get(v_defn_4346_, 0);
v_safety_4381_ = lean_ctor_get_uint8(v_defn_4346_, sizeof(void*)*4);
v___x_4382_ = 1;
v___x_4383_ = l_Lean_instBEqDefinitionSafety_beq(v_safety_4381_, v___x_4382_);
if (v___x_4383_ == 0)
{
lean_inc_ref(v_toConstantVal_4380_);
v___y_4363_ = v___y_4378_;
v___y_4364_ = v___y_4379_;
v___y_4365_ = v_toConstantVal_4380_;
v___y_4366_ = v_isModule_4375_;
goto v___jp_4362_;
}
else
{
lean_inc_ref(v_toConstantVal_4380_);
v___y_4363_ = v___y_4378_;
v___y_4364_ = v___y_4379_;
v___y_4365_ = v_toConstantVal_4380_;
v___y_4366_ = v_isExporting_4376_;
goto v___jp_4362_;
}
}
}
}
else
{
lean_dec(v___x_4372_);
lean_dec_ref(v_env_4371_);
lean_dec(v_cls_4345_);
v_exportedInfo_x3f_4351_ = v___x_4344_;
v___y_4352_ = v___y_4347_;
v___y_4353_ = v___y_4348_;
goto v___jp_4350_;
}
v___jp_4350_:
{
lean_object* v_toConstantVal_4354_; lean_object* v_name_4355_; lean_object* v___x_4356_; uint8_t v___x_4357_; lean_object* v___x_4358_; lean_object* v___x_4359_; lean_object* v___x_4360_; lean_object* v___x_4361_; 
v_toConstantVal_4354_ = lean_ctor_get(v_defn_4346_, 0);
v_name_4355_ = lean_ctor_get(v_toConstantVal_4354_, 0);
lean_inc(v_name_4355_);
v___x_4356_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4356_, 0, v_defn_4346_);
v___x_4357_ = 0;
v___x_4358_ = lean_box(v___x_4357_);
v___x_4359_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4359_, 0, v___x_4356_);
lean_ctor_set(v___x_4359_, 1, v___x_4358_);
v___x_4360_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4360_, 0, v_name_4355_);
lean_ctor_set(v___x_4360_, 1, v___x_4359_);
lean_inc(v___y_4353_);
lean_inc_ref(v___y_4352_);
v___x_4361_ = lean_apply_5(v___f_4342_, v___x_4360_, v_exportedInfo_x3f_4351_, v___y_4352_, v___y_4353_, lean_box(0));
return v___x_4361_;
}
v___jp_4362_:
{
lean_object* v___x_4367_; lean_object* v___x_4368_; lean_object* v___x_4369_; 
v___x_4367_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4367_, 0, v___y_4365_);
lean_ctor_set_uint8(v___x_4367_, sizeof(void*)*1, v___y_4366_);
v___x_4368_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4368_, 0, v___x_4367_);
v___x_4369_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4369_, 0, v___x_4368_);
v_exportedInfo_x3f_4351_ = v___x_4369_;
v___y_4352_ = v___y_4363_;
v___y_4353_ = v___y_4364_;
goto v___jp_4350_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__11___boxed(lean_object* v___f_4399_, lean_object* v_forceExpose_4400_, lean_object* v___x_4401_, lean_object* v_cls_4402_, lean_object* v_defn_4403_, lean_object* v___y_4404_, lean_object* v___y_4405_, lean_object* v___y_4406_){
_start:
{
uint8_t v_forceExpose_boxed_4407_; lean_object* v_res_4408_; 
v_forceExpose_boxed_4407_ = lean_unbox(v_forceExpose_4400_);
v_res_4408_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__11(v___f_4399_, v_forceExpose_boxed_4407_, v___x_4401_, v_cls_4402_, v_defn_4403_, v___y_4404_, v___y_4405_);
lean_dec(v___y_4405_);
lean_dec_ref(v___y_4404_);
return v_res_4408_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__13(lean_object* v_val_4409_, lean_object* v___f_4410_, lean_object* v_____r_4411_, lean_object* v___y_4412_, lean_object* v___y_4413_){
_start:
{
lean_object* v_toConstantVal_4415_; uint8_t v___x_4416_; lean_object* v___x_4417_; lean_object* v___x_4418_; lean_object* v___x_4419_; lean_object* v___x_4420_; lean_object* v___x_4421_; 
v_toConstantVal_4415_ = lean_ctor_get(v_val_4409_, 0);
v___x_4416_ = 0;
lean_inc_ref(v_toConstantVal_4415_);
v___x_4417_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4417_, 0, v_toConstantVal_4415_);
lean_ctor_set_uint8(v___x_4417_, sizeof(void*)*1, v___x_4416_);
v___x_4418_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4418_, 0, v___x_4417_);
v___x_4419_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4419_, 0, v___x_4418_);
v___x_4420_ = lean_box(0);
lean_inc(v___y_4413_);
lean_inc_ref(v___y_4412_);
v___x_4421_ = lean_apply_5(v___f_4410_, v___x_4420_, v___x_4419_, v___y_4412_, v___y_4413_, lean_box(0));
return v___x_4421_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__13___boxed(lean_object* v_val_4422_, lean_object* v___f_4423_, lean_object* v_____r_4424_, lean_object* v___y_4425_, lean_object* v___y_4426_, lean_object* v___y_4427_){
_start:
{
lean_object* v_res_4428_; 
v_res_4428_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__13(v_val_4422_, v___f_4423_, v_____r_4424_, v___y_4425_, v___y_4426_);
lean_dec(v___y_4426_);
lean_dec_ref(v___y_4425_);
lean_dec_ref(v_val_4422_);
return v_res_4428_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__1(lean_object* v_x_4429_, lean_object* v_x_4430_){
_start:
{
if (!lean_is_scalar(v_x_4430_))
{
lean_object* v_head_4431_; lean_object* v_tail_4432_; lean_object* v___x_4433_; 
v_head_4431_ = lean_ctor_get(v_x_4430_, 0);
lean_inc(v_head_4431_);
v_tail_4432_ = lean_ctor_get(v_x_4430_, 1);
lean_inc(v_tail_4432_);
lean_dec_ref_known(v_x_4430_, 2);
v___x_4433_ = l___private_Lean_AddDecl_0__Lean_registerNamePrefixes(v_x_4429_, v_head_4431_);
v_x_4429_ = v___x_4433_;
v_x_4430_ = v_tail_4432_;
goto _start;
}
else
{
return v_x_4429_;
}
}
}
static lean_object* _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0(void){
_start:
{
lean_object* v_cls_4435_; lean_object* v___x_4436_; lean_object* v___x_4437_; 
v_cls_4435_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_initFn___closed__1_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2_));
v___x_4436_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0));
v___x_4437_ = l_Lean_Name_append(v___x_4436_, v_cls_4435_);
return v___x_4437_;
}
}
static lean_object* _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__2(void){
_start:
{
lean_object* v___x_4439_; lean_object* v___x_4440_; 
v___x_4439_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__1));
v___x_4440_ = l_Lean_stringToMessageData(v___x_4439_);
return v___x_4440_;
}
}
static lean_object* _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__4(void){
_start:
{
lean_object* v___x_4442_; lean_object* v___x_4443_; 
v___x_4442_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__3));
v___x_4443_ = l_Lean_stringToMessageData(v___x_4442_);
return v___x_4443_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore(lean_object* v_decl_4444_, uint8_t v_forceExpose_4445_, lean_object* v_a_4446_, lean_object* v_a_4447_){
_start:
{
lean_object* v___y_4450_; lean_object* v___y_4451_; lean_object* v_a_4452_; lean_object* v___y_4463_; lean_object* v___y_4464_; lean_object* v_a_4465_; lean_object* v_toCold_4475_; lean_object* v_options_4476_; lean_object* v_inheritedTraceOptions_4477_; uint8_t v_hasTrace_4478_; lean_object* v___y_4480_; lean_object* v___y_4481_; lean_object* v___y_4482_; uint8_t v___y_4483_; lean_object* v___y_4484_; lean_object* v___y_4485_; lean_object* v___y_4486_; lean_object* v___y_4487_; lean_object* v___y_4488_; lean_object* v___y_4489_; lean_object* v___y_4490_; lean_object* v___y_4491_; lean_object* v___y_4563_; lean_object* v___y_4564_; lean_object* v___y_4565_; lean_object* v___y_4566_; uint8_t v___y_4567_; lean_object* v___y_4568_; lean_object* v___y_4569_; lean_object* v___y_4570_; lean_object* v___y_4593_; lean_object* v___y_4594_; uint8_t v___y_4595_; lean_object* v_exportedInfo_x3f_4596_; lean_object* v___y_4597_; lean_object* v___y_4598_; lean_object* v___y_4608_; uint8_t v___y_4609_; lean_object* v___y_4610_; lean_object* v___y_4611_; lean_object* v___y_4612_; lean_object* v___y_4615_; uint8_t v___y_4616_; lean_object* v___y_4617_; lean_object* v___y_4618_; lean_object* v___y_4619_; lean_object* v_cls_4621_; lean_object* v___y_4623_; lean_object* v_options_4624_; lean_object* v_inheritedTraceOptions_4625_; lean_object* v___y_4626_; 
v_toCold_4475_ = lean_ctor_get(v_a_4446_, 0);
v_options_4476_ = lean_ctor_get(v_toCold_4475_, 2);
v_inheritedTraceOptions_4477_ = lean_ctor_get(v_toCold_4475_, 11);
v_hasTrace_4478_ = lean_ctor_get_uint8(v_options_4476_, sizeof(void*)*1);
v_cls_4621_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_initFn___closed__1_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2_));
if (v_hasTrace_4478_ == 0)
{
lean_object* v___x_4633_; lean_object* v_env_4634_; lean_object* v_nextMacroScope_4635_; lean_object* v_ngen_4636_; lean_object* v_auxDeclNGen_4637_; lean_object* v_traceState_4638_; lean_object* v_recordedDeps_4639_; lean_object* v_messages_4640_; lean_object* v_infoState_4641_; lean_object* v_snapshotTasks_4642_; lean_object* v___x_4644_; uint8_t v_isShared_4645_; uint8_t v_isSharedCheck_4843_; 
v___x_4633_ = lean_st_ref_take(v_a_4447_);
v_env_4634_ = lean_ctor_get(v___x_4633_, 0);
v_nextMacroScope_4635_ = lean_ctor_get(v___x_4633_, 1);
v_ngen_4636_ = lean_ctor_get(v___x_4633_, 2);
v_auxDeclNGen_4637_ = lean_ctor_get(v___x_4633_, 3);
v_traceState_4638_ = lean_ctor_get(v___x_4633_, 4);
v_recordedDeps_4639_ = lean_ctor_get(v___x_4633_, 6);
v_messages_4640_ = lean_ctor_get(v___x_4633_, 7);
v_infoState_4641_ = lean_ctor_get(v___x_4633_, 8);
v_snapshotTasks_4642_ = lean_ctor_get(v___x_4633_, 9);
v_isSharedCheck_4843_ = !lean_is_exclusive(v___x_4633_);
if (v_isSharedCheck_4843_ == 0)
{
lean_object* v_unused_4844_; 
v_unused_4844_ = lean_ctor_get(v___x_4633_, 5);
lean_dec(v_unused_4844_);
v___x_4644_ = v___x_4633_;
v_isShared_4645_ = v_isSharedCheck_4843_;
goto v_resetjp_4643_;
}
else
{
lean_inc(v_snapshotTasks_4642_);
lean_inc(v_infoState_4641_);
lean_inc(v_messages_4640_);
lean_inc(v_recordedDeps_4639_);
lean_inc(v_traceState_4638_);
lean_inc(v_auxDeclNGen_4637_);
lean_inc(v_ngen_4636_);
lean_inc(v_nextMacroScope_4635_);
lean_inc(v_env_4634_);
lean_dec(v___x_4633_);
v___x_4644_ = lean_box(0);
v_isShared_4645_ = v_isSharedCheck_4843_;
goto v_resetjp_4643_;
}
v_resetjp_4643_:
{
lean_object* v___x_4646_; lean_object* v___x_4647_; lean_object* v___x_4648_; lean_object* v___x_4650_; 
lean_inc(v_decl_4444_);
v___x_4646_ = l_Lean_Declaration_getNames(v_decl_4444_);
v___x_4647_ = l_List_foldl___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__1(v_env_4634_, v___x_4646_);
v___x_4648_ = lean_obj_once(&l_Lean_snapshotEnvLinterOptions___closed__2, &l_Lean_snapshotEnvLinterOptions___closed__2_once, _init_l_Lean_snapshotEnvLinterOptions___closed__2);
if (v_isShared_4645_ == 0)
{
lean_ctor_set(v___x_4644_, 5, v___x_4648_);
lean_ctor_set(v___x_4644_, 0, v___x_4647_);
v___x_4650_ = v___x_4644_;
goto v_reusejp_4649_;
}
else
{
lean_object* v_reuseFailAlloc_4842_; 
v_reuseFailAlloc_4842_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4842_, 0, v___x_4647_);
lean_ctor_set(v_reuseFailAlloc_4842_, 1, v_nextMacroScope_4635_);
lean_ctor_set(v_reuseFailAlloc_4842_, 2, v_ngen_4636_);
lean_ctor_set(v_reuseFailAlloc_4842_, 3, v_auxDeclNGen_4637_);
lean_ctor_set(v_reuseFailAlloc_4842_, 4, v_traceState_4638_);
lean_ctor_set(v_reuseFailAlloc_4842_, 5, v___x_4648_);
lean_ctor_set(v_reuseFailAlloc_4842_, 6, v_recordedDeps_4639_);
lean_ctor_set(v_reuseFailAlloc_4842_, 7, v_messages_4640_);
lean_ctor_set(v_reuseFailAlloc_4842_, 8, v_infoState_4641_);
lean_ctor_set(v_reuseFailAlloc_4842_, 9, v_snapshotTasks_4642_);
v___x_4650_ = v_reuseFailAlloc_4842_;
goto v_reusejp_4649_;
}
v_reusejp_4649_:
{
lean_object* v___x_4651_; lean_object* v___x_4652_; lean_object* v___y_4654_; lean_object* v___y_4655_; uint8_t v___y_4656_; lean_object* v___y_4657_; lean_object* v___y_4658_; lean_object* v___y_4659_; lean_object* v_fst_4718_; lean_object* v_fst_4719_; uint8_t v_snd_4720_; lean_object* v_exportedInfo_x3f_4721_; lean_object* v___y_4722_; lean_object* v___y_4723_; lean_object* v___y_4733_; lean_object* v_exportedInfo_x3f_4734_; lean_object* v___y_4735_; lean_object* v___y_4736_; lean_object* v___y_4742_; lean_object* v___y_4743_; lean_object* v___y_4744_; lean_object* v___y_4745_; uint8_t v___y_4746_; lean_object* v___y_4751_; lean_object* v_toConstantVal_4752_; uint8_t v_safety_4753_; uint8_t v___y_4754_; lean_object* v___y_4755_; lean_object* v___y_4756_; lean_object* v___y_4760_; uint8_t v___y_4761_; lean_object* v___y_4762_; lean_object* v___y_4763_; lean_object* v_defn_4767_; lean_object* v___y_4768_; lean_object* v___y_4769_; 
v___x_4651_ = lean_st_ref_put(v_a_4447_, v___x_4650_);
v___x_4652_ = lean_box(0);
switch(lean_obj_tag(v_decl_4444_))
{
case 2:
{
lean_object* v_val_4792_; lean_object* v_exportedInfo_x3f_4794_; lean_object* v___y_4795_; lean_object* v___y_4796_; lean_object* v___x_4801_; 
v_val_4792_ = lean_ctor_get(v_decl_4444_, 0);
v___x_4801_ = lean_st_ref_get(v_a_4447_);
if (v_forceExpose_4445_ == 0)
{
lean_object* v_env_4802_; lean_object* v___x_4803_; uint8_t v_isModule_4804_; 
v_env_4802_ = lean_ctor_get(v___x_4801_, 0);
lean_inc_ref(v_env_4802_);
lean_dec(v___x_4801_);
v___x_4803_ = l_Lean_Environment_header(v_env_4802_);
lean_dec_ref(v_env_4802_);
v_isModule_4804_ = lean_ctor_get_uint8(v___x_4803_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_4803_);
if (v_isModule_4804_ == 0)
{
v_exportedInfo_x3f_4794_ = v___x_4652_;
v___y_4795_ = v_a_4446_;
v___y_4796_ = v_a_4447_;
goto v___jp_4793_;
}
else
{
lean_object* v_toConstantVal_4805_; lean_object* v___x_4806_; lean_object* v___x_4807_; lean_object* v___x_4808_; 
v_toConstantVal_4805_ = lean_ctor_get(v_val_4792_, 0);
lean_inc_ref(v_toConstantVal_4805_);
v___x_4806_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4806_, 0, v_toConstantVal_4805_);
lean_ctor_set_uint8(v___x_4806_, sizeof(void*)*1, v_hasTrace_4478_);
v___x_4807_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4807_, 0, v___x_4806_);
v___x_4808_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4808_, 0, v___x_4807_);
v_exportedInfo_x3f_4794_ = v___x_4808_;
v___y_4795_ = v_a_4446_;
v___y_4796_ = v_a_4447_;
goto v___jp_4793_;
}
}
else
{
lean_dec(v___x_4801_);
v_exportedInfo_x3f_4794_ = v___x_4652_;
v___y_4795_ = v_a_4446_;
v___y_4796_ = v_a_4447_;
goto v___jp_4793_;
}
v___jp_4793_:
{
lean_object* v_toConstantVal_4797_; lean_object* v_name_4798_; lean_object* v___x_4799_; uint8_t v___x_4800_; 
v_toConstantVal_4797_ = lean_ctor_get(v_val_4792_, 0);
v_name_4798_ = lean_ctor_get(v_toConstantVal_4797_, 0);
lean_inc_ref(v_val_4792_);
v___x_4799_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_4799_, 0, v_val_4792_);
v___x_4800_ = 1;
lean_inc(v_name_4798_);
v_fst_4718_ = v_name_4798_;
v_fst_4719_ = v___x_4799_;
v_snd_4720_ = v___x_4800_;
v_exportedInfo_x3f_4721_ = v_exportedInfo_x3f_4794_;
v___y_4722_ = v___y_4795_;
v___y_4723_ = v___y_4796_;
goto v___jp_4717_;
}
}
case 1:
{
lean_object* v_val_4809_; 
v_val_4809_ = lean_ctor_get(v_decl_4444_, 0);
lean_inc_ref(v_val_4809_);
v_defn_4767_ = v_val_4809_;
v___y_4768_ = v_a_4446_;
v___y_4769_ = v_a_4447_;
goto v___jp_4766_;
}
case 5:
{
lean_object* v_defns_4810_; 
v_defns_4810_ = lean_ctor_get(v_decl_4444_, 0);
if (lean_obj_tag(v_defns_4810_) == 1)
{
lean_object* v_tail_4811_; 
v_tail_4811_ = lean_ctor_get(v_defns_4810_, 1);
if (lean_obj_tag(v_tail_4811_) == 0)
{
lean_object* v_head_4812_; 
v_head_4812_ = lean_ctor_get(v_defns_4810_, 0);
lean_inc(v_head_4812_);
v_defn_4767_ = v_head_4812_;
v___y_4768_ = v_a_4446_;
v___y_4769_ = v_a_4447_;
goto v___jp_4766_;
}
else
{
lean_object* v___x_4813_; 
v___x_4813_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_4444_, v_a_4446_, v_a_4447_);
return v___x_4813_;
}
}
else
{
lean_object* v___x_4814_; 
v___x_4814_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_4444_, v_a_4446_, v_a_4447_);
return v___x_4814_;
}
}
case 3:
{
lean_object* v_val_4815_; lean_object* v_exportedInfo_x3f_4817_; lean_object* v___y_4818_; lean_object* v___y_4819_; lean_object* v___x_4824_; lean_object* v_env_4825_; lean_object* v___x_4826_; 
v_val_4815_ = lean_ctor_get(v_decl_4444_, 0);
v___x_4824_ = lean_st_ref_get(v_a_4447_);
v_env_4825_ = lean_ctor_get(v___x_4824_, 0);
lean_inc_ref(v_env_4825_);
lean_dec(v___x_4824_);
v___x_4826_ = lean_st_ref_get(v_a_4447_);
if (v_forceExpose_4445_ == 0)
{
lean_object* v_env_4827_; lean_object* v___x_4828_; uint8_t v_isModule_4829_; 
v_env_4827_ = lean_ctor_get(v___x_4826_, 0);
lean_inc_ref(v_env_4827_);
lean_dec(v___x_4826_);
v___x_4828_ = l_Lean_Environment_header(v_env_4825_);
lean_dec_ref(v_env_4825_);
v_isModule_4829_ = lean_ctor_get_uint8(v___x_4828_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_4828_);
if (v_isModule_4829_ == 0)
{
lean_dec_ref(v_env_4827_);
v_exportedInfo_x3f_4817_ = v___x_4652_;
v___y_4818_ = v_a_4446_;
v___y_4819_ = v_a_4447_;
goto v___jp_4816_;
}
else
{
uint8_t v_isExporting_4830_; 
v_isExporting_4830_ = lean_ctor_get_uint8(v_env_4827_, sizeof(void*)*13);
lean_dec_ref(v_env_4827_);
if (v_isExporting_4830_ == 0)
{
lean_object* v_toConstantVal_4831_; uint8_t v_isUnsafe_4832_; lean_object* v___x_4833_; lean_object* v___x_4834_; lean_object* v___x_4835_; 
v_toConstantVal_4831_ = lean_ctor_get(v_val_4815_, 0);
v_isUnsafe_4832_ = lean_ctor_get_uint8(v_val_4815_, sizeof(void*)*3);
lean_inc_ref(v_toConstantVal_4831_);
v___x_4833_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4833_, 0, v_toConstantVal_4831_);
lean_ctor_set_uint8(v___x_4833_, sizeof(void*)*1, v_isUnsafe_4832_);
v___x_4834_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4834_, 0, v___x_4833_);
v___x_4835_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4835_, 0, v___x_4834_);
v_exportedInfo_x3f_4817_ = v___x_4835_;
v___y_4818_ = v_a_4446_;
v___y_4819_ = v_a_4447_;
goto v___jp_4816_;
}
else
{
v_exportedInfo_x3f_4817_ = v___x_4652_;
v___y_4818_ = v_a_4446_;
v___y_4819_ = v_a_4447_;
goto v___jp_4816_;
}
}
}
else
{
lean_dec(v___x_4826_);
lean_dec_ref(v_env_4825_);
v_exportedInfo_x3f_4817_ = v___x_4652_;
v___y_4818_ = v_a_4446_;
v___y_4819_ = v_a_4447_;
goto v___jp_4816_;
}
v___jp_4816_:
{
lean_object* v_toConstantVal_4820_; lean_object* v_name_4821_; lean_object* v___x_4822_; uint8_t v___x_4823_; 
v_toConstantVal_4820_ = lean_ctor_get(v_val_4815_, 0);
v_name_4821_ = lean_ctor_get(v_toConstantVal_4820_, 0);
lean_inc_ref(v_val_4815_);
v___x_4822_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4822_, 0, v_val_4815_);
v___x_4823_ = 3;
lean_inc(v_name_4821_);
v_fst_4718_ = v_name_4821_;
v_fst_4719_ = v___x_4822_;
v_snd_4720_ = v___x_4823_;
v_exportedInfo_x3f_4721_ = v_exportedInfo_x3f_4817_;
v___y_4722_ = v___y_4818_;
v___y_4723_ = v___y_4819_;
goto v___jp_4717_;
}
}
case 0:
{
lean_object* v_val_4836_; lean_object* v_toConstantVal_4837_; lean_object* v_name_4838_; lean_object* v___x_4839_; uint8_t v___x_4840_; 
v_val_4836_ = lean_ctor_get(v_decl_4444_, 0);
v_toConstantVal_4837_ = lean_ctor_get(v_val_4836_, 0);
v_name_4838_ = lean_ctor_get(v_toConstantVal_4837_, 0);
lean_inc_ref(v_val_4836_);
v___x_4839_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4839_, 0, v_val_4836_);
v___x_4840_ = 2;
lean_inc(v_name_4838_);
v_fst_4718_ = v_name_4838_;
v_fst_4719_ = v___x_4839_;
v_snd_4720_ = v___x_4840_;
v_exportedInfo_x3f_4721_ = v___x_4652_;
v___y_4722_ = v_a_4446_;
v___y_4723_ = v_a_4447_;
goto v___jp_4717_;
}
default: 
{
lean_object* v___x_4841_; 
v___x_4841_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_4444_, v_a_4446_, v_a_4447_);
return v___x_4841_;
}
}
v___jp_4653_:
{
lean_object* v___x_4660_; uint8_t v___x_4661_; 
lean_inc(v_decl_4444_);
v___x_4660_ = l_Lean_Declaration_getTopLevelNames(v_decl_4444_);
v___x_4661_ = l_List_all___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__2(v___x_4660_);
lean_dec(v___x_4660_);
if (v___x_4661_ == 0)
{
if (!lean_is_scalar(v___y_4657_))
{
lean_object* v___x_4670_; lean_object* v_env_4671_; lean_object* v___x_4672_; lean_object* v___x_4673_; uint8_t v___x_4674_; lean_object* v___x_4675_; 
v___x_4670_ = lean_st_ref_get(v___y_4659_);
v_env_4671_ = lean_ctor_get(v___x_4670_, 0);
lean_inc_ref(v_env_4671_);
lean_dec(v___x_4670_);
v___x_4672_ = l___private_Lean_OriginalConstKind_0__Lean_privateConstKindsExt;
v___x_4673_ = lean_box(1);
v___x_4674_ = 0;
lean_inc(v___y_4655_);
v___x_4675_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v___x_4672_, v_env_4671_, v___y_4655_, v___x_4673_, v___x_4674_);
lean_dec_ref(v_env_4671_);
if (!lean_is_scalar(v___x_4675_))
{
lean_dec_ref_known(v___x_4675_, 1);
v___y_4593_ = v___y_4654_;
v___y_4594_ = v___y_4655_;
v___y_4595_ = v___y_4656_;
v_exportedInfo_x3f_4596_ = v___y_4657_;
v___y_4597_ = v___y_4658_;
v___y_4598_ = v___y_4659_;
goto v___jp_4592_;
}
else
{
lean_object* v___x_4676_; lean_object* v_env_4677_; lean_object* v_nextMacroScope_4678_; lean_object* v_ngen_4679_; lean_object* v_auxDeclNGen_4680_; lean_object* v_traceState_4681_; lean_object* v_recordedDeps_4682_; lean_object* v_messages_4683_; lean_object* v_infoState_4684_; lean_object* v_snapshotTasks_4685_; lean_object* v___x_4687_; uint8_t v_isShared_4688_; uint8_t v_isSharedCheck_4695_; 
v___x_4676_ = lean_st_ref_take(v___y_4659_);
v_env_4677_ = lean_ctor_get(v___x_4676_, 0);
v_nextMacroScope_4678_ = lean_ctor_get(v___x_4676_, 1);
v_ngen_4679_ = lean_ctor_get(v___x_4676_, 2);
v_auxDeclNGen_4680_ = lean_ctor_get(v___x_4676_, 3);
v_traceState_4681_ = lean_ctor_get(v___x_4676_, 4);
v_recordedDeps_4682_ = lean_ctor_get(v___x_4676_, 6);
v_messages_4683_ = lean_ctor_get(v___x_4676_, 7);
v_infoState_4684_ = lean_ctor_get(v___x_4676_, 8);
v_snapshotTasks_4685_ = lean_ctor_get(v___x_4676_, 9);
v_isSharedCheck_4695_ = !lean_is_exclusive(v___x_4676_);
if (v_isSharedCheck_4695_ == 0)
{
lean_object* v_unused_4696_; 
v_unused_4696_ = lean_ctor_get(v___x_4676_, 5);
lean_dec(v_unused_4696_);
v___x_4687_ = v___x_4676_;
v_isShared_4688_ = v_isSharedCheck_4695_;
goto v_resetjp_4686_;
}
else
{
lean_inc(v_snapshotTasks_4685_);
lean_inc(v_infoState_4684_);
lean_inc(v_messages_4683_);
lean_inc(v_recordedDeps_4682_);
lean_inc(v_traceState_4681_);
lean_inc(v_auxDeclNGen_4680_);
lean_inc(v_ngen_4679_);
lean_inc(v_nextMacroScope_4678_);
lean_inc(v_env_4677_);
lean_dec(v___x_4676_);
v___x_4687_ = lean_box(0);
v_isShared_4688_ = v_isSharedCheck_4695_;
goto v_resetjp_4686_;
}
v_resetjp_4686_:
{
lean_object* v___x_4689_; lean_object* v___x_4690_; lean_object* v___x_4692_; 
v___x_4689_ = lean_box(v___y_4656_);
lean_inc(v___y_4655_);
v___x_4690_ = l_Lean_MapDeclarationExtension_insert___redArg(v___x_4672_, v_env_4677_, v___y_4655_, v___x_4689_, v___x_4661_);
if (v_isShared_4688_ == 0)
{
lean_ctor_set(v___x_4687_, 5, v___x_4648_);
lean_ctor_set(v___x_4687_, 0, v___x_4690_);
v___x_4692_ = v___x_4687_;
goto v_reusejp_4691_;
}
else
{
lean_object* v_reuseFailAlloc_4694_; 
v_reuseFailAlloc_4694_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4694_, 0, v___x_4690_);
lean_ctor_set(v_reuseFailAlloc_4694_, 1, v_nextMacroScope_4678_);
lean_ctor_set(v_reuseFailAlloc_4694_, 2, v_ngen_4679_);
lean_ctor_set(v_reuseFailAlloc_4694_, 3, v_auxDeclNGen_4680_);
lean_ctor_set(v_reuseFailAlloc_4694_, 4, v_traceState_4681_);
lean_ctor_set(v_reuseFailAlloc_4694_, 5, v___x_4648_);
lean_ctor_set(v_reuseFailAlloc_4694_, 6, v_recordedDeps_4682_);
lean_ctor_set(v_reuseFailAlloc_4694_, 7, v_messages_4683_);
lean_ctor_set(v_reuseFailAlloc_4694_, 8, v_infoState_4684_);
lean_ctor_set(v_reuseFailAlloc_4694_, 9, v_snapshotTasks_4685_);
v___x_4692_ = v_reuseFailAlloc_4694_;
goto v_reusejp_4691_;
}
v_reusejp_4691_:
{
lean_object* v___x_4693_; 
v___x_4693_ = lean_st_ref_put(v___y_4659_, v___x_4692_);
v___y_4593_ = v___y_4654_;
v___y_4594_ = v___y_4655_;
v___y_4595_ = v___y_4656_;
v_exportedInfo_x3f_4596_ = v___y_4657_;
v___y_4597_ = v___y_4658_;
v___y_4598_ = v___y_4659_;
goto v___jp_4592_;
}
}
}
}
else
{
lean_object* v_toCold_4662_; lean_object* v_options_4663_; uint8_t v_hasTrace_4664_; 
v_toCold_4662_ = lean_ctor_get(v___y_4658_, 0);
v_options_4663_ = lean_ctor_get(v_toCold_4662_, 2);
v_hasTrace_4664_ = lean_ctor_get_uint8(v_options_4663_, sizeof(void*)*1);
if (v_hasTrace_4664_ == 0)
{
v___y_4615_ = v___y_4654_;
v___y_4616_ = v___y_4656_;
v___y_4617_ = v___y_4655_;
v___y_4618_ = v___y_4658_;
v___y_4619_ = v___y_4659_;
goto v___jp_4614_;
}
else
{
lean_object* v_inheritedTraceOptions_4665_; lean_object* v___x_4666_; uint8_t v___x_4667_; 
v_inheritedTraceOptions_4665_ = lean_ctor_get(v_toCold_4662_, 11);
v___x_4666_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0, &l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0);
v___x_4667_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4665_, v_options_4663_, v___x_4666_);
if (v___x_4667_ == 0)
{
v___y_4615_ = v___y_4654_;
v___y_4616_ = v___y_4656_;
v___y_4617_ = v___y_4655_;
v___y_4618_ = v___y_4658_;
v___y_4619_ = v___y_4659_;
goto v___jp_4614_;
}
else
{
lean_object* v___x_4668_; lean_object* v___x_4669_; 
v___x_4668_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3);
v___x_4669_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4621_, v___x_4668_, v___y_4658_, v___y_4659_);
if (lean_ptr_tag(v___x_4669_) == 0)
{
lean_dec_ref_known(v___x_4669_, 1);
v___y_4615_ = v___y_4654_;
v___y_4616_ = v___y_4656_;
v___y_4617_ = v___y_4655_;
v___y_4618_ = v___y_4658_;
v___y_4619_ = v___y_4659_;
goto v___jp_4614_;
}
else
{
lean_dec(v___y_4655_);
lean_dec_ref(v___y_4654_);
lean_dec(v_decl_4444_);
return v___x_4669_;
}
}
}
}
}
else
{
lean_object* v___x_4697_; lean_object* v___x_4698_; lean_object* v_a_4699_; uint8_t v___x_4700_; 
lean_dec(v___y_4657_);
v___x_4697_ = l_Lean_ResolveName_backward_privateInPublic;
v___x_4698_ = l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3___redArg(v___x_4697_, v___y_4658_);
v_a_4699_ = lean_ctor_get(v___x_4698_, 0);
lean_inc(v_a_4699_);
lean_dec_ref(v___x_4698_);
v___x_4700_ = lean_unbox(v_a_4699_);
lean_dec(v_a_4699_);
if (v___x_4700_ == 0)
{
lean_object* v_toCold_4701_; lean_object* v_options_4702_; uint8_t v_hasTrace_4703_; 
v_toCold_4701_ = lean_ctor_get(v___y_4658_, 0);
v_options_4702_ = lean_ctor_get(v_toCold_4701_, 2);
v_hasTrace_4703_ = lean_ctor_get_uint8(v_options_4702_, sizeof(void*)*1);
if (v_hasTrace_4703_ == 0)
{
v___y_4593_ = v___y_4654_;
v___y_4594_ = v___y_4655_;
v___y_4595_ = v___y_4656_;
v_exportedInfo_x3f_4596_ = v___x_4652_;
v___y_4597_ = v___y_4658_;
v___y_4598_ = v___y_4659_;
goto v___jp_4592_;
}
else
{
lean_object* v_inheritedTraceOptions_4704_; lean_object* v___x_4705_; uint8_t v___x_4706_; 
v_inheritedTraceOptions_4704_ = lean_ctor_get(v_toCold_4701_, 11);
v___x_4705_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0, &l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0);
v___x_4706_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4704_, v_options_4702_, v___x_4705_);
if (v___x_4706_ == 0)
{
v___y_4593_ = v___y_4654_;
v___y_4594_ = v___y_4655_;
v___y_4595_ = v___y_4656_;
v_exportedInfo_x3f_4596_ = v___x_4652_;
v___y_4597_ = v___y_4658_;
v___y_4598_ = v___y_4659_;
goto v___jp_4592_;
}
else
{
lean_object* v___x_4707_; lean_object* v___x_4708_; 
v___x_4707_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5);
v___x_4708_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4621_, v___x_4707_, v___y_4658_, v___y_4659_);
if (lean_ptr_tag(v___x_4708_) == 0)
{
lean_dec_ref_known(v___x_4708_, 1);
v___y_4593_ = v___y_4654_;
v___y_4594_ = v___y_4655_;
v___y_4595_ = v___y_4656_;
v_exportedInfo_x3f_4596_ = v___x_4652_;
v___y_4597_ = v___y_4658_;
v___y_4598_ = v___y_4659_;
goto v___jp_4592_;
}
else
{
lean_dec(v___y_4655_);
lean_dec_ref(v___y_4654_);
lean_dec(v_decl_4444_);
return v___x_4708_;
}
}
}
}
else
{
lean_object* v_toCold_4709_; lean_object* v_options_4710_; uint8_t v_hasTrace_4711_; 
v_toCold_4709_ = lean_ctor_get(v___y_4658_, 0);
v_options_4710_ = lean_ctor_get(v_toCold_4709_, 2);
v_hasTrace_4711_ = lean_ctor_get_uint8(v_options_4710_, sizeof(void*)*1);
if (v_hasTrace_4711_ == 0)
{
v___y_4608_ = v___y_4654_;
v___y_4609_ = v___y_4656_;
v___y_4610_ = v___y_4655_;
v___y_4611_ = v___y_4658_;
v___y_4612_ = v___y_4659_;
goto v___jp_4607_;
}
else
{
lean_object* v_inheritedTraceOptions_4712_; lean_object* v___x_4713_; uint8_t v___x_4714_; 
v_inheritedTraceOptions_4712_ = lean_ctor_get(v_toCold_4709_, 11);
v___x_4713_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0, &l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0);
v___x_4714_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4712_, v_options_4710_, v___x_4713_);
if (v___x_4714_ == 0)
{
v___y_4608_ = v___y_4654_;
v___y_4609_ = v___y_4656_;
v___y_4610_ = v___y_4655_;
v___y_4611_ = v___y_4658_;
v___y_4612_ = v___y_4659_;
goto v___jp_4607_;
}
else
{
lean_object* v___x_4715_; lean_object* v___x_4716_; 
v___x_4715_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7);
v___x_4716_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4621_, v___x_4715_, v___y_4658_, v___y_4659_);
if (lean_ptr_tag(v___x_4716_) == 0)
{
lean_dec_ref_known(v___x_4716_, 1);
v___y_4608_ = v___y_4654_;
v___y_4609_ = v___y_4656_;
v___y_4610_ = v___y_4655_;
v___y_4611_ = v___y_4658_;
v___y_4612_ = v___y_4659_;
goto v___jp_4607_;
}
else
{
lean_dec(v___y_4655_);
lean_dec_ref(v___y_4654_);
lean_dec(v_decl_4444_);
return v___x_4716_;
}
}
}
}
}
}
v___jp_4717_:
{
lean_object* v___x_4724_; lean_object* v_env_4725_; uint8_t v___x_4726_; 
v___x_4724_ = lean_st_ref_get(v___y_4723_);
v_env_4725_ = lean_ctor_get(v___x_4724_, 0);
lean_inc_ref(v_env_4725_);
lean_dec(v___x_4724_);
v___x_4726_ = l_Lean_Environment_containsOnBranch(v_env_4725_, v_fst_4718_);
lean_dec_ref(v_env_4725_);
if (v___x_4726_ == 0)
{
v___y_4654_ = v_fst_4719_;
v___y_4655_ = v_fst_4718_;
v___y_4656_ = v_snd_4720_;
v___y_4657_ = v_exportedInfo_x3f_4721_;
v___y_4658_ = v___y_4722_;
v___y_4659_ = v___y_4723_;
goto v___jp_4653_;
}
else
{
lean_object* v___x_4727_; lean_object* v_env_4728_; lean_object* v___x_4729_; lean_object* v___x_4730_; lean_object* v___x_4731_; 
lean_dec(v_exportedInfo_x3f_4721_);
lean_dec_ref(v_fst_4719_);
lean_dec(v_decl_4444_);
v___x_4727_ = lean_st_ref_get(v___y_4723_);
v_env_4728_ = lean_ctor_get(v___x_4727_, 0);
lean_inc_ref(v_env_4728_);
lean_dec(v___x_4727_);
v___x_4729_ = lean_elab_environment_to_kernel_env(v_env_4728_);
lean_dec_ref(v_env_4728_);
v___x_4730_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4730_, 0, v___x_4729_);
lean_ctor_set(v___x_4730_, 1, v_fst_4718_);
v___x_4731_ = l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0___redArg(v___x_4730_, v___y_4722_, v___y_4723_);
return v___x_4731_;
}
}
v___jp_4732_:
{
lean_object* v_toConstantVal_4737_; lean_object* v_name_4738_; lean_object* v___x_4739_; uint8_t v___x_4740_; 
v_toConstantVal_4737_ = lean_ctor_get(v___y_4733_, 0);
v_name_4738_ = lean_ctor_get(v_toConstantVal_4737_, 0);
lean_inc(v_name_4738_);
v___x_4739_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4739_, 0, v___y_4733_);
v___x_4740_ = 0;
v_fst_4718_ = v_name_4738_;
v_fst_4719_ = v___x_4739_;
v_snd_4720_ = v___x_4740_;
v_exportedInfo_x3f_4721_ = v_exportedInfo_x3f_4734_;
v___y_4722_ = v___y_4735_;
v___y_4723_ = v___y_4736_;
goto v___jp_4717_;
}
v___jp_4741_:
{
lean_object* v___x_4747_; lean_object* v___x_4748_; lean_object* v___x_4749_; 
v___x_4747_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4747_, 0, v___y_4743_);
lean_ctor_set_uint8(v___x_4747_, sizeof(void*)*1, v___y_4746_);
v___x_4748_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4748_, 0, v___x_4747_);
v___x_4749_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4749_, 0, v___x_4748_);
v___y_4733_ = v___y_4744_;
v_exportedInfo_x3f_4734_ = v___x_4749_;
v___y_4735_ = v___y_4745_;
v___y_4736_ = v___y_4742_;
goto v___jp_4732_;
}
v___jp_4750_:
{
uint8_t v___x_4757_; uint8_t v___x_4758_; 
v___x_4757_ = 1;
v___x_4758_ = l_Lean_instBEqDefinitionSafety_beq(v_safety_4753_, v___x_4757_);
if (v___x_4758_ == 0)
{
v___y_4742_ = v___y_4756_;
v___y_4743_ = v_toConstantVal_4752_;
v___y_4744_ = v___y_4751_;
v___y_4745_ = v___y_4755_;
v___y_4746_ = v___y_4754_;
goto v___jp_4741_;
}
else
{
v___y_4742_ = v___y_4756_;
v___y_4743_ = v_toConstantVal_4752_;
v___y_4744_ = v___y_4751_;
v___y_4745_ = v___y_4755_;
v___y_4746_ = v_hasTrace_4478_;
goto v___jp_4741_;
}
}
v___jp_4759_:
{
lean_object* v_toConstantVal_4764_; uint8_t v_safety_4765_; 
v_toConstantVal_4764_ = lean_ctor_get(v___y_4760_, 0);
lean_inc_ref(v_toConstantVal_4764_);
v_safety_4765_ = lean_ctor_get_uint8(v___y_4760_, sizeof(void*)*4);
v___y_4751_ = v___y_4760_;
v_toConstantVal_4752_ = v_toConstantVal_4764_;
v_safety_4753_ = v_safety_4765_;
v___y_4754_ = v___y_4761_;
v___y_4755_ = v___y_4762_;
v___y_4756_ = v___y_4763_;
goto v___jp_4750_;
}
v___jp_4766_:
{
lean_object* v___x_4770_; lean_object* v_env_4771_; lean_object* v___x_4772_; 
v___x_4770_ = lean_st_ref_get(v___y_4769_);
v_env_4771_ = lean_ctor_get(v___x_4770_, 0);
lean_inc_ref(v_env_4771_);
lean_dec(v___x_4770_);
v___x_4772_ = lean_st_ref_get(v___y_4769_);
if (v_forceExpose_4445_ == 0)
{
lean_object* v_env_4773_; lean_object* v___x_4774_; uint8_t v_isModule_4775_; 
v_env_4773_ = lean_ctor_get(v___x_4772_, 0);
lean_inc_ref(v_env_4773_);
lean_dec(v___x_4772_);
v___x_4774_ = l_Lean_Environment_header(v_env_4771_);
lean_dec_ref(v_env_4771_);
v_isModule_4775_ = lean_ctor_get_uint8(v___x_4774_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_4774_);
if (v_isModule_4775_ == 0)
{
lean_dec_ref(v_env_4773_);
v___y_4733_ = v_defn_4767_;
v_exportedInfo_x3f_4734_ = v___x_4652_;
v___y_4735_ = v___y_4768_;
v___y_4736_ = v___y_4769_;
goto v___jp_4732_;
}
else
{
uint8_t v_isExporting_4776_; 
v_isExporting_4776_ = lean_ctor_get_uint8(v_env_4773_, sizeof(void*)*13);
lean_dec_ref(v_env_4773_);
if (v_isExporting_4776_ == 0)
{
lean_object* v_toCold_4777_; lean_object* v_options_4778_; uint8_t v_hasTrace_4779_; 
v_toCold_4777_ = lean_ctor_get(v___y_4768_, 0);
v_options_4778_ = lean_ctor_get(v_toCold_4777_, 2);
v_hasTrace_4779_ = lean_ctor_get_uint8(v_options_4778_, sizeof(void*)*1);
if (v_hasTrace_4779_ == 0)
{
v___y_4760_ = v_defn_4767_;
v___y_4761_ = v_isModule_4775_;
v___y_4762_ = v___y_4768_;
v___y_4763_ = v___y_4769_;
goto v___jp_4759_;
}
else
{
lean_object* v_inheritedTraceOptions_4780_; lean_object* v___x_4781_; uint8_t v___x_4782_; 
v_inheritedTraceOptions_4780_ = lean_ctor_get(v_toCold_4777_, 11);
v___x_4781_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0, &l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0);
v___x_4782_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4780_, v_options_4778_, v___x_4781_);
if (v___x_4782_ == 0)
{
v___y_4760_ = v_defn_4767_;
v___y_4761_ = v_isModule_4775_;
v___y_4762_ = v___y_4768_;
v___y_4763_ = v___y_4769_;
goto v___jp_4759_;
}
else
{
lean_object* v_toConstantVal_4783_; uint8_t v_safety_4784_; lean_object* v_name_4785_; lean_object* v___x_4786_; lean_object* v___x_4787_; lean_object* v___x_4788_; lean_object* v___x_4789_; lean_object* v___x_4790_; lean_object* v___x_4791_; 
v_toConstantVal_4783_ = lean_ctor_get(v_defn_4767_, 0);
lean_inc_ref(v_toConstantVal_4783_);
v_safety_4784_ = lean_ctor_get_uint8(v_defn_4767_, sizeof(void*)*4);
v_name_4785_ = lean_ctor_get(v_toConstantVal_4783_, 0);
v___x_4786_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1);
lean_inc(v_name_4785_);
v___x_4787_ = l_Lean_MessageData_ofName(v_name_4785_);
v___x_4788_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4788_, 0, v___x_4786_);
lean_ctor_set(v___x_4788_, 1, v___x_4787_);
v___x_4789_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3);
v___x_4790_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4790_, 0, v___x_4788_);
lean_ctor_set(v___x_4790_, 1, v___x_4789_);
v___x_4791_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4621_, v___x_4790_, v___y_4768_, v___y_4769_);
if (lean_ptr_tag(v___x_4791_) == 0)
{
lean_dec_ref_known(v___x_4791_, 1);
v___y_4751_ = v_defn_4767_;
v_toConstantVal_4752_ = v_toConstantVal_4783_;
v_safety_4753_ = v_safety_4784_;
v___y_4754_ = v_isModule_4775_;
v___y_4755_ = v___y_4768_;
v___y_4756_ = v___y_4769_;
goto v___jp_4750_;
}
else
{
lean_dec_ref(v_toConstantVal_4783_);
lean_dec_ref(v_defn_4767_);
lean_dec(v_decl_4444_);
return v___x_4791_;
}
}
}
}
else
{
v___y_4733_ = v_defn_4767_;
v_exportedInfo_x3f_4734_ = v___x_4652_;
v___y_4735_ = v___y_4768_;
v___y_4736_ = v___y_4769_;
goto v___jp_4732_;
}
}
}
else
{
lean_dec(v___x_4772_);
lean_dec_ref(v_env_4771_);
v___y_4733_ = v_defn_4767_;
v_exportedInfo_x3f_4734_ = v___x_4652_;
v___y_4735_ = v___y_4768_;
v___y_4736_ = v___y_4769_;
goto v___jp_4732_;
}
}
}
}
}
else
{
lean_object* v___f_4845_; lean_object* v___x_4846_; lean_object* v___x_4847_; uint8_t v___x_4848_; lean_object* v___y_4850_; lean_object* v___y_4851_; lean_object* v_a_4852_; lean_object* v___y_4865_; lean_object* v___y_4866_; lean_object* v_a_4867_; lean_object* v___y_4870_; lean_object* v___y_4871_; lean_object* v___y_4872_; lean_object* v___y_4883_; lean_object* v___y_4884_; lean_object* v___y_4885_; lean_object* v___y_4886_; lean_object* v___y_4890_; lean_object* v___y_4891_; lean_object* v___y_4892_; lean_object* v___y_4893_; lean_object* v___y_4897_; lean_object* v___y_4898_; lean_object* v_a_4899_; lean_object* v___y_4909_; lean_object* v___y_4910_; lean_object* v_a_4911_; lean_object* v___y_4914_; lean_object* v___y_4915_; lean_object* v___y_4916_; lean_object* v___y_4927_; lean_object* v___y_4928_; lean_object* v___y_4929_; lean_object* v___y_4930_; lean_object* v___y_4934_; lean_object* v___y_4935_; lean_object* v___y_4936_; lean_object* v___y_4937_; 
lean_inc(v_decl_4444_);
v___f_4845_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__3___boxed), 5, 1);
lean_closure_set(v___f_4845_, 0, v_decl_4444_);
v___x_4846_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___closed__0));
v___x_4847_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0, &l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0);
v___x_4848_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4477_, v_options_4476_, v___x_4847_);
if (v___x_4848_ == 0)
{
lean_object* v___x_5124_; uint8_t v___x_5125_; lean_object* v___y_5127_; lean_object* v___y_5128_; lean_object* v___y_5129_; lean_object* v___y_5130_; lean_object* v___y_5131_; lean_object* v___y_5132_; lean_object* v___y_5133_; lean_object* v___y_5134_; lean_object* v___y_5135_; lean_object* v___y_5136_; lean_object* v___y_5137_; lean_object* v___y_5209_; uint8_t v___y_5210_; lean_object* v___y_5211_; lean_object* v___y_5212_; lean_object* v___y_5213_; lean_object* v___y_5214_; lean_object* v___y_5215_; lean_object* v___y_5216_; lean_object* v___y_5238_; lean_object* v___y_5239_; uint8_t v___y_5240_; lean_object* v_exportedInfo_x3f_5241_; lean_object* v___y_5242_; lean_object* v___y_5243_; lean_object* v___y_5253_; lean_object* v___y_5254_; uint8_t v___y_5255_; lean_object* v___y_5256_; lean_object* v___y_5257_; lean_object* v___y_5260_; lean_object* v___y_5261_; uint8_t v___y_5262_; lean_object* v___y_5263_; lean_object* v___y_5264_; 
v___x_5124_ = l_Lean_trace_profiler;
v___x_5125_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v_options_4476_, v___x_5124_);
if (v___x_5125_ == 0)
{
lean_object* v___x_5266_; lean_object* v_env_5267_; lean_object* v_nextMacroScope_5268_; lean_object* v_ngen_5269_; lean_object* v_auxDeclNGen_5270_; lean_object* v_traceState_5271_; lean_object* v_recordedDeps_5272_; lean_object* v_messages_5273_; lean_object* v_infoState_5274_; lean_object* v_snapshotTasks_5275_; lean_object* v___x_5277_; uint8_t v_isShared_5278_; uint8_t v_isSharedCheck_5491_; 
lean_dec_ref(v___f_4845_);
v___x_5266_ = lean_st_ref_take(v_a_4447_);
v_env_5267_ = lean_ctor_get(v___x_5266_, 0);
v_nextMacroScope_5268_ = lean_ctor_get(v___x_5266_, 1);
v_ngen_5269_ = lean_ctor_get(v___x_5266_, 2);
v_auxDeclNGen_5270_ = lean_ctor_get(v___x_5266_, 3);
v_traceState_5271_ = lean_ctor_get(v___x_5266_, 4);
v_recordedDeps_5272_ = lean_ctor_get(v___x_5266_, 6);
v_messages_5273_ = lean_ctor_get(v___x_5266_, 7);
v_infoState_5274_ = lean_ctor_get(v___x_5266_, 8);
v_snapshotTasks_5275_ = lean_ctor_get(v___x_5266_, 9);
v_isSharedCheck_5491_ = !lean_is_exclusive(v___x_5266_);
if (v_isSharedCheck_5491_ == 0)
{
lean_object* v_unused_5492_; 
v_unused_5492_ = lean_ctor_get(v___x_5266_, 5);
lean_dec(v_unused_5492_);
v___x_5277_ = v___x_5266_;
v_isShared_5278_ = v_isSharedCheck_5491_;
goto v_resetjp_5276_;
}
else
{
lean_inc(v_snapshotTasks_5275_);
lean_inc(v_infoState_5274_);
lean_inc(v_messages_5273_);
lean_inc(v_recordedDeps_5272_);
lean_inc(v_traceState_5271_);
lean_inc(v_auxDeclNGen_5270_);
lean_inc(v_ngen_5269_);
lean_inc(v_nextMacroScope_5268_);
lean_inc(v_env_5267_);
lean_dec(v___x_5266_);
v___x_5277_ = lean_box(0);
v_isShared_5278_ = v_isSharedCheck_5491_;
goto v_resetjp_5276_;
}
v_resetjp_5276_:
{
lean_object* v___x_5279_; lean_object* v___x_5280_; lean_object* v___x_5281_; lean_object* v___x_5283_; 
lean_inc(v_decl_4444_);
v___x_5279_ = l_Lean_Declaration_getNames(v_decl_4444_);
v___x_5280_ = l_List_foldl___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__1(v_env_5267_, v___x_5279_);
v___x_5281_ = lean_obj_once(&l_Lean_snapshotEnvLinterOptions___closed__2, &l_Lean_snapshotEnvLinterOptions___closed__2_once, _init_l_Lean_snapshotEnvLinterOptions___closed__2);
if (v_isShared_5278_ == 0)
{
lean_ctor_set(v___x_5277_, 5, v___x_5281_);
lean_ctor_set(v___x_5277_, 0, v___x_5280_);
v___x_5283_ = v___x_5277_;
goto v_reusejp_5282_;
}
else
{
lean_object* v_reuseFailAlloc_5490_; 
v_reuseFailAlloc_5490_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_5490_, 0, v___x_5280_);
lean_ctor_set(v_reuseFailAlloc_5490_, 1, v_nextMacroScope_5268_);
lean_ctor_set(v_reuseFailAlloc_5490_, 2, v_ngen_5269_);
lean_ctor_set(v_reuseFailAlloc_5490_, 3, v_auxDeclNGen_5270_);
lean_ctor_set(v_reuseFailAlloc_5490_, 4, v_traceState_5271_);
lean_ctor_set(v_reuseFailAlloc_5490_, 5, v___x_5281_);
lean_ctor_set(v_reuseFailAlloc_5490_, 6, v_recordedDeps_5272_);
lean_ctor_set(v_reuseFailAlloc_5490_, 7, v_messages_5273_);
lean_ctor_set(v_reuseFailAlloc_5490_, 8, v_infoState_5274_);
lean_ctor_set(v_reuseFailAlloc_5490_, 9, v_snapshotTasks_5275_);
v___x_5283_ = v_reuseFailAlloc_5490_;
goto v_reusejp_5282_;
}
v_reusejp_5282_:
{
lean_object* v___x_5284_; lean_object* v___x_5285_; lean_object* v___y_5287_; lean_object* v___y_5288_; uint8_t v___y_5289_; lean_object* v___y_5290_; lean_object* v___y_5291_; lean_object* v___y_5292_; lean_object* v_fst_5348_; lean_object* v_fst_5349_; uint8_t v_snd_5350_; lean_object* v_exportedInfo_x3f_5351_; lean_object* v___y_5352_; lean_object* v___y_5353_; lean_object* v___y_5363_; lean_object* v_exportedInfo_x3f_5364_; lean_object* v___y_5365_; lean_object* v___y_5366_; lean_object* v___y_5372_; lean_object* v___y_5373_; lean_object* v___y_5374_; lean_object* v___y_5375_; uint8_t v___y_5376_; lean_object* v___y_5381_; lean_object* v_toConstantVal_5382_; uint8_t v_safety_5383_; uint8_t v___y_5384_; lean_object* v___y_5385_; lean_object* v___y_5386_; lean_object* v___y_5390_; uint8_t v___y_5391_; lean_object* v___y_5392_; lean_object* v___y_5393_; lean_object* v_defn_5397_; lean_object* v___y_5398_; lean_object* v___y_5399_; 
v___x_5284_ = lean_st_ref_put(v_a_4447_, v___x_5283_);
v___x_5285_ = lean_box(0);
switch(lean_obj_tag(v_decl_4444_))
{
case 2:
{
lean_object* v_val_5421_; lean_object* v_exportedInfo_x3f_5423_; lean_object* v___y_5424_; lean_object* v___y_5425_; lean_object* v___y_5431_; lean_object* v___y_5432_; lean_object* v___x_5437_; 
v_val_5421_ = lean_ctor_get(v_decl_4444_, 0);
v___x_5437_ = lean_st_ref_get(v_a_4447_);
if (v_forceExpose_4445_ == 0)
{
lean_object* v_env_5438_; lean_object* v___x_5439_; uint8_t v_isModule_5440_; 
v_env_5438_ = lean_ctor_get(v___x_5437_, 0);
lean_inc_ref(v_env_5438_);
lean_dec(v___x_5437_);
v___x_5439_ = l_Lean_Environment_header(v_env_5438_);
lean_dec_ref(v_env_5438_);
v_isModule_5440_ = lean_ctor_get_uint8(v___x_5439_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_5439_);
if (v_isModule_5440_ == 0)
{
v_exportedInfo_x3f_5423_ = v___x_5285_;
v___y_5424_ = v_a_4446_;
v___y_5425_ = v_a_4447_;
goto v___jp_5422_;
}
else
{
if (v___x_4848_ == 0)
{
v___y_5431_ = v_a_4446_;
v___y_5432_ = v_a_4447_;
goto v___jp_5430_;
}
else
{
lean_object* v_toConstantVal_5441_; lean_object* v_name_5442_; lean_object* v___x_5443_; lean_object* v___x_5444_; lean_object* v___x_5445_; lean_object* v___x_5446_; lean_object* v___x_5447_; lean_object* v___x_5448_; 
v_toConstantVal_5441_ = lean_ctor_get(v_val_5421_, 0);
v_name_5442_ = lean_ctor_get(v_toConstantVal_5441_, 0);
v___x_5443_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__2, &l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__2_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__2);
lean_inc(v_name_5442_);
v___x_5444_ = l_Lean_MessageData_ofName(v_name_5442_);
v___x_5445_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5445_, 0, v___x_5443_);
lean_ctor_set(v___x_5445_, 1, v___x_5444_);
v___x_5446_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3);
v___x_5447_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5447_, 0, v___x_5445_);
lean_ctor_set(v___x_5447_, 1, v___x_5446_);
v___x_5448_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4621_, v___x_5447_, v_a_4446_, v_a_4447_);
if (lean_ptr_tag(v___x_5448_) == 0)
{
lean_dec_ref_known(v___x_5448_, 1);
v___y_5431_ = v_a_4446_;
v___y_5432_ = v_a_4447_;
goto v___jp_5430_;
}
else
{
lean_dec_ref_known(v_decl_4444_, 1);
return v___x_5448_;
}
}
}
}
else
{
lean_dec(v___x_5437_);
v_exportedInfo_x3f_5423_ = v___x_5285_;
v___y_5424_ = v_a_4446_;
v___y_5425_ = v_a_4447_;
goto v___jp_5422_;
}
v___jp_5422_:
{
lean_object* v_toConstantVal_5426_; lean_object* v_name_5427_; lean_object* v___x_5428_; uint8_t v___x_5429_; 
v_toConstantVal_5426_ = lean_ctor_get(v_val_5421_, 0);
v_name_5427_ = lean_ctor_get(v_toConstantVal_5426_, 0);
lean_inc_ref(v_val_5421_);
v___x_5428_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_5428_, 0, v_val_5421_);
v___x_5429_ = 1;
lean_inc(v_name_5427_);
v_fst_5348_ = v_name_5427_;
v_fst_5349_ = v___x_5428_;
v_snd_5350_ = v___x_5429_;
v_exportedInfo_x3f_5351_ = v_exportedInfo_x3f_5423_;
v___y_5352_ = v___y_5424_;
v___y_5353_ = v___y_5425_;
goto v___jp_5347_;
}
v___jp_5430_:
{
lean_object* v_toConstantVal_5433_; lean_object* v___x_5434_; lean_object* v___x_5435_; lean_object* v___x_5436_; 
v_toConstantVal_5433_ = lean_ctor_get(v_val_5421_, 0);
lean_inc_ref(v_toConstantVal_5433_);
v___x_5434_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5434_, 0, v_toConstantVal_5433_);
lean_ctor_set_uint8(v___x_5434_, sizeof(void*)*1, v___x_5125_);
v___x_5435_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5435_, 0, v___x_5434_);
v___x_5436_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5436_, 0, v___x_5435_);
v_exportedInfo_x3f_5423_ = v___x_5436_;
v___y_5424_ = v___y_5431_;
v___y_5425_ = v___y_5432_;
goto v___jp_5422_;
}
}
case 1:
{
lean_object* v_val_5449_; 
v_val_5449_ = lean_ctor_get(v_decl_4444_, 0);
lean_inc_ref(v_val_5449_);
v_defn_5397_ = v_val_5449_;
v___y_5398_ = v_a_4446_;
v___y_5399_ = v_a_4447_;
goto v___jp_5396_;
}
case 5:
{
lean_object* v_defns_5450_; 
v_defns_5450_ = lean_ctor_get(v_decl_4444_, 0);
if (lean_obj_tag(v_defns_5450_) == 1)
{
lean_object* v_tail_5451_; 
v_tail_5451_ = lean_ctor_get(v_defns_5450_, 1);
if (lean_obj_tag(v_tail_5451_) == 0)
{
lean_object* v_head_5452_; 
v_head_5452_ = lean_ctor_get(v_defns_5450_, 0);
lean_inc(v_head_5452_);
v_defn_5397_ = v_head_5452_;
v___y_5398_ = v_a_4446_;
v___y_5399_ = v_a_4447_;
goto v___jp_5396_;
}
else
{
v___y_4623_ = v_a_4446_;
v_options_4624_ = v_options_4476_;
v_inheritedTraceOptions_4625_ = v_inheritedTraceOptions_4477_;
v___y_4626_ = v_a_4447_;
goto v___jp_4622_;
}
}
else
{
v___y_4623_ = v_a_4446_;
v_options_4624_ = v_options_4476_;
v_inheritedTraceOptions_4625_ = v_inheritedTraceOptions_4477_;
v___y_4626_ = v_a_4447_;
goto v___jp_4622_;
}
}
case 3:
{
lean_object* v_val_5453_; lean_object* v_exportedInfo_x3f_5455_; lean_object* v___y_5456_; lean_object* v___y_5457_; lean_object* v___y_5463_; lean_object* v___y_5464_; lean_object* v___x_5470_; lean_object* v_env_5471_; lean_object* v___x_5472_; 
v_val_5453_ = lean_ctor_get(v_decl_4444_, 0);
v___x_5470_ = lean_st_ref_get(v_a_4447_);
v_env_5471_ = lean_ctor_get(v___x_5470_, 0);
lean_inc_ref(v_env_5471_);
lean_dec(v___x_5470_);
v___x_5472_ = lean_st_ref_get(v_a_4447_);
if (v_forceExpose_4445_ == 0)
{
lean_object* v_env_5473_; lean_object* v___x_5474_; uint8_t v_isModule_5475_; 
v_env_5473_ = lean_ctor_get(v___x_5472_, 0);
lean_inc_ref(v_env_5473_);
lean_dec(v___x_5472_);
v___x_5474_ = l_Lean_Environment_header(v_env_5471_);
lean_dec_ref(v_env_5471_);
v_isModule_5475_ = lean_ctor_get_uint8(v___x_5474_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_5474_);
if (v_isModule_5475_ == 0)
{
lean_dec_ref(v_env_5473_);
v_exportedInfo_x3f_5455_ = v___x_5285_;
v___y_5456_ = v_a_4446_;
v___y_5457_ = v_a_4447_;
goto v___jp_5454_;
}
else
{
uint8_t v_isExporting_5476_; 
v_isExporting_5476_ = lean_ctor_get_uint8(v_env_5473_, sizeof(void*)*13);
lean_dec_ref(v_env_5473_);
if (v_isExporting_5476_ == 0)
{
if (v___x_4848_ == 0)
{
v___y_5463_ = v_a_4446_;
v___y_5464_ = v_a_4447_;
goto v___jp_5462_;
}
else
{
lean_object* v_toConstantVal_5477_; lean_object* v_name_5478_; lean_object* v___x_5479_; lean_object* v___x_5480_; lean_object* v___x_5481_; lean_object* v___x_5482_; lean_object* v___x_5483_; lean_object* v___x_5484_; 
v_toConstantVal_5477_ = lean_ctor_get(v_val_5453_, 0);
v_name_5478_ = lean_ctor_get(v_toConstantVal_5477_, 0);
v___x_5479_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__4, &l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__4_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__4);
lean_inc(v_name_5478_);
v___x_5480_ = l_Lean_MessageData_ofName(v_name_5478_);
v___x_5481_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5481_, 0, v___x_5479_);
lean_ctor_set(v___x_5481_, 1, v___x_5480_);
v___x_5482_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3);
v___x_5483_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5483_, 0, v___x_5481_);
lean_ctor_set(v___x_5483_, 1, v___x_5482_);
v___x_5484_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4621_, v___x_5483_, v_a_4446_, v_a_4447_);
if (lean_ptr_tag(v___x_5484_) == 0)
{
lean_dec_ref_known(v___x_5484_, 1);
v___y_5463_ = v_a_4446_;
v___y_5464_ = v_a_4447_;
goto v___jp_5462_;
}
else
{
lean_dec_ref_known(v_decl_4444_, 1);
return v___x_5484_;
}
}
}
else
{
v_exportedInfo_x3f_5455_ = v___x_5285_;
v___y_5456_ = v_a_4446_;
v___y_5457_ = v_a_4447_;
goto v___jp_5454_;
}
}
}
else
{
lean_dec(v___x_5472_);
lean_dec_ref(v_env_5471_);
v_exportedInfo_x3f_5455_ = v___x_5285_;
v___y_5456_ = v_a_4446_;
v___y_5457_ = v_a_4447_;
goto v___jp_5454_;
}
v___jp_5454_:
{
lean_object* v_toConstantVal_5458_; lean_object* v_name_5459_; lean_object* v___x_5460_; uint8_t v___x_5461_; 
v_toConstantVal_5458_ = lean_ctor_get(v_val_5453_, 0);
v_name_5459_ = lean_ctor_get(v_toConstantVal_5458_, 0);
lean_inc_ref(v_val_5453_);
v___x_5460_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_5460_, 0, v_val_5453_);
v___x_5461_ = 3;
lean_inc(v_name_5459_);
v_fst_5348_ = v_name_5459_;
v_fst_5349_ = v___x_5460_;
v_snd_5350_ = v___x_5461_;
v_exportedInfo_x3f_5351_ = v_exportedInfo_x3f_5455_;
v___y_5352_ = v___y_5456_;
v___y_5353_ = v___y_5457_;
goto v___jp_5347_;
}
v___jp_5462_:
{
lean_object* v_toConstantVal_5465_; uint8_t v_isUnsafe_5466_; lean_object* v___x_5467_; lean_object* v___x_5468_; lean_object* v___x_5469_; 
v_toConstantVal_5465_ = lean_ctor_get(v_val_5453_, 0);
v_isUnsafe_5466_ = lean_ctor_get_uint8(v_val_5453_, sizeof(void*)*3);
lean_inc_ref(v_toConstantVal_5465_);
v___x_5467_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5467_, 0, v_toConstantVal_5465_);
lean_ctor_set_uint8(v___x_5467_, sizeof(void*)*1, v_isUnsafe_5466_);
v___x_5468_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5468_, 0, v___x_5467_);
v___x_5469_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5469_, 0, v___x_5468_);
v_exportedInfo_x3f_5455_ = v___x_5469_;
v___y_5456_ = v___y_5463_;
v___y_5457_ = v___y_5464_;
goto v___jp_5454_;
}
}
case 0:
{
lean_object* v_val_5485_; lean_object* v_toConstantVal_5486_; lean_object* v_name_5487_; lean_object* v___x_5488_; uint8_t v___x_5489_; 
v_val_5485_ = lean_ctor_get(v_decl_4444_, 0);
v_toConstantVal_5486_ = lean_ctor_get(v_val_5485_, 0);
v_name_5487_ = lean_ctor_get(v_toConstantVal_5486_, 0);
lean_inc_ref(v_val_5485_);
v___x_5488_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5488_, 0, v_val_5485_);
v___x_5489_ = 2;
lean_inc(v_name_5487_);
v_fst_5348_ = v_name_5487_;
v_fst_5349_ = v___x_5488_;
v_snd_5350_ = v___x_5489_;
v_exportedInfo_x3f_5351_ = v___x_5285_;
v___y_5352_ = v_a_4446_;
v___y_5353_ = v_a_4447_;
goto v___jp_5347_;
}
default: 
{
v___y_4623_ = v_a_4446_;
v_options_4624_ = v_options_4476_;
v_inheritedTraceOptions_4625_ = v_inheritedTraceOptions_4477_;
v___y_4626_ = v_a_4447_;
goto v___jp_4622_;
}
}
v___jp_5286_:
{
lean_object* v___x_5293_; uint8_t v___x_5294_; 
lean_inc(v_decl_4444_);
v___x_5293_ = l_Lean_Declaration_getTopLevelNames(v_decl_4444_);
v___x_5294_ = l_List_all___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__2(v___x_5293_);
lean_dec(v___x_5293_);
if (v___x_5294_ == 0)
{
if (!lean_is_scalar(v___y_5290_))
{
lean_object* v___x_5302_; lean_object* v_env_5303_; lean_object* v___x_5304_; lean_object* v___x_5305_; uint8_t v___x_5306_; lean_object* v___x_5307_; 
v___x_5302_ = lean_st_ref_get(v___y_5292_);
v_env_5303_ = lean_ctor_get(v___x_5302_, 0);
lean_inc_ref(v_env_5303_);
lean_dec(v___x_5302_);
v___x_5304_ = l___private_Lean_OriginalConstKind_0__Lean_privateConstKindsExt;
v___x_5305_ = lean_box(1);
v___x_5306_ = 0;
lean_inc(v___y_5287_);
v___x_5307_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v___x_5304_, v_env_5303_, v___y_5287_, v___x_5305_, v___x_5306_);
lean_dec_ref(v_env_5303_);
if (!lean_is_scalar(v___x_5307_))
{
lean_dec_ref_known(v___x_5307_, 1);
v___y_5238_ = v___y_5287_;
v___y_5239_ = v___y_5288_;
v___y_5240_ = v___y_5289_;
v_exportedInfo_x3f_5241_ = v___y_5290_;
v___y_5242_ = v___y_5291_;
v___y_5243_ = v___y_5292_;
goto v___jp_5237_;
}
else
{
lean_object* v___x_5308_; lean_object* v_env_5309_; lean_object* v_nextMacroScope_5310_; lean_object* v_ngen_5311_; lean_object* v_auxDeclNGen_5312_; lean_object* v_traceState_5313_; lean_object* v_recordedDeps_5314_; lean_object* v_messages_5315_; lean_object* v_infoState_5316_; lean_object* v_snapshotTasks_5317_; lean_object* v___x_5319_; uint8_t v_isShared_5320_; uint8_t v_isSharedCheck_5327_; 
v___x_5308_ = lean_st_ref_take(v___y_5292_);
v_env_5309_ = lean_ctor_get(v___x_5308_, 0);
v_nextMacroScope_5310_ = lean_ctor_get(v___x_5308_, 1);
v_ngen_5311_ = lean_ctor_get(v___x_5308_, 2);
v_auxDeclNGen_5312_ = lean_ctor_get(v___x_5308_, 3);
v_traceState_5313_ = lean_ctor_get(v___x_5308_, 4);
v_recordedDeps_5314_ = lean_ctor_get(v___x_5308_, 6);
v_messages_5315_ = lean_ctor_get(v___x_5308_, 7);
v_infoState_5316_ = lean_ctor_get(v___x_5308_, 8);
v_snapshotTasks_5317_ = lean_ctor_get(v___x_5308_, 9);
v_isSharedCheck_5327_ = !lean_is_exclusive(v___x_5308_);
if (v_isSharedCheck_5327_ == 0)
{
lean_object* v_unused_5328_; 
v_unused_5328_ = lean_ctor_get(v___x_5308_, 5);
lean_dec(v_unused_5328_);
v___x_5319_ = v___x_5308_;
v_isShared_5320_ = v_isSharedCheck_5327_;
goto v_resetjp_5318_;
}
else
{
lean_inc(v_snapshotTasks_5317_);
lean_inc(v_infoState_5316_);
lean_inc(v_messages_5315_);
lean_inc(v_recordedDeps_5314_);
lean_inc(v_traceState_5313_);
lean_inc(v_auxDeclNGen_5312_);
lean_inc(v_ngen_5311_);
lean_inc(v_nextMacroScope_5310_);
lean_inc(v_env_5309_);
lean_dec(v___x_5308_);
v___x_5319_ = lean_box(0);
v_isShared_5320_ = v_isSharedCheck_5327_;
goto v_resetjp_5318_;
}
v_resetjp_5318_:
{
lean_object* v___x_5321_; lean_object* v___x_5322_; lean_object* v___x_5324_; 
v___x_5321_ = lean_box(v___y_5289_);
lean_inc(v___y_5287_);
v___x_5322_ = l_Lean_MapDeclarationExtension_insert___redArg(v___x_5304_, v_env_5309_, v___y_5287_, v___x_5321_, v___x_5294_);
if (v_isShared_5320_ == 0)
{
lean_ctor_set(v___x_5319_, 5, v___x_5281_);
lean_ctor_set(v___x_5319_, 0, v___x_5322_);
v___x_5324_ = v___x_5319_;
goto v_reusejp_5323_;
}
else
{
lean_object* v_reuseFailAlloc_5326_; 
v_reuseFailAlloc_5326_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_5326_, 0, v___x_5322_);
lean_ctor_set(v_reuseFailAlloc_5326_, 1, v_nextMacroScope_5310_);
lean_ctor_set(v_reuseFailAlloc_5326_, 2, v_ngen_5311_);
lean_ctor_set(v_reuseFailAlloc_5326_, 3, v_auxDeclNGen_5312_);
lean_ctor_set(v_reuseFailAlloc_5326_, 4, v_traceState_5313_);
lean_ctor_set(v_reuseFailAlloc_5326_, 5, v___x_5281_);
lean_ctor_set(v_reuseFailAlloc_5326_, 6, v_recordedDeps_5314_);
lean_ctor_set(v_reuseFailAlloc_5326_, 7, v_messages_5315_);
lean_ctor_set(v_reuseFailAlloc_5326_, 8, v_infoState_5316_);
lean_ctor_set(v_reuseFailAlloc_5326_, 9, v_snapshotTasks_5317_);
v___x_5324_ = v_reuseFailAlloc_5326_;
goto v_reusejp_5323_;
}
v_reusejp_5323_:
{
lean_object* v___x_5325_; 
v___x_5325_ = lean_st_ref_put(v___y_5292_, v___x_5324_);
v___y_5238_ = v___y_5287_;
v___y_5239_ = v___y_5288_;
v___y_5240_ = v___y_5289_;
v_exportedInfo_x3f_5241_ = v___y_5290_;
v___y_5242_ = v___y_5291_;
v___y_5243_ = v___y_5292_;
goto v___jp_5237_;
}
}
}
}
else
{
lean_object* v_toCold_5295_; lean_object* v_options_5296_; uint8_t v_hasTrace_5297_; 
v_toCold_5295_ = lean_ctor_get(v___y_5291_, 0);
v_options_5296_ = lean_ctor_get(v_toCold_5295_, 2);
v_hasTrace_5297_ = lean_ctor_get_uint8(v_options_5296_, sizeof(void*)*1);
if (v_hasTrace_5297_ == 0)
{
v___y_5260_ = v___y_5287_;
v___y_5261_ = v___y_5288_;
v___y_5262_ = v___y_5289_;
v___y_5263_ = v___y_5291_;
v___y_5264_ = v___y_5292_;
goto v___jp_5259_;
}
else
{
lean_object* v_inheritedTraceOptions_5298_; uint8_t v___x_5299_; 
v_inheritedTraceOptions_5298_ = lean_ctor_get(v_toCold_5295_, 11);
v___x_5299_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_5298_, v_options_5296_, v___x_4847_);
if (v___x_5299_ == 0)
{
v___y_5260_ = v___y_5287_;
v___y_5261_ = v___y_5288_;
v___y_5262_ = v___y_5289_;
v___y_5263_ = v___y_5291_;
v___y_5264_ = v___y_5292_;
goto v___jp_5259_;
}
else
{
lean_object* v___x_5300_; lean_object* v___x_5301_; 
v___x_5300_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3);
v___x_5301_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4621_, v___x_5300_, v___y_5291_, v___y_5292_);
if (lean_ptr_tag(v___x_5301_) == 0)
{
lean_dec_ref_known(v___x_5301_, 1);
v___y_5260_ = v___y_5287_;
v___y_5261_ = v___y_5288_;
v___y_5262_ = v___y_5289_;
v___y_5263_ = v___y_5291_;
v___y_5264_ = v___y_5292_;
goto v___jp_5259_;
}
else
{
lean_dec_ref(v___y_5288_);
lean_dec(v___y_5287_);
lean_dec(v_decl_4444_);
return v___x_5301_;
}
}
}
}
}
else
{
lean_object* v___x_5329_; lean_object* v___x_5330_; lean_object* v_a_5331_; uint8_t v___x_5332_; 
lean_dec(v___y_5290_);
v___x_5329_ = l_Lean_ResolveName_backward_privateInPublic;
v___x_5330_ = l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3___redArg(v___x_5329_, v___y_5291_);
v_a_5331_ = lean_ctor_get(v___x_5330_, 0);
lean_inc(v_a_5331_);
lean_dec_ref(v___x_5330_);
v___x_5332_ = lean_unbox(v_a_5331_);
lean_dec(v_a_5331_);
if (v___x_5332_ == 0)
{
lean_object* v_toCold_5333_; lean_object* v_options_5334_; uint8_t v_hasTrace_5335_; 
v_toCold_5333_ = lean_ctor_get(v___y_5291_, 0);
v_options_5334_ = lean_ctor_get(v_toCold_5333_, 2);
v_hasTrace_5335_ = lean_ctor_get_uint8(v_options_5334_, sizeof(void*)*1);
if (v_hasTrace_5335_ == 0)
{
v___y_5238_ = v___y_5287_;
v___y_5239_ = v___y_5288_;
v___y_5240_ = v___y_5289_;
v_exportedInfo_x3f_5241_ = v___x_5285_;
v___y_5242_ = v___y_5291_;
v___y_5243_ = v___y_5292_;
goto v___jp_5237_;
}
else
{
lean_object* v_inheritedTraceOptions_5336_; uint8_t v___x_5337_; 
v_inheritedTraceOptions_5336_ = lean_ctor_get(v_toCold_5333_, 11);
v___x_5337_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_5336_, v_options_5334_, v___x_4847_);
if (v___x_5337_ == 0)
{
v___y_5238_ = v___y_5287_;
v___y_5239_ = v___y_5288_;
v___y_5240_ = v___y_5289_;
v_exportedInfo_x3f_5241_ = v___x_5285_;
v___y_5242_ = v___y_5291_;
v___y_5243_ = v___y_5292_;
goto v___jp_5237_;
}
else
{
lean_object* v___x_5338_; lean_object* v___x_5339_; 
v___x_5338_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5);
v___x_5339_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4621_, v___x_5338_, v___y_5291_, v___y_5292_);
if (lean_ptr_tag(v___x_5339_) == 0)
{
lean_dec_ref_known(v___x_5339_, 1);
v___y_5238_ = v___y_5287_;
v___y_5239_ = v___y_5288_;
v___y_5240_ = v___y_5289_;
v_exportedInfo_x3f_5241_ = v___x_5285_;
v___y_5242_ = v___y_5291_;
v___y_5243_ = v___y_5292_;
goto v___jp_5237_;
}
else
{
lean_dec_ref(v___y_5288_);
lean_dec(v___y_5287_);
lean_dec(v_decl_4444_);
return v___x_5339_;
}
}
}
}
else
{
lean_object* v_toCold_5340_; lean_object* v_options_5341_; uint8_t v_hasTrace_5342_; 
v_toCold_5340_ = lean_ctor_get(v___y_5291_, 0);
v_options_5341_ = lean_ctor_get(v_toCold_5340_, 2);
v_hasTrace_5342_ = lean_ctor_get_uint8(v_options_5341_, sizeof(void*)*1);
if (v_hasTrace_5342_ == 0)
{
v___y_5253_ = v___y_5287_;
v___y_5254_ = v___y_5288_;
v___y_5255_ = v___y_5289_;
v___y_5256_ = v___y_5291_;
v___y_5257_ = v___y_5292_;
goto v___jp_5252_;
}
else
{
lean_object* v_inheritedTraceOptions_5343_; uint8_t v___x_5344_; 
v_inheritedTraceOptions_5343_ = lean_ctor_get(v_toCold_5340_, 11);
v___x_5344_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_5343_, v_options_5341_, v___x_4847_);
if (v___x_5344_ == 0)
{
v___y_5253_ = v___y_5287_;
v___y_5254_ = v___y_5288_;
v___y_5255_ = v___y_5289_;
v___y_5256_ = v___y_5291_;
v___y_5257_ = v___y_5292_;
goto v___jp_5252_;
}
else
{
lean_object* v___x_5345_; lean_object* v___x_5346_; 
v___x_5345_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7);
v___x_5346_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4621_, v___x_5345_, v___y_5291_, v___y_5292_);
if (lean_ptr_tag(v___x_5346_) == 0)
{
lean_dec_ref_known(v___x_5346_, 1);
v___y_5253_ = v___y_5287_;
v___y_5254_ = v___y_5288_;
v___y_5255_ = v___y_5289_;
v___y_5256_ = v___y_5291_;
v___y_5257_ = v___y_5292_;
goto v___jp_5252_;
}
else
{
lean_dec_ref(v___y_5288_);
lean_dec(v___y_5287_);
lean_dec(v_decl_4444_);
return v___x_5346_;
}
}
}
}
}
}
v___jp_5347_:
{
lean_object* v___x_5354_; lean_object* v_env_5355_; uint8_t v___x_5356_; 
v___x_5354_ = lean_st_ref_get(v___y_5353_);
v_env_5355_ = lean_ctor_get(v___x_5354_, 0);
lean_inc_ref(v_env_5355_);
lean_dec(v___x_5354_);
v___x_5356_ = l_Lean_Environment_containsOnBranch(v_env_5355_, v_fst_5348_);
lean_dec_ref(v_env_5355_);
if (v___x_5356_ == 0)
{
v___y_5287_ = v_fst_5348_;
v___y_5288_ = v_fst_5349_;
v___y_5289_ = v_snd_5350_;
v___y_5290_ = v_exportedInfo_x3f_5351_;
v___y_5291_ = v___y_5352_;
v___y_5292_ = v___y_5353_;
goto v___jp_5286_;
}
else
{
lean_object* v___x_5357_; lean_object* v_env_5358_; lean_object* v___x_5359_; lean_object* v___x_5360_; lean_object* v___x_5361_; 
lean_dec(v_exportedInfo_x3f_5351_);
lean_dec_ref(v_fst_5349_);
lean_dec(v_decl_4444_);
v___x_5357_ = lean_st_ref_get(v___y_5353_);
v_env_5358_ = lean_ctor_get(v___x_5357_, 0);
lean_inc_ref(v_env_5358_);
lean_dec(v___x_5357_);
v___x_5359_ = lean_elab_environment_to_kernel_env(v_env_5358_);
lean_dec_ref(v_env_5358_);
v___x_5360_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5360_, 0, v___x_5359_);
lean_ctor_set(v___x_5360_, 1, v_fst_5348_);
v___x_5361_ = l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0___redArg(v___x_5360_, v___y_5352_, v___y_5353_);
return v___x_5361_;
}
}
v___jp_5362_:
{
lean_object* v_toConstantVal_5367_; lean_object* v_name_5368_; lean_object* v___x_5369_; uint8_t v___x_5370_; 
v_toConstantVal_5367_ = lean_ctor_get(v___y_5363_, 0);
v_name_5368_ = lean_ctor_get(v_toConstantVal_5367_, 0);
lean_inc(v_name_5368_);
v___x_5369_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5369_, 0, v___y_5363_);
v___x_5370_ = 0;
v_fst_5348_ = v_name_5368_;
v_fst_5349_ = v___x_5369_;
v_snd_5350_ = v___x_5370_;
v_exportedInfo_x3f_5351_ = v_exportedInfo_x3f_5364_;
v___y_5352_ = v___y_5365_;
v___y_5353_ = v___y_5366_;
goto v___jp_5347_;
}
v___jp_5371_:
{
lean_object* v___x_5377_; lean_object* v___x_5378_; lean_object* v___x_5379_; 
v___x_5377_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5377_, 0, v___y_5375_);
lean_ctor_set_uint8(v___x_5377_, sizeof(void*)*1, v___y_5376_);
v___x_5378_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5378_, 0, v___x_5377_);
v___x_5379_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5379_, 0, v___x_5378_);
v___y_5363_ = v___y_5372_;
v_exportedInfo_x3f_5364_ = v___x_5379_;
v___y_5365_ = v___y_5373_;
v___y_5366_ = v___y_5374_;
goto v___jp_5362_;
}
v___jp_5380_:
{
uint8_t v___x_5387_; uint8_t v___x_5388_; 
v___x_5387_ = 1;
v___x_5388_ = l_Lean_instBEqDefinitionSafety_beq(v_safety_5383_, v___x_5387_);
if (v___x_5388_ == 0)
{
v___y_5372_ = v___y_5381_;
v___y_5373_ = v___y_5385_;
v___y_5374_ = v___y_5386_;
v___y_5375_ = v_toConstantVal_5382_;
v___y_5376_ = v___y_5384_;
goto v___jp_5371_;
}
else
{
v___y_5372_ = v___y_5381_;
v___y_5373_ = v___y_5385_;
v___y_5374_ = v___y_5386_;
v___y_5375_ = v_toConstantVal_5382_;
v___y_5376_ = v___x_5125_;
goto v___jp_5371_;
}
}
v___jp_5389_:
{
lean_object* v_toConstantVal_5394_; uint8_t v_safety_5395_; 
v_toConstantVal_5394_ = lean_ctor_get(v___y_5390_, 0);
lean_inc_ref(v_toConstantVal_5394_);
v_safety_5395_ = lean_ctor_get_uint8(v___y_5390_, sizeof(void*)*4);
v___y_5381_ = v___y_5390_;
v_toConstantVal_5382_ = v_toConstantVal_5394_;
v_safety_5383_ = v_safety_5395_;
v___y_5384_ = v___y_5391_;
v___y_5385_ = v___y_5392_;
v___y_5386_ = v___y_5393_;
goto v___jp_5380_;
}
v___jp_5396_:
{
lean_object* v___x_5400_; lean_object* v_env_5401_; lean_object* v___x_5402_; 
v___x_5400_ = lean_st_ref_get(v___y_5399_);
v_env_5401_ = lean_ctor_get(v___x_5400_, 0);
lean_inc_ref(v_env_5401_);
lean_dec(v___x_5400_);
v___x_5402_ = lean_st_ref_get(v___y_5399_);
if (v_forceExpose_4445_ == 0)
{
lean_object* v_env_5403_; lean_object* v___x_5404_; uint8_t v_isModule_5405_; 
v_env_5403_ = lean_ctor_get(v___x_5402_, 0);
lean_inc_ref(v_env_5403_);
lean_dec(v___x_5402_);
v___x_5404_ = l_Lean_Environment_header(v_env_5401_);
lean_dec_ref(v_env_5401_);
v_isModule_5405_ = lean_ctor_get_uint8(v___x_5404_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_5404_);
if (v_isModule_5405_ == 0)
{
lean_dec_ref(v_env_5403_);
v___y_5363_ = v_defn_5397_;
v_exportedInfo_x3f_5364_ = v___x_5285_;
v___y_5365_ = v___y_5398_;
v___y_5366_ = v___y_5399_;
goto v___jp_5362_;
}
else
{
uint8_t v_isExporting_5406_; 
v_isExporting_5406_ = lean_ctor_get_uint8(v_env_5403_, sizeof(void*)*13);
lean_dec_ref(v_env_5403_);
if (v_isExporting_5406_ == 0)
{
lean_object* v_toCold_5407_; lean_object* v_options_5408_; uint8_t v_hasTrace_5409_; 
v_toCold_5407_ = lean_ctor_get(v___y_5398_, 0);
v_options_5408_ = lean_ctor_get(v_toCold_5407_, 2);
v_hasTrace_5409_ = lean_ctor_get_uint8(v_options_5408_, sizeof(void*)*1);
if (v_hasTrace_5409_ == 0)
{
v___y_5390_ = v_defn_5397_;
v___y_5391_ = v_isModule_5405_;
v___y_5392_ = v___y_5398_;
v___y_5393_ = v___y_5399_;
goto v___jp_5389_;
}
else
{
lean_object* v_inheritedTraceOptions_5410_; uint8_t v___x_5411_; 
v_inheritedTraceOptions_5410_ = lean_ctor_get(v_toCold_5407_, 11);
v___x_5411_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_5410_, v_options_5408_, v___x_4847_);
if (v___x_5411_ == 0)
{
v___y_5390_ = v_defn_5397_;
v___y_5391_ = v_isModule_5405_;
v___y_5392_ = v___y_5398_;
v___y_5393_ = v___y_5399_;
goto v___jp_5389_;
}
else
{
lean_object* v_toConstantVal_5412_; uint8_t v_safety_5413_; lean_object* v_name_5414_; lean_object* v___x_5415_; lean_object* v___x_5416_; lean_object* v___x_5417_; lean_object* v___x_5418_; lean_object* v___x_5419_; lean_object* v___x_5420_; 
v_toConstantVal_5412_ = lean_ctor_get(v_defn_5397_, 0);
lean_inc_ref(v_toConstantVal_5412_);
v_safety_5413_ = lean_ctor_get_uint8(v_defn_5397_, sizeof(void*)*4);
v_name_5414_ = lean_ctor_get(v_toConstantVal_5412_, 0);
v___x_5415_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1);
lean_inc(v_name_5414_);
v___x_5416_ = l_Lean_MessageData_ofName(v_name_5414_);
v___x_5417_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5417_, 0, v___x_5415_);
lean_ctor_set(v___x_5417_, 1, v___x_5416_);
v___x_5418_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3);
v___x_5419_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5419_, 0, v___x_5417_);
lean_ctor_set(v___x_5419_, 1, v___x_5418_);
v___x_5420_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4621_, v___x_5419_, v___y_5398_, v___y_5399_);
if (lean_ptr_tag(v___x_5420_) == 0)
{
lean_dec_ref_known(v___x_5420_, 1);
v___y_5381_ = v_defn_5397_;
v_toConstantVal_5382_ = v_toConstantVal_5412_;
v_safety_5383_ = v_safety_5413_;
v___y_5384_ = v_isModule_5405_;
v___y_5385_ = v___y_5398_;
v___y_5386_ = v___y_5399_;
goto v___jp_5380_;
}
else
{
lean_dec_ref(v_toConstantVal_5412_);
lean_dec_ref(v_defn_5397_);
lean_dec(v_decl_4444_);
return v___x_5420_;
}
}
}
}
else
{
v___y_5363_ = v_defn_5397_;
v_exportedInfo_x3f_5364_ = v___x_5285_;
v___y_5365_ = v___y_5398_;
v___y_5366_ = v___y_5399_;
goto v___jp_5362_;
}
}
}
else
{
lean_dec(v___x_5402_);
lean_dec_ref(v_env_5401_);
v___y_5363_ = v_defn_5397_;
v_exportedInfo_x3f_5364_ = v___x_5285_;
v___y_5365_ = v___y_5398_;
v___y_5366_ = v___y_5399_;
goto v___jp_5362_;
}
}
}
}
}
else
{
goto v___jp_4940_;
}
v___jp_5126_:
{
lean_object* v___x_5138_; 
lean_inc_ref(v___y_5134_);
v___x_5138_ = l_Lean_Environment_AddConstAsyncResult_commitConst(v___y_5135_, v___y_5134_, v___y_5128_, v___y_5137_);
if (lean_ptr_tag(v___x_5138_) == 0)
{
lean_object* v___x_5139_; lean_object* v___x_5141_; uint8_t v_isShared_5142_; uint8_t v_isSharedCheck_5194_; 
lean_dec_ref_known(v___x_5138_, 1);
lean_dec(v___y_5127_);
lean_inc_ref(v___y_5131_);
v___x_5139_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_5131_, v___y_5136_);
v_isSharedCheck_5194_ = !lean_is_exclusive(v___x_5139_);
if (v_isSharedCheck_5194_ == 0)
{
lean_object* v_unused_5195_; 
v_unused_5195_ = lean_ctor_get(v___x_5139_, 0);
lean_dec(v_unused_5195_);
v___x_5141_ = v___x_5139_;
v_isShared_5142_ = v_isSharedCheck_5194_;
goto v_resetjp_5140_;
}
else
{
lean_dec(v___x_5139_);
v___x_5141_ = lean_box(0);
v_isShared_5142_ = v_isSharedCheck_5194_;
goto v_resetjp_5140_;
}
v_resetjp_5140_:
{
lean_object* v___x_5143_; lean_object* v___x_5144_; uint8_t v___x_5145_; 
v___x_5143_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_5133_);
v___x_5144_ = l_Lean_Elab_async;
v___x_5145_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v___x_5143_, v___x_5144_);
lean_dec_ref(v___x_5143_);
if (v___x_5145_ == 0)
{
lean_object* v___x_5146_; lean_object* v_r_5147_; 
lean_del_object(v___x_5141_);
lean_dec_ref(v___y_5132_);
lean_dec_ref(v___y_5129_);
v___x_5146_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_5134_, v___y_5136_);
lean_dec_ref(v___x_5146_);
v_r_5147_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_4444_, v___y_5133_, v___y_5136_);
if (lean_ptr_tag(v_r_5147_) == 0)
{
lean_object* v_a_5148_; lean_object* v___x_5150_; uint8_t v_isShared_5151_; uint8_t v_isSharedCheck_5166_; 
v_a_5148_ = lean_ctor_get(v_r_5147_, 0);
v_isSharedCheck_5166_ = !lean_is_exclusive(v_r_5147_);
if (v_isSharedCheck_5166_ == 0)
{
v___x_5150_ = v_r_5147_;
v_isShared_5151_ = v_isSharedCheck_5166_;
goto v_resetjp_5149_;
}
else
{
lean_inc(v_a_5148_);
lean_dec(v_r_5147_);
v___x_5150_ = lean_box(0);
v_isShared_5151_ = v_isSharedCheck_5166_;
goto v_resetjp_5149_;
}
v_resetjp_5149_:
{
lean_object* v___x_5153_; 
lean_inc(v_a_5148_);
if (v_isShared_5151_ == 0)
{
lean_ctor_set_tag(v___x_5150_, 1);
v___x_5153_ = v___x_5150_;
goto v_reusejp_5152_;
}
else
{
lean_object* v_reuseFailAlloc_5165_; 
v_reuseFailAlloc_5165_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5165_, 0, v_a_5148_);
v___x_5153_ = v_reuseFailAlloc_5165_;
goto v_reusejp_5152_;
}
v_reusejp_5152_:
{
lean_object* v___x_5154_; 
v___x_5154_ = lean_apply_2(v___y_5130_, v___x_5153_, lean_box(0));
if (lean_ptr_tag(v___x_5154_) == 0)
{
lean_object* v___x_5155_; lean_object* v___x_5157_; uint8_t v_isShared_5158_; uint8_t v_isSharedCheck_5162_; 
lean_dec_ref_known(v___x_5154_, 1);
v___x_5155_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_5131_, v___y_5136_);
v_isSharedCheck_5162_ = !lean_is_exclusive(v___x_5155_);
if (v_isSharedCheck_5162_ == 0)
{
lean_object* v_unused_5163_; 
v_unused_5163_ = lean_ctor_get(v___x_5155_, 0);
lean_dec(v_unused_5163_);
v___x_5157_ = v___x_5155_;
v_isShared_5158_ = v_isSharedCheck_5162_;
goto v_resetjp_5156_;
}
else
{
lean_dec(v___x_5155_);
v___x_5157_ = lean_box(0);
v_isShared_5158_ = v_isSharedCheck_5162_;
goto v_resetjp_5156_;
}
v_resetjp_5156_:
{
lean_object* v___x_5160_; 
if (v_isShared_5158_ == 0)
{
lean_ctor_set(v___x_5157_, 0, v_a_5148_);
v___x_5160_ = v___x_5157_;
goto v_reusejp_5159_;
}
else
{
lean_object* v_reuseFailAlloc_5161_; 
v_reuseFailAlloc_5161_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5161_, 0, v_a_5148_);
v___x_5160_ = v_reuseFailAlloc_5161_;
goto v_reusejp_5159_;
}
v_reusejp_5159_:
{
return v___x_5160_;
}
}
}
else
{
lean_object* v_a_5164_; 
lean_dec(v_a_5148_);
v_a_5164_ = lean_ctor_get(v___x_5154_, 0);
lean_inc(v_a_5164_);
lean_dec_ref_known(v___x_5154_, 1);
v___y_4450_ = v___y_5131_;
v___y_4451_ = v___y_5136_;
v_a_4452_ = v_a_5164_;
goto v___jp_4449_;
}
}
}
}
else
{
lean_object* v_a_5167_; lean_object* v___x_5168_; lean_object* v___x_5169_; 
v_a_5167_ = lean_ctor_get(v_r_5147_, 0);
lean_inc(v_a_5167_);
lean_dec_ref_known(v_r_5147_, 1);
v___x_5168_ = lean_box(0);
v___x_5169_ = lean_apply_2(v___y_5130_, v___x_5168_, lean_box(0));
if (lean_ptr_tag(v___x_5169_) == 0)
{
lean_dec_ref_known(v___x_5169_, 1);
v___y_4450_ = v___y_5131_;
v___y_4451_ = v___y_5136_;
v_a_4452_ = v_a_5167_;
goto v___jp_4449_;
}
else
{
lean_object* v_a_5170_; 
lean_dec(v_a_5167_);
v_a_5170_ = lean_ctor_get(v___x_5169_, 0);
lean_inc(v_a_5170_);
lean_dec_ref_known(v___x_5169_, 1);
v___y_4450_ = v___y_5131_;
v___y_4451_ = v___y_5136_;
v_a_4452_ = v_a_5170_;
goto v___jp_4449_;
}
}
}
else
{
lean_object* v___x_5171_; lean_object* v___x_5173_; 
lean_dec_ref(v___y_5134_);
lean_dec_ref(v___y_5131_);
lean_dec_ref(v___y_5130_);
lean_dec(v_decl_4444_);
v___x_5171_ = l_IO_CancelToken_new();
if (v_isShared_5142_ == 0)
{
lean_ctor_set_tag(v___x_5141_, 1);
lean_ctor_set(v___x_5141_, 0, v___x_5171_);
v___x_5173_ = v___x_5141_;
goto v_reusejp_5172_;
}
else
{
lean_object* v_reuseFailAlloc_5193_; 
v_reuseFailAlloc_5193_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5193_, 0, v___x_5171_);
v___x_5173_ = v_reuseFailAlloc_5193_;
goto v_reusejp_5172_;
}
v_reusejp_5172_:
{
lean_object* v___x_5174_; lean_object* v___x_5175_; lean_object* v___x_5176_; lean_object* v___x_5177_; 
v___x_5174_ = lean_unsigned_to_nat(0u);
v___x_5175_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__1));
v___x_5176_ = l_Lean_Name_toString(v___x_5175_, v_hasTrace_4478_);
lean_inc_ref(v___x_5173_);
v___x_5177_ = l_Lean_Core_wrapAsyncAsSnapshot___redArg(v___y_5129_, v___x_5173_, v___x_5176_, v___y_5133_, v___y_5136_);
if (lean_ptr_tag(v___x_5177_) == 0)
{
lean_object* v_a_5178_; lean_object* v_checked_5179_; lean_object* v___x_5180_; lean_object* v___x_5181_; lean_object* v___x_5182_; lean_object* v___x_5183_; lean_object* v___x_5184_; 
v_a_5178_ = lean_ctor_get(v___x_5177_, 0);
lean_inc(v_a_5178_);
lean_dec_ref_known(v___x_5177_, 1);
v_checked_5179_ = lean_ctor_get(v___y_5132_, 2);
lean_inc_ref(v_checked_5179_);
lean_dec_ref(v___y_5132_);
v___x_5180_ = lean_io_map_task(v_a_5178_, v_checked_5179_, v___x_5174_, v___x_5125_);
v___x_5181_ = lean_box(0);
v___x_5182_ = lean_box(2);
v___x_5183_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_5183_, 0, v___x_5181_);
lean_ctor_set(v___x_5183_, 1, v___x_5182_);
lean_ctor_set(v___x_5183_, 2, v___x_5173_);
lean_ctor_set(v___x_5183_, 3, v___x_5180_);
v___x_5184_ = l_Lean_Core_logSnapshotTask___redArg(v___x_5183_, v___y_5136_);
return v___x_5184_;
}
else
{
lean_object* v_a_5185_; lean_object* v___x_5187_; uint8_t v_isShared_5188_; uint8_t v_isSharedCheck_5192_; 
lean_dec_ref(v___x_5173_);
lean_dec_ref(v___y_5132_);
v_a_5185_ = lean_ctor_get(v___x_5177_, 0);
v_isSharedCheck_5192_ = !lean_is_exclusive(v___x_5177_);
if (v_isSharedCheck_5192_ == 0)
{
v___x_5187_ = v___x_5177_;
v_isShared_5188_ = v_isSharedCheck_5192_;
goto v_resetjp_5186_;
}
else
{
lean_inc(v_a_5185_);
lean_dec(v___x_5177_);
v___x_5187_ = lean_box(0);
v_isShared_5188_ = v_isSharedCheck_5192_;
goto v_resetjp_5186_;
}
v_resetjp_5186_:
{
lean_object* v___x_5190_; 
if (v_isShared_5188_ == 0)
{
v___x_5190_ = v___x_5187_;
goto v_reusejp_5189_;
}
else
{
lean_object* v_reuseFailAlloc_5191_; 
v_reuseFailAlloc_5191_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5191_, 0, v_a_5185_);
v___x_5190_ = v_reuseFailAlloc_5191_;
goto v_reusejp_5189_;
}
v_reusejp_5189_:
{
return v___x_5190_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_5196_; lean_object* v___x_5198_; uint8_t v_isShared_5199_; uint8_t v_isSharedCheck_5207_; 
lean_dec_ref(v___y_5134_);
lean_dec_ref(v___y_5132_);
lean_dec_ref(v___y_5131_);
lean_dec_ref(v___y_5130_);
lean_dec_ref(v___y_5129_);
lean_dec(v_decl_4444_);
v_a_5196_ = lean_ctor_get(v___x_5138_, 0);
v_isSharedCheck_5207_ = !lean_is_exclusive(v___x_5138_);
if (v_isSharedCheck_5207_ == 0)
{
v___x_5198_ = v___x_5138_;
v_isShared_5199_ = v_isSharedCheck_5207_;
goto v_resetjp_5197_;
}
else
{
lean_inc(v_a_5196_);
lean_dec(v___x_5138_);
v___x_5198_ = lean_box(0);
v_isShared_5199_ = v_isSharedCheck_5207_;
goto v_resetjp_5197_;
}
v_resetjp_5197_:
{
lean_object* v___x_5200_; lean_object* v___x_5201_; lean_object* v___x_5202_; lean_object* v___x_5203_; lean_object* v___x_5205_; 
v___x_5200_ = lean_io_error_to_string(v_a_5196_);
v___x_5201_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_5201_, 0, v___x_5200_);
v___x_5202_ = l_Lean_MessageData_ofFormat(v___x_5201_);
v___x_5203_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5203_, 0, v___y_5127_);
lean_ctor_set(v___x_5203_, 1, v___x_5202_);
if (v_isShared_5199_ == 0)
{
lean_ctor_set(v___x_5198_, 0, v___x_5203_);
v___x_5205_ = v___x_5198_;
goto v_reusejp_5204_;
}
else
{
lean_object* v_reuseFailAlloc_5206_; 
v_reuseFailAlloc_5206_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5206_, 0, v___x_5203_);
v___x_5205_ = v_reuseFailAlloc_5206_;
goto v_reusejp_5204_;
}
v_reusejp_5204_:
{
return v___x_5205_;
}
}
}
}
v___jp_5208_:
{
lean_object* v_ref_5217_; lean_object* v___x_5218_; 
v_ref_5217_ = lean_ctor_get(v___y_5213_, 2);
lean_inc_ref(v___y_5215_);
v___x_5218_ = l_Lean_Environment_addConstAsync(v___y_5215_, v___y_5212_, v___y_5210_, v___y_5216_, v___x_5125_, v_hasTrace_4478_);
if (lean_ptr_tag(v___x_5218_) == 0)
{
lean_object* v_a_5219_; lean_object* v_mainEnv_5220_; lean_object* v_asyncEnv_5221_; lean_object* v___f_5222_; lean_object* v___f_5223_; lean_object* v___x_5224_; 
v_a_5219_ = lean_ctor_get(v___x_5218_, 0);
lean_inc_n(v_a_5219_, 3);
lean_dec_ref_known(v___x_5218_, 1);
v_mainEnv_5220_ = lean_ctor_get(v_a_5219_, 0);
lean_inc_ref(v_mainEnv_5220_);
v_asyncEnv_5221_ = lean_ctor_get(v_a_5219_, 1);
lean_inc_ref_n(v_asyncEnv_5221_, 2);
lean_inc(v_ref_5217_);
lean_inc(v___y_5214_);
v___f_5222_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__0___boxed), 5, 3);
lean_closure_set(v___f_5222_, 0, v___y_5214_);
lean_closure_set(v___f_5222_, 1, v_a_5219_);
lean_closure_set(v___f_5222_, 2, v_ref_5217_);
lean_inc(v_decl_4444_);
v___f_5223_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__2___boxed), 7, 3);
lean_closure_set(v___f_5223_, 0, v_a_5219_);
lean_closure_set(v___f_5223_, 1, v_asyncEnv_5221_);
lean_closure_set(v___f_5223_, 2, v_decl_4444_);
v___x_5224_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5224_, 0, v___y_5211_);
if (!lean_is_scalar(v___y_5209_))
{
lean_inc(v_ref_5217_);
v___y_5127_ = v_ref_5217_;
v___y_5128_ = v___x_5224_;
v___y_5129_ = v___f_5223_;
v___y_5130_ = v___f_5222_;
v___y_5131_ = v_mainEnv_5220_;
v___y_5132_ = v___y_5215_;
v___y_5133_ = v___y_5213_;
v___y_5134_ = v_asyncEnv_5221_;
v___y_5135_ = v_a_5219_;
v___y_5136_ = v___y_5214_;
v___y_5137_ = v___y_5209_;
goto v___jp_5126_;
}
else
{
lean_inc_ref(v___x_5224_);
lean_inc(v_ref_5217_);
v___y_5127_ = v_ref_5217_;
v___y_5128_ = v___x_5224_;
v___y_5129_ = v___f_5223_;
v___y_5130_ = v___f_5222_;
v___y_5131_ = v_mainEnv_5220_;
v___y_5132_ = v___y_5215_;
v___y_5133_ = v___y_5213_;
v___y_5134_ = v_asyncEnv_5221_;
v___y_5135_ = v_a_5219_;
v___y_5136_ = v___y_5214_;
v___y_5137_ = v___x_5224_;
goto v___jp_5126_;
}
}
else
{
lean_object* v_a_5225_; lean_object* v___x_5227_; uint8_t v_isShared_5228_; uint8_t v_isSharedCheck_5236_; 
lean_dec_ref(v___y_5215_);
lean_dec_ref(v___y_5211_);
lean_dec(v___y_5209_);
lean_dec(v_decl_4444_);
v_a_5225_ = lean_ctor_get(v___x_5218_, 0);
v_isSharedCheck_5236_ = !lean_is_exclusive(v___x_5218_);
if (v_isSharedCheck_5236_ == 0)
{
v___x_5227_ = v___x_5218_;
v_isShared_5228_ = v_isSharedCheck_5236_;
goto v_resetjp_5226_;
}
else
{
lean_inc(v_a_5225_);
lean_dec(v___x_5218_);
v___x_5227_ = lean_box(0);
v_isShared_5228_ = v_isSharedCheck_5236_;
goto v_resetjp_5226_;
}
v_resetjp_5226_:
{
lean_object* v___x_5229_; lean_object* v___x_5230_; lean_object* v___x_5231_; lean_object* v___x_5232_; lean_object* v___x_5234_; 
v___x_5229_ = lean_io_error_to_string(v_a_5225_);
v___x_5230_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_5230_, 0, v___x_5229_);
v___x_5231_ = l_Lean_MessageData_ofFormat(v___x_5230_);
lean_inc(v_ref_5217_);
v___x_5232_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5232_, 0, v_ref_5217_);
lean_ctor_set(v___x_5232_, 1, v___x_5231_);
if (v_isShared_5228_ == 0)
{
lean_ctor_set(v___x_5227_, 0, v___x_5232_);
v___x_5234_ = v___x_5227_;
goto v_reusejp_5233_;
}
else
{
lean_object* v_reuseFailAlloc_5235_; 
v_reuseFailAlloc_5235_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5235_, 0, v___x_5232_);
v___x_5234_ = v_reuseFailAlloc_5235_;
goto v_reusejp_5233_;
}
v_reusejp_5233_:
{
return v___x_5234_;
}
}
}
}
v___jp_5237_:
{
lean_object* v___x_5244_; 
v___x_5244_ = lean_st_ref_get(v___y_5243_);
if (!lean_is_scalar(v_exportedInfo_x3f_5241_))
{
lean_object* v_env_5247_; lean_object* v_val_5248_; uint8_t v___x_5249_; lean_object* v___x_5250_; lean_object* v___x_5251_; 
v_env_5247_ = lean_ctor_get(v___x_5244_, 0);
lean_inc_ref(v_env_5247_);
lean_dec(v___x_5244_);
v_val_5248_ = lean_ctor_get(v_exportedInfo_x3f_5241_, 0);
v___x_5249_ = l_Lean_ConstantKind_ofConstantInfo(v_val_5248_);
v___x_5250_ = lean_box(v___x_5249_);
v___x_5251_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5251_, 0, v___x_5250_);
v___y_5209_ = v_exportedInfo_x3f_5241_;
v___y_5210_ = v___y_5240_;
v___y_5211_ = v___y_5239_;
v___y_5212_ = v___y_5238_;
v___y_5213_ = v___y_5242_;
v___y_5214_ = v___y_5243_;
v___y_5215_ = v_env_5247_;
v___y_5216_ = v___x_5251_;
goto v___jp_5208_;
}
else
{
lean_object* v_env_5245_; lean_object* v___x_5246_; 
v_env_5245_ = lean_ctor_get(v___x_5244_, 0);
lean_inc_ref(v_env_5245_);
lean_dec(v___x_5244_);
v___x_5246_ = lean_box(0);
v___y_5209_ = v_exportedInfo_x3f_5241_;
v___y_5210_ = v___y_5240_;
v___y_5211_ = v___y_5239_;
v___y_5212_ = v___y_5238_;
v___y_5213_ = v___y_5242_;
v___y_5214_ = v___y_5243_;
v___y_5215_ = v_env_5245_;
v___y_5216_ = v___x_5246_;
goto v___jp_5208_;
}
}
v___jp_5252_:
{
lean_object* v___x_5258_; 
lean_inc_ref(v___y_5254_);
v___x_5258_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5258_, 0, v___y_5254_);
v___y_5238_ = v___y_5253_;
v___y_5239_ = v___y_5254_;
v___y_5240_ = v___y_5255_;
v_exportedInfo_x3f_5241_ = v___x_5258_;
v___y_5242_ = v___y_5256_;
v___y_5243_ = v___y_5257_;
goto v___jp_5237_;
}
v___jp_5259_:
{
lean_object* v___x_5265_; 
lean_inc_ref(v___y_5261_);
v___x_5265_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5265_, 0, v___y_5261_);
v___y_5238_ = v___y_5260_;
v___y_5239_ = v___y_5261_;
v___y_5240_ = v___y_5262_;
v_exportedInfo_x3f_5241_ = v___x_5265_;
v___y_5242_ = v___y_5263_;
v___y_5243_ = v___y_5264_;
goto v___jp_5237_;
}
}
else
{
goto v___jp_4940_;
}
v___jp_4849_:
{
lean_object* v___x_4853_; double v___x_4854_; double v___x_4855_; double v___x_4856_; double v___x_4857_; double v___x_4858_; lean_object* v___x_4859_; lean_object* v___x_4860_; lean_object* v___x_4861_; lean_object* v___x_4862_; lean_object* v___x_4863_; 
v___x_4853_ = lean_io_mono_nanos_now();
v___x_4854_ = lean_float_of_nat(v___y_4850_);
lean_dec(v___y_4850_);
v___x_4855_ = lean_float_of_bits(4741671816366391296ULL);
v___x_4856_ = lean_float_div(v___x_4854_, v___x_4855_);
v___x_4857_ = lean_float_of_nat(v___x_4853_);
lean_dec(v___x_4853_);
v___x_4858_ = lean_float_div(v___x_4857_, v___x_4855_);
v___x_4859_ = lean_box_float(v___x_4856_);
v___x_4860_ = lean_box_float(v___x_4858_);
v___x_4861_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4861_, 0, v___x_4859_);
lean_ctor_set(v___x_4861_, 1, v___x_4860_);
v___x_4862_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4862_, 0, v_a_4852_);
lean_ctor_set(v___x_4862_, 1, v___x_4861_);
v___x_4863_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2(v_cls_4621_, v_hasTrace_4478_, v___x_4846_, v_options_4476_, v___x_4848_, v___y_4851_, v___f_4845_, v___x_4862_, v_a_4446_, v_a_4447_);
return v___x_4863_;
}
v___jp_4864_:
{
lean_object* v___x_4868_; 
v___x_4868_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4868_, 0, v_a_4867_);
v___y_4850_ = v___y_4865_;
v___y_4851_ = v___y_4866_;
v_a_4852_ = v___x_4868_;
goto v___jp_4849_;
}
v___jp_4869_:
{
if (lean_ptr_tag(v___y_4872_) == 0)
{
lean_object* v_a_4873_; lean_object* v___x_4875_; uint8_t v_isShared_4876_; uint8_t v_isSharedCheck_4880_; 
v_a_4873_ = lean_ctor_get(v___y_4872_, 0);
v_isSharedCheck_4880_ = !lean_is_exclusive(v___y_4872_);
if (v_isSharedCheck_4880_ == 0)
{
v___x_4875_ = v___y_4872_;
v_isShared_4876_ = v_isSharedCheck_4880_;
goto v_resetjp_4874_;
}
else
{
lean_inc(v_a_4873_);
lean_dec(v___y_4872_);
v___x_4875_ = lean_box(0);
v_isShared_4876_ = v_isSharedCheck_4880_;
goto v_resetjp_4874_;
}
v_resetjp_4874_:
{
lean_object* v___x_4878_; 
if (v_isShared_4876_ == 0)
{
lean_ctor_set_tag(v___x_4875_, 1);
v___x_4878_ = v___x_4875_;
goto v_reusejp_4877_;
}
else
{
lean_object* v_reuseFailAlloc_4879_; 
v_reuseFailAlloc_4879_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4879_, 0, v_a_4873_);
v___x_4878_ = v_reuseFailAlloc_4879_;
goto v_reusejp_4877_;
}
v_reusejp_4877_:
{
v___y_4850_ = v___y_4870_;
v___y_4851_ = v___y_4871_;
v_a_4852_ = v___x_4878_;
goto v___jp_4849_;
}
}
}
else
{
lean_object* v_a_4881_; 
v_a_4881_ = lean_ctor_get(v___y_4872_, 0);
lean_inc(v_a_4881_);
lean_dec_ref_known(v___y_4872_, 1);
v___y_4865_ = v___y_4870_;
v___y_4866_ = v___y_4871_;
v_a_4867_ = v_a_4881_;
goto v___jp_4864_;
}
}
v___jp_4882_:
{
lean_object* v___x_4887_; lean_object* v___x_4888_; 
v___x_4887_ = lean_box(0);
lean_inc(v_a_4447_);
lean_inc_ref(v_a_4446_);
v___x_4888_ = lean_apply_5(v___y_4886_, v___x_4887_, v___y_4884_, v_a_4446_, v_a_4447_, lean_box(0));
v___y_4870_ = v___y_4883_;
v___y_4871_ = v___y_4885_;
v___y_4872_ = v___x_4888_;
goto v___jp_4869_;
}
v___jp_4889_:
{
lean_object* v___x_4894_; lean_object* v___x_4895_; 
v___x_4894_ = lean_box(0);
lean_inc(v_a_4447_);
lean_inc_ref(v_a_4446_);
v___x_4895_ = lean_apply_5(v___y_4892_, v___x_4894_, v___y_4891_, v_a_4446_, v_a_4447_, lean_box(0));
v___y_4870_ = v___y_4890_;
v___y_4871_ = v___y_4893_;
v___y_4872_ = v___x_4895_;
goto v___jp_4869_;
}
v___jp_4896_:
{
lean_object* v___x_4900_; double v___x_4901_; double v___x_4902_; lean_object* v___x_4903_; lean_object* v___x_4904_; lean_object* v___x_4905_; lean_object* v___x_4906_; lean_object* v___x_4907_; 
v___x_4900_ = lean_io_get_num_heartbeats();
v___x_4901_ = lean_float_of_nat(v___y_4898_);
lean_dec(v___y_4898_);
v___x_4902_ = lean_float_of_nat(v___x_4900_);
lean_dec(v___x_4900_);
v___x_4903_ = lean_box_float(v___x_4901_);
v___x_4904_ = lean_box_float(v___x_4902_);
v___x_4905_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4905_, 0, v___x_4903_);
lean_ctor_set(v___x_4905_, 1, v___x_4904_);
v___x_4906_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4906_, 0, v_a_4899_);
lean_ctor_set(v___x_4906_, 1, v___x_4905_);
v___x_4907_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2(v_cls_4621_, v_hasTrace_4478_, v___x_4846_, v_options_4476_, v___x_4848_, v___y_4897_, v___f_4845_, v___x_4906_, v_a_4446_, v_a_4447_);
return v___x_4907_;
}
v___jp_4908_:
{
lean_object* v___x_4912_; 
v___x_4912_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4912_, 0, v_a_4911_);
v___y_4897_ = v___y_4909_;
v___y_4898_ = v___y_4910_;
v_a_4899_ = v___x_4912_;
goto v___jp_4896_;
}
v___jp_4913_:
{
if (lean_ptr_tag(v___y_4916_) == 0)
{
lean_object* v_a_4917_; lean_object* v___x_4919_; uint8_t v_isShared_4920_; uint8_t v_isSharedCheck_4924_; 
v_a_4917_ = lean_ctor_get(v___y_4916_, 0);
v_isSharedCheck_4924_ = !lean_is_exclusive(v___y_4916_);
if (v_isSharedCheck_4924_ == 0)
{
v___x_4919_ = v___y_4916_;
v_isShared_4920_ = v_isSharedCheck_4924_;
goto v_resetjp_4918_;
}
else
{
lean_inc(v_a_4917_);
lean_dec(v___y_4916_);
v___x_4919_ = lean_box(0);
v_isShared_4920_ = v_isSharedCheck_4924_;
goto v_resetjp_4918_;
}
v_resetjp_4918_:
{
lean_object* v___x_4922_; 
if (v_isShared_4920_ == 0)
{
lean_ctor_set_tag(v___x_4919_, 1);
v___x_4922_ = v___x_4919_;
goto v_reusejp_4921_;
}
else
{
lean_object* v_reuseFailAlloc_4923_; 
v_reuseFailAlloc_4923_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4923_, 0, v_a_4917_);
v___x_4922_ = v_reuseFailAlloc_4923_;
goto v_reusejp_4921_;
}
v_reusejp_4921_:
{
v___y_4897_ = v___y_4914_;
v___y_4898_ = v___y_4915_;
v_a_4899_ = v___x_4922_;
goto v___jp_4896_;
}
}
}
else
{
lean_object* v_a_4925_; 
v_a_4925_ = lean_ctor_get(v___y_4916_, 0);
lean_inc(v_a_4925_);
lean_dec_ref_known(v___y_4916_, 1);
v___y_4909_ = v___y_4914_;
v___y_4910_ = v___y_4915_;
v_a_4911_ = v_a_4925_;
goto v___jp_4908_;
}
}
v___jp_4926_:
{
lean_object* v___x_4931_; lean_object* v___x_4932_; 
v___x_4931_ = lean_box(0);
lean_inc(v_a_4447_);
lean_inc_ref(v_a_4446_);
v___x_4932_ = lean_apply_5(v___y_4927_, v___x_4931_, v___y_4929_, v_a_4446_, v_a_4447_, lean_box(0));
v___y_4914_ = v___y_4928_;
v___y_4915_ = v___y_4930_;
v___y_4916_ = v___x_4932_;
goto v___jp_4913_;
}
v___jp_4933_:
{
lean_object* v___x_4938_; lean_object* v___x_4939_; 
v___x_4938_ = lean_box(0);
lean_inc(v_a_4447_);
lean_inc_ref(v_a_4446_);
v___x_4939_ = lean_apply_5(v___y_4934_, v___x_4938_, v___y_4936_, v_a_4446_, v_a_4447_, lean_box(0));
v___y_4914_ = v___y_4935_;
v___y_4915_ = v___y_4937_;
v___y_4916_ = v___x_4939_;
goto v___jp_4913_;
}
v___jp_4940_:
{
lean_object* v___x_4941_; lean_object* v_a_4942_; lean_object* v___x_4944_; uint8_t v_isShared_4945_; uint8_t v_isSharedCheck_5123_; 
v___x_4941_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg(v_a_4447_);
v_a_4942_ = lean_ctor_get(v___x_4941_, 0);
v_isSharedCheck_5123_ = !lean_is_exclusive(v___x_4941_);
if (v_isSharedCheck_5123_ == 0)
{
v___x_4944_ = v___x_4941_;
v_isShared_4945_ = v_isSharedCheck_5123_;
goto v_resetjp_4943_;
}
else
{
lean_inc(v_a_4942_);
lean_dec(v___x_4941_);
v___x_4944_ = lean_box(0);
v_isShared_4945_ = v_isSharedCheck_5123_;
goto v_resetjp_4943_;
}
v_resetjp_4943_:
{
lean_object* v___x_4946_; uint8_t v___x_4947_; 
v___x_4946_ = l_Lean_trace_profiler_useHeartbeats;
v___x_4947_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v_options_4476_, v___x_4946_);
if (v___x_4947_ == 0)
{
lean_object* v___x_4948_; lean_object* v___x_4949_; lean_object* v_env_4950_; lean_object* v_nextMacroScope_4951_; lean_object* v_ngen_4952_; lean_object* v_auxDeclNGen_4953_; lean_object* v_traceState_4954_; lean_object* v_recordedDeps_4955_; lean_object* v_messages_4956_; lean_object* v_infoState_4957_; lean_object* v_snapshotTasks_4958_; lean_object* v___x_4960_; uint8_t v_isShared_4961_; uint8_t v_isSharedCheck_5034_; 
v___x_4948_ = lean_io_mono_nanos_now();
v___x_4949_ = lean_st_ref_take(v_a_4447_);
v_env_4950_ = lean_ctor_get(v___x_4949_, 0);
v_nextMacroScope_4951_ = lean_ctor_get(v___x_4949_, 1);
v_ngen_4952_ = lean_ctor_get(v___x_4949_, 2);
v_auxDeclNGen_4953_ = lean_ctor_get(v___x_4949_, 3);
v_traceState_4954_ = lean_ctor_get(v___x_4949_, 4);
v_recordedDeps_4955_ = lean_ctor_get(v___x_4949_, 6);
v_messages_4956_ = lean_ctor_get(v___x_4949_, 7);
v_infoState_4957_ = lean_ctor_get(v___x_4949_, 8);
v_snapshotTasks_4958_ = lean_ctor_get(v___x_4949_, 9);
v_isSharedCheck_5034_ = !lean_is_exclusive(v___x_4949_);
if (v_isSharedCheck_5034_ == 0)
{
lean_object* v_unused_5035_; 
v_unused_5035_ = lean_ctor_get(v___x_4949_, 5);
lean_dec(v_unused_5035_);
v___x_4960_ = v___x_4949_;
v_isShared_4961_ = v_isSharedCheck_5034_;
goto v_resetjp_4959_;
}
else
{
lean_inc(v_snapshotTasks_4958_);
lean_inc(v_infoState_4957_);
lean_inc(v_messages_4956_);
lean_inc(v_recordedDeps_4955_);
lean_inc(v_traceState_4954_);
lean_inc(v_auxDeclNGen_4953_);
lean_inc(v_ngen_4952_);
lean_inc(v_nextMacroScope_4951_);
lean_inc(v_env_4950_);
lean_dec(v___x_4949_);
v___x_4960_ = lean_box(0);
v_isShared_4961_ = v_isSharedCheck_5034_;
goto v_resetjp_4959_;
}
v_resetjp_4959_:
{
lean_object* v___x_4962_; lean_object* v___x_4963_; lean_object* v___x_4964_; lean_object* v___x_4966_; 
lean_inc(v_decl_4444_);
v___x_4962_ = l_Lean_Declaration_getNames(v_decl_4444_);
v___x_4963_ = l_List_foldl___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__1(v_env_4950_, v___x_4962_);
v___x_4964_ = lean_obj_once(&l_Lean_snapshotEnvLinterOptions___closed__2, &l_Lean_snapshotEnvLinterOptions___closed__2_once, _init_l_Lean_snapshotEnvLinterOptions___closed__2);
if (v_isShared_4961_ == 0)
{
lean_ctor_set(v___x_4960_, 5, v___x_4964_);
lean_ctor_set(v___x_4960_, 0, v___x_4963_);
v___x_4966_ = v___x_4960_;
goto v_reusejp_4965_;
}
else
{
lean_object* v_reuseFailAlloc_5033_; 
v_reuseFailAlloc_5033_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_5033_, 0, v___x_4963_);
lean_ctor_set(v_reuseFailAlloc_5033_, 1, v_nextMacroScope_4951_);
lean_ctor_set(v_reuseFailAlloc_5033_, 2, v_ngen_4952_);
lean_ctor_set(v_reuseFailAlloc_5033_, 3, v_auxDeclNGen_4953_);
lean_ctor_set(v_reuseFailAlloc_5033_, 4, v_traceState_4954_);
lean_ctor_set(v_reuseFailAlloc_5033_, 5, v___x_4964_);
lean_ctor_set(v_reuseFailAlloc_5033_, 6, v_recordedDeps_4955_);
lean_ctor_set(v_reuseFailAlloc_5033_, 7, v_messages_4956_);
lean_ctor_set(v_reuseFailAlloc_5033_, 8, v_infoState_4957_);
lean_ctor_set(v_reuseFailAlloc_5033_, 9, v_snapshotTasks_4958_);
v___x_4966_ = v_reuseFailAlloc_5033_;
goto v_reusejp_4965_;
}
v_reusejp_4965_:
{
lean_object* v___x_4967_; lean_object* v___x_4968_; lean_object* v___x_4969_; lean_object* v___x_4970_; lean_object* v___f_4971_; 
v___x_4967_ = lean_st_ref_put(v_a_4447_, v___x_4966_);
v___x_4968_ = lean_box(0);
v___x_4969_ = lean_box(v_hasTrace_4478_);
v___x_4970_ = lean_box(v___x_4947_);
lean_inc(v_decl_4444_);
v___f_4971_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___boxed), 11, 6);
lean_closure_set(v___f_4971_, 0, v_decl_4444_);
lean_closure_set(v___f_4971_, 1, v___x_4969_);
lean_closure_set(v___f_4971_, 2, v___x_4970_);
lean_closure_set(v___f_4971_, 3, v_cls_4621_);
lean_closure_set(v___f_4971_, 4, v___x_4964_);
lean_closure_set(v___f_4971_, 5, v___x_4968_);
switch(lean_obj_tag(v_decl_4444_))
{
case 2:
{
lean_object* v_val_4972_; lean_object* v___f_4973_; lean_object* v___x_4974_; 
lean_del_object(v___x_4944_);
v_val_4972_ = lean_ctor_get(v_decl_4444_, 0);
lean_inc_ref_n(v_val_4972_, 2);
lean_dec_ref_known(v_decl_4444_, 1);
v___f_4973_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__6___boxed), 7, 2);
lean_closure_set(v___f_4973_, 0, v_val_4972_);
lean_closure_set(v___f_4973_, 1, v___f_4971_);
v___x_4974_ = lean_st_ref_get(v_a_4447_);
if (v_forceExpose_4445_ == 0)
{
lean_object* v_env_4975_; lean_object* v___x_4976_; uint8_t v_isModule_4977_; 
v_env_4975_ = lean_ctor_get(v___x_4974_, 0);
lean_inc_ref(v_env_4975_);
lean_dec(v___x_4974_);
v___x_4976_ = l_Lean_Environment_header(v_env_4975_);
lean_dec_ref(v_env_4975_);
v_isModule_4977_ = lean_ctor_get_uint8(v___x_4976_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_4976_);
if (v_isModule_4977_ == 0)
{
lean_dec_ref(v_val_4972_);
v___y_4883_ = v___x_4948_;
v___y_4884_ = v___x_4968_;
v___y_4885_ = v_a_4942_;
v___y_4886_ = v___f_4973_;
goto v___jp_4882_;
}
else
{
if (v___x_4848_ == 0)
{
lean_object* v___x_4978_; lean_object* v___x_4979_; 
v___x_4978_ = lean_box(0);
v___x_4979_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__7(v_val_4972_, v___x_4947_, v___f_4973_, v___x_4978_, v_a_4446_, v_a_4447_);
lean_dec_ref(v_val_4972_);
v___y_4870_ = v___x_4948_;
v___y_4871_ = v_a_4942_;
v___y_4872_ = v___x_4979_;
goto v___jp_4869_;
}
else
{
lean_object* v_toConstantVal_4980_; lean_object* v_name_4981_; lean_object* v___x_4982_; lean_object* v___x_4983_; lean_object* v___x_4984_; lean_object* v___x_4985_; lean_object* v___x_4986_; lean_object* v___x_4987_; 
v_toConstantVal_4980_ = lean_ctor_get(v_val_4972_, 0);
v_name_4981_ = lean_ctor_get(v_toConstantVal_4980_, 0);
v___x_4982_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__2, &l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__2_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__2);
lean_inc(v_name_4981_);
v___x_4983_ = l_Lean_MessageData_ofName(v_name_4981_);
v___x_4984_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4984_, 0, v___x_4982_);
lean_ctor_set(v___x_4984_, 1, v___x_4983_);
v___x_4985_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3);
v___x_4986_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4986_, 0, v___x_4984_);
lean_ctor_set(v___x_4986_, 1, v___x_4985_);
v___x_4987_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4621_, v___x_4986_, v_a_4446_, v_a_4447_);
if (lean_ptr_tag(v___x_4987_) == 0)
{
lean_object* v_a_4988_; lean_object* v___x_4989_; 
v_a_4988_ = lean_ctor_get(v___x_4987_, 0);
lean_inc(v_a_4988_);
lean_dec_ref_known(v___x_4987_, 1);
v___x_4989_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__7(v_val_4972_, v___x_4947_, v___f_4973_, v_a_4988_, v_a_4446_, v_a_4447_);
lean_dec_ref(v_val_4972_);
v___y_4870_ = v___x_4948_;
v___y_4871_ = v_a_4942_;
v___y_4872_ = v___x_4989_;
goto v___jp_4869_;
}
else
{
lean_object* v_a_4990_; 
lean_dec_ref(v___f_4973_);
lean_dec_ref(v_val_4972_);
v_a_4990_ = lean_ctor_get(v___x_4987_, 0);
lean_inc(v_a_4990_);
lean_dec_ref_known(v___x_4987_, 1);
v___y_4865_ = v___x_4948_;
v___y_4866_ = v_a_4942_;
v_a_4867_ = v_a_4990_;
goto v___jp_4864_;
}
}
}
}
else
{
lean_dec(v___x_4974_);
lean_dec_ref(v_val_4972_);
v___y_4883_ = v___x_4948_;
v___y_4884_ = v___x_4968_;
v___y_4885_ = v_a_4942_;
v___y_4886_ = v___f_4973_;
goto v___jp_4882_;
}
}
case 1:
{
lean_object* v_val_4991_; lean_object* v___x_4992_; 
lean_del_object(v___x_4944_);
v_val_4991_ = lean_ctor_get(v_decl_4444_, 0);
lean_inc_ref(v_val_4991_);
lean_dec_ref_known(v_decl_4444_, 1);
v___x_4992_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5(v___f_4971_, v___x_4947_, v_forceExpose_4445_, v___x_4968_, v_cls_4621_, v_val_4991_, v_a_4446_, v_a_4447_);
v___y_4870_ = v___x_4948_;
v___y_4871_ = v_a_4942_;
v___y_4872_ = v___x_4992_;
goto v___jp_4869_;
}
case 5:
{
lean_object* v_defns_4993_; 
lean_del_object(v___x_4944_);
v_defns_4993_ = lean_ctor_get(v_decl_4444_, 0);
if (lean_obj_tag(v_defns_4993_) == 1)
{
lean_object* v_tail_4994_; 
v_tail_4994_ = lean_ctor_get(v_defns_4993_, 1);
if (lean_obj_tag(v_tail_4994_) == 0)
{
lean_object* v_head_4995_; lean_object* v___x_4996_; 
lean_inc_ref(v_defns_4993_);
lean_dec_ref_known(v_decl_4444_, 1);
v_head_4995_ = lean_ctor_get(v_defns_4993_, 0);
lean_inc(v_head_4995_);
lean_dec_ref_known(v_defns_4993_, 2);
v___x_4996_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5(v___f_4971_, v___x_4947_, v_forceExpose_4445_, v___x_4968_, v_cls_4621_, v_head_4995_, v_a_4446_, v_a_4447_);
v___y_4870_ = v___x_4948_;
v___y_4871_ = v_a_4942_;
v___y_4872_ = v___x_4996_;
goto v___jp_4869_;
}
else
{
lean_object* v___x_4997_; 
lean_dec_ref(v___f_4971_);
lean_inc_ref(v_decl_4444_);
v___x_4997_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4(v_decl_4444_, v_cls_4621_, v_decl_4444_, v_a_4446_, v_a_4447_);
lean_dec_ref_known(v_decl_4444_, 1);
v___y_4870_ = v___x_4948_;
v___y_4871_ = v_a_4942_;
v___y_4872_ = v___x_4997_;
goto v___jp_4869_;
}
}
else
{
lean_object* v___x_4998_; 
lean_dec_ref(v___f_4971_);
lean_inc_ref(v_decl_4444_);
v___x_4998_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4(v_decl_4444_, v_cls_4621_, v_decl_4444_, v_a_4446_, v_a_4447_);
lean_dec_ref_known(v_decl_4444_, 1);
v___y_4870_ = v___x_4948_;
v___y_4871_ = v_a_4942_;
v___y_4872_ = v___x_4998_;
goto v___jp_4869_;
}
}
case 3:
{
lean_object* v_val_4999_; lean_object* v___f_5000_; lean_object* v___x_5001_; lean_object* v_env_5002_; lean_object* v___x_5003_; 
lean_del_object(v___x_4944_);
v_val_4999_ = lean_ctor_get(v_decl_4444_, 0);
lean_inc_ref_n(v_val_4999_, 2);
lean_dec_ref_known(v_decl_4444_, 1);
v___f_5000_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__8___boxed), 7, 2);
lean_closure_set(v___f_5000_, 0, v_val_4999_);
lean_closure_set(v___f_5000_, 1, v___f_4971_);
v___x_5001_ = lean_st_ref_get(v_a_4447_);
v_env_5002_ = lean_ctor_get(v___x_5001_, 0);
lean_inc_ref(v_env_5002_);
lean_dec(v___x_5001_);
v___x_5003_ = lean_st_ref_get(v_a_4447_);
if (v_forceExpose_4445_ == 0)
{
lean_object* v_env_5004_; lean_object* v___x_5005_; uint8_t v_isModule_5006_; 
v_env_5004_ = lean_ctor_get(v___x_5003_, 0);
lean_inc_ref(v_env_5004_);
lean_dec(v___x_5003_);
v___x_5005_ = l_Lean_Environment_header(v_env_5002_);
lean_dec_ref(v_env_5002_);
v_isModule_5006_ = lean_ctor_get_uint8(v___x_5005_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_5005_);
if (v_isModule_5006_ == 0)
{
lean_dec_ref(v_env_5004_);
lean_dec_ref(v_val_4999_);
v___y_4890_ = v___x_4948_;
v___y_4891_ = v___x_4968_;
v___y_4892_ = v___f_5000_;
v___y_4893_ = v_a_4942_;
goto v___jp_4889_;
}
else
{
uint8_t v_isExporting_5007_; 
v_isExporting_5007_ = lean_ctor_get_uint8(v_env_5004_, sizeof(void*)*13);
lean_dec_ref(v_env_5004_);
if (v_isExporting_5007_ == 0)
{
if (v___x_4848_ == 0)
{
lean_object* v___x_5008_; lean_object* v___x_5009_; 
v___x_5008_ = lean_box(0);
v___x_5009_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__10(v_val_4999_, v___f_5000_, v___x_5008_, v_a_4446_, v_a_4447_);
lean_dec_ref(v_val_4999_);
v___y_4870_ = v___x_4948_;
v___y_4871_ = v_a_4942_;
v___y_4872_ = v___x_5009_;
goto v___jp_4869_;
}
else
{
lean_object* v_toConstantVal_5010_; lean_object* v_name_5011_; lean_object* v___x_5012_; lean_object* v___x_5013_; lean_object* v___x_5014_; lean_object* v___x_5015_; lean_object* v___x_5016_; lean_object* v___x_5017_; 
v_toConstantVal_5010_ = lean_ctor_get(v_val_4999_, 0);
v_name_5011_ = lean_ctor_get(v_toConstantVal_5010_, 0);
v___x_5012_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__4, &l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__4_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__4);
lean_inc(v_name_5011_);
v___x_5013_ = l_Lean_MessageData_ofName(v_name_5011_);
v___x_5014_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5014_, 0, v___x_5012_);
lean_ctor_set(v___x_5014_, 1, v___x_5013_);
v___x_5015_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3);
v___x_5016_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5016_, 0, v___x_5014_);
lean_ctor_set(v___x_5016_, 1, v___x_5015_);
v___x_5017_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4621_, v___x_5016_, v_a_4446_, v_a_4447_);
if (lean_ptr_tag(v___x_5017_) == 0)
{
lean_object* v_a_5018_; lean_object* v___x_5019_; 
v_a_5018_ = lean_ctor_get(v___x_5017_, 0);
lean_inc(v_a_5018_);
lean_dec_ref_known(v___x_5017_, 1);
v___x_5019_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__10(v_val_4999_, v___f_5000_, v_a_5018_, v_a_4446_, v_a_4447_);
lean_dec_ref(v_val_4999_);
v___y_4870_ = v___x_4948_;
v___y_4871_ = v_a_4942_;
v___y_4872_ = v___x_5019_;
goto v___jp_4869_;
}
else
{
lean_object* v_a_5020_; 
lean_dec_ref(v___f_5000_);
lean_dec_ref(v_val_4999_);
v_a_5020_ = lean_ctor_get(v___x_5017_, 0);
lean_inc(v_a_5020_);
lean_dec_ref_known(v___x_5017_, 1);
v___y_4865_ = v___x_4948_;
v___y_4866_ = v_a_4942_;
v_a_4867_ = v_a_5020_;
goto v___jp_4864_;
}
}
}
else
{
lean_dec_ref(v_val_4999_);
v___y_4890_ = v___x_4948_;
v___y_4891_ = v___x_4968_;
v___y_4892_ = v___f_5000_;
v___y_4893_ = v_a_4942_;
goto v___jp_4889_;
}
}
}
else
{
lean_dec(v___x_5003_);
lean_dec_ref(v_env_5002_);
lean_dec_ref(v_val_4999_);
v___y_4890_ = v___x_4948_;
v___y_4891_ = v___x_4968_;
v___y_4892_ = v___f_5000_;
v___y_4893_ = v_a_4942_;
goto v___jp_4889_;
}
}
case 0:
{
lean_object* v_val_5021_; lean_object* v_toConstantVal_5022_; lean_object* v_name_5023_; lean_object* v___x_5025_; 
lean_dec_ref(v___f_4971_);
v_val_5021_ = lean_ctor_get(v_decl_4444_, 0);
v_toConstantVal_5022_ = lean_ctor_get(v_val_5021_, 0);
v_name_5023_ = lean_ctor_get(v_toConstantVal_5022_, 0);
lean_inc_ref(v_val_5021_);
if (v_isShared_4945_ == 0)
{
lean_ctor_set(v___x_4944_, 0, v_val_5021_);
v___x_5025_ = v___x_4944_;
goto v_reusejp_5024_;
}
else
{
lean_object* v_reuseFailAlloc_5031_; 
v_reuseFailAlloc_5031_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5031_, 0, v_val_5021_);
v___x_5025_ = v_reuseFailAlloc_5031_;
goto v_reusejp_5024_;
}
v_reusejp_5024_:
{
uint8_t v___x_5026_; lean_object* v___x_5027_; lean_object* v___x_5028_; lean_object* v___x_5029_; lean_object* v___x_5030_; 
v___x_5026_ = 2;
v___x_5027_ = lean_box(v___x_5026_);
v___x_5028_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5028_, 0, v___x_5025_);
lean_ctor_set(v___x_5028_, 1, v___x_5027_);
lean_inc(v_name_5023_);
v___x_5029_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5029_, 0, v_name_5023_);
lean_ctor_set(v___x_5029_, 1, v___x_5028_);
v___x_5030_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9(v_decl_4444_, v_hasTrace_4478_, v___x_4947_, v_cls_4621_, v___x_4964_, v___x_4968_, v___x_5029_, v___x_4968_, v_a_4446_, v_a_4447_);
v___y_4870_ = v___x_4948_;
v___y_4871_ = v_a_4942_;
v___y_4872_ = v___x_5030_;
goto v___jp_4869_;
}
}
default: 
{
lean_object* v___x_5032_; 
lean_dec_ref(v___f_4971_);
lean_del_object(v___x_4944_);
lean_inc(v_decl_4444_);
v___x_5032_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4(v_decl_4444_, v_cls_4621_, v_decl_4444_, v_a_4446_, v_a_4447_);
lean_dec(v_decl_4444_);
v___y_4870_ = v___x_4948_;
v___y_4871_ = v_a_4942_;
v___y_4872_ = v___x_5032_;
goto v___jp_4869_;
}
}
}
}
}
else
{
lean_object* v___x_5036_; lean_object* v___x_5037_; lean_object* v_env_5038_; lean_object* v_nextMacroScope_5039_; lean_object* v_ngen_5040_; lean_object* v_auxDeclNGen_5041_; lean_object* v_traceState_5042_; lean_object* v_recordedDeps_5043_; lean_object* v_messages_5044_; lean_object* v_infoState_5045_; lean_object* v_snapshotTasks_5046_; lean_object* v___x_5048_; uint8_t v_isShared_5049_; uint8_t v_isSharedCheck_5121_; 
v___x_5036_ = lean_io_get_num_heartbeats();
v___x_5037_ = lean_st_ref_take(v_a_4447_);
v_env_5038_ = lean_ctor_get(v___x_5037_, 0);
v_nextMacroScope_5039_ = lean_ctor_get(v___x_5037_, 1);
v_ngen_5040_ = lean_ctor_get(v___x_5037_, 2);
v_auxDeclNGen_5041_ = lean_ctor_get(v___x_5037_, 3);
v_traceState_5042_ = lean_ctor_get(v___x_5037_, 4);
v_recordedDeps_5043_ = lean_ctor_get(v___x_5037_, 6);
v_messages_5044_ = lean_ctor_get(v___x_5037_, 7);
v_infoState_5045_ = lean_ctor_get(v___x_5037_, 8);
v_snapshotTasks_5046_ = lean_ctor_get(v___x_5037_, 9);
v_isSharedCheck_5121_ = !lean_is_exclusive(v___x_5037_);
if (v_isSharedCheck_5121_ == 0)
{
lean_object* v_unused_5122_; 
v_unused_5122_ = lean_ctor_get(v___x_5037_, 5);
lean_dec(v_unused_5122_);
v___x_5048_ = v___x_5037_;
v_isShared_5049_ = v_isSharedCheck_5121_;
goto v_resetjp_5047_;
}
else
{
lean_inc(v_snapshotTasks_5046_);
lean_inc(v_infoState_5045_);
lean_inc(v_messages_5044_);
lean_inc(v_recordedDeps_5043_);
lean_inc(v_traceState_5042_);
lean_inc(v_auxDeclNGen_5041_);
lean_inc(v_ngen_5040_);
lean_inc(v_nextMacroScope_5039_);
lean_inc(v_env_5038_);
lean_dec(v___x_5037_);
v___x_5048_ = lean_box(0);
v_isShared_5049_ = v_isSharedCheck_5121_;
goto v_resetjp_5047_;
}
v_resetjp_5047_:
{
lean_object* v___x_5050_; lean_object* v___x_5051_; lean_object* v___x_5052_; lean_object* v___x_5054_; 
lean_inc(v_decl_4444_);
v___x_5050_ = l_Lean_Declaration_getNames(v_decl_4444_);
v___x_5051_ = l_List_foldl___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__1(v_env_5038_, v___x_5050_);
v___x_5052_ = lean_obj_once(&l_Lean_snapshotEnvLinterOptions___closed__2, &l_Lean_snapshotEnvLinterOptions___closed__2_once, _init_l_Lean_snapshotEnvLinterOptions___closed__2);
if (v_isShared_5049_ == 0)
{
lean_ctor_set(v___x_5048_, 5, v___x_5052_);
lean_ctor_set(v___x_5048_, 0, v___x_5051_);
v___x_5054_ = v___x_5048_;
goto v_reusejp_5053_;
}
else
{
lean_object* v_reuseFailAlloc_5120_; 
v_reuseFailAlloc_5120_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_5120_, 0, v___x_5051_);
lean_ctor_set(v_reuseFailAlloc_5120_, 1, v_nextMacroScope_5039_);
lean_ctor_set(v_reuseFailAlloc_5120_, 2, v_ngen_5040_);
lean_ctor_set(v_reuseFailAlloc_5120_, 3, v_auxDeclNGen_5041_);
lean_ctor_set(v_reuseFailAlloc_5120_, 4, v_traceState_5042_);
lean_ctor_set(v_reuseFailAlloc_5120_, 5, v___x_5052_);
lean_ctor_set(v_reuseFailAlloc_5120_, 6, v_recordedDeps_5043_);
lean_ctor_set(v_reuseFailAlloc_5120_, 7, v_messages_5044_);
lean_ctor_set(v_reuseFailAlloc_5120_, 8, v_infoState_5045_);
lean_ctor_set(v_reuseFailAlloc_5120_, 9, v_snapshotTasks_5046_);
v___x_5054_ = v_reuseFailAlloc_5120_;
goto v_reusejp_5053_;
}
v_reusejp_5053_:
{
lean_object* v___x_5055_; lean_object* v___x_5056_; lean_object* v___x_5057_; lean_object* v___f_5058_; 
v___x_5055_ = lean_st_ref_put(v_a_4447_, v___x_5054_);
v___x_5056_ = lean_box(0);
v___x_5057_ = lean_box(v___x_4947_);
lean_inc(v_decl_4444_);
v___f_5058_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__14___boxed), 10, 5);
lean_closure_set(v___f_5058_, 0, v_decl_4444_);
lean_closure_set(v___f_5058_, 1, v___x_5057_);
lean_closure_set(v___f_5058_, 2, v_cls_4621_);
lean_closure_set(v___f_5058_, 3, v___x_5052_);
lean_closure_set(v___f_5058_, 4, v___x_5056_);
switch(lean_obj_tag(v_decl_4444_))
{
case 2:
{
lean_object* v_val_5059_; lean_object* v___f_5060_; lean_object* v___x_5061_; 
lean_del_object(v___x_4944_);
v_val_5059_ = lean_ctor_get(v_decl_4444_, 0);
lean_inc_ref_n(v_val_5059_, 2);
lean_dec_ref_known(v_decl_4444_, 1);
v___f_5060_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__6___boxed), 7, 2);
lean_closure_set(v___f_5060_, 0, v_val_5059_);
lean_closure_set(v___f_5060_, 1, v___f_5058_);
v___x_5061_ = lean_st_ref_get(v_a_4447_);
if (v_forceExpose_4445_ == 0)
{
lean_object* v_env_5062_; lean_object* v___x_5063_; uint8_t v_isModule_5064_; 
v_env_5062_ = lean_ctor_get(v___x_5061_, 0);
lean_inc_ref(v_env_5062_);
lean_dec(v___x_5061_);
v___x_5063_ = l_Lean_Environment_header(v_env_5062_);
lean_dec_ref(v_env_5062_);
v_isModule_5064_ = lean_ctor_get_uint8(v___x_5063_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_5063_);
if (v_isModule_5064_ == 0)
{
lean_dec_ref(v_val_5059_);
v___y_4934_ = v___f_5060_;
v___y_4935_ = v_a_4942_;
v___y_4936_ = v___x_5056_;
v___y_4937_ = v___x_5036_;
goto v___jp_4933_;
}
else
{
if (v___x_4848_ == 0)
{
lean_object* v___x_5065_; lean_object* v___x_5066_; 
v___x_5065_ = lean_box(0);
v___x_5066_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__13(v_val_5059_, v___f_5060_, v___x_5065_, v_a_4446_, v_a_4447_);
lean_dec_ref(v_val_5059_);
v___y_4914_ = v_a_4942_;
v___y_4915_ = v___x_5036_;
v___y_4916_ = v___x_5066_;
goto v___jp_4913_;
}
else
{
lean_object* v_toConstantVal_5067_; lean_object* v_name_5068_; lean_object* v___x_5069_; lean_object* v___x_5070_; lean_object* v___x_5071_; lean_object* v___x_5072_; lean_object* v___x_5073_; lean_object* v___x_5074_; 
v_toConstantVal_5067_ = lean_ctor_get(v_val_5059_, 0);
v_name_5068_ = lean_ctor_get(v_toConstantVal_5067_, 0);
v___x_5069_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__2, &l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__2_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__2);
lean_inc(v_name_5068_);
v___x_5070_ = l_Lean_MessageData_ofName(v_name_5068_);
v___x_5071_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5071_, 0, v___x_5069_);
lean_ctor_set(v___x_5071_, 1, v___x_5070_);
v___x_5072_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3);
v___x_5073_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5073_, 0, v___x_5071_);
lean_ctor_set(v___x_5073_, 1, v___x_5072_);
v___x_5074_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4621_, v___x_5073_, v_a_4446_, v_a_4447_);
if (lean_ptr_tag(v___x_5074_) == 0)
{
lean_object* v_a_5075_; lean_object* v___x_5076_; 
v_a_5075_ = lean_ctor_get(v___x_5074_, 0);
lean_inc(v_a_5075_);
lean_dec_ref_known(v___x_5074_, 1);
v___x_5076_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__13(v_val_5059_, v___f_5060_, v_a_5075_, v_a_4446_, v_a_4447_);
lean_dec_ref(v_val_5059_);
v___y_4914_ = v_a_4942_;
v___y_4915_ = v___x_5036_;
v___y_4916_ = v___x_5076_;
goto v___jp_4913_;
}
else
{
lean_object* v_a_5077_; 
lean_dec_ref(v___f_5060_);
lean_dec_ref(v_val_5059_);
v_a_5077_ = lean_ctor_get(v___x_5074_, 0);
lean_inc(v_a_5077_);
lean_dec_ref_known(v___x_5074_, 1);
v___y_4909_ = v_a_4942_;
v___y_4910_ = v___x_5036_;
v_a_4911_ = v_a_5077_;
goto v___jp_4908_;
}
}
}
}
else
{
lean_dec(v___x_5061_);
lean_dec_ref(v_val_5059_);
v___y_4934_ = v___f_5060_;
v___y_4935_ = v_a_4942_;
v___y_4936_ = v___x_5056_;
v___y_4937_ = v___x_5036_;
goto v___jp_4933_;
}
}
case 1:
{
lean_object* v_val_5078_; lean_object* v___x_5079_; 
lean_del_object(v___x_4944_);
v_val_5078_ = lean_ctor_get(v_decl_4444_, 0);
lean_inc_ref(v_val_5078_);
lean_dec_ref_known(v_decl_4444_, 1);
v___x_5079_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__11(v___f_5058_, v_forceExpose_4445_, v___x_5056_, v_cls_4621_, v_val_5078_, v_a_4446_, v_a_4447_);
v___y_4914_ = v_a_4942_;
v___y_4915_ = v___x_5036_;
v___y_4916_ = v___x_5079_;
goto v___jp_4913_;
}
case 5:
{
lean_object* v_defns_5080_; 
lean_del_object(v___x_4944_);
v_defns_5080_ = lean_ctor_get(v_decl_4444_, 0);
if (lean_obj_tag(v_defns_5080_) == 1)
{
lean_object* v_tail_5081_; 
v_tail_5081_ = lean_ctor_get(v_defns_5080_, 1);
if (lean_obj_tag(v_tail_5081_) == 0)
{
lean_object* v_head_5082_; lean_object* v___x_5083_; 
lean_inc_ref(v_defns_5080_);
lean_dec_ref_known(v_decl_4444_, 1);
v_head_5082_ = lean_ctor_get(v_defns_5080_, 0);
lean_inc(v_head_5082_);
lean_dec_ref_known(v_defns_5080_, 2);
v___x_5083_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__11(v___f_5058_, v_forceExpose_4445_, v___x_5056_, v_cls_4621_, v_head_5082_, v_a_4446_, v_a_4447_);
v___y_4914_ = v_a_4942_;
v___y_4915_ = v___x_5036_;
v___y_4916_ = v___x_5083_;
goto v___jp_4913_;
}
else
{
lean_object* v___x_5084_; 
lean_dec_ref(v___f_5058_);
lean_inc_ref(v_decl_4444_);
v___x_5084_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4(v_decl_4444_, v_cls_4621_, v_decl_4444_, v_a_4446_, v_a_4447_);
lean_dec_ref_known(v_decl_4444_, 1);
v___y_4914_ = v_a_4942_;
v___y_4915_ = v___x_5036_;
v___y_4916_ = v___x_5084_;
goto v___jp_4913_;
}
}
else
{
lean_object* v___x_5085_; 
lean_dec_ref(v___f_5058_);
lean_inc_ref(v_decl_4444_);
v___x_5085_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4(v_decl_4444_, v_cls_4621_, v_decl_4444_, v_a_4446_, v_a_4447_);
lean_dec_ref_known(v_decl_4444_, 1);
v___y_4914_ = v_a_4942_;
v___y_4915_ = v___x_5036_;
v___y_4916_ = v___x_5085_;
goto v___jp_4913_;
}
}
case 3:
{
lean_object* v_val_5086_; lean_object* v___f_5087_; lean_object* v___x_5088_; lean_object* v_env_5089_; lean_object* v___x_5090_; 
lean_del_object(v___x_4944_);
v_val_5086_ = lean_ctor_get(v_decl_4444_, 0);
lean_inc_ref_n(v_val_5086_, 2);
lean_dec_ref_known(v_decl_4444_, 1);
v___f_5087_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__8___boxed), 7, 2);
lean_closure_set(v___f_5087_, 0, v_val_5086_);
lean_closure_set(v___f_5087_, 1, v___f_5058_);
v___x_5088_ = lean_st_ref_get(v_a_4447_);
v_env_5089_ = lean_ctor_get(v___x_5088_, 0);
lean_inc_ref(v_env_5089_);
lean_dec(v___x_5088_);
v___x_5090_ = lean_st_ref_get(v_a_4447_);
if (v_forceExpose_4445_ == 0)
{
lean_object* v_env_5091_; lean_object* v___x_5092_; uint8_t v_isModule_5093_; 
v_env_5091_ = lean_ctor_get(v___x_5090_, 0);
lean_inc_ref(v_env_5091_);
lean_dec(v___x_5090_);
v___x_5092_ = l_Lean_Environment_header(v_env_5089_);
lean_dec_ref(v_env_5089_);
v_isModule_5093_ = lean_ctor_get_uint8(v___x_5092_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_5092_);
if (v_isModule_5093_ == 0)
{
lean_dec_ref(v_env_5091_);
lean_dec_ref(v_val_5086_);
v___y_4927_ = v___f_5087_;
v___y_4928_ = v_a_4942_;
v___y_4929_ = v___x_5056_;
v___y_4930_ = v___x_5036_;
goto v___jp_4926_;
}
else
{
uint8_t v_isExporting_5094_; 
v_isExporting_5094_ = lean_ctor_get_uint8(v_env_5091_, sizeof(void*)*13);
lean_dec_ref(v_env_5091_);
if (v_isExporting_5094_ == 0)
{
if (v___x_4848_ == 0)
{
lean_object* v___x_5095_; lean_object* v___x_5096_; 
v___x_5095_ = lean_box(0);
v___x_5096_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__10(v_val_5086_, v___f_5087_, v___x_5095_, v_a_4446_, v_a_4447_);
lean_dec_ref(v_val_5086_);
v___y_4914_ = v_a_4942_;
v___y_4915_ = v___x_5036_;
v___y_4916_ = v___x_5096_;
goto v___jp_4913_;
}
else
{
lean_object* v_toConstantVal_5097_; lean_object* v_name_5098_; lean_object* v___x_5099_; lean_object* v___x_5100_; lean_object* v___x_5101_; lean_object* v___x_5102_; lean_object* v___x_5103_; lean_object* v___x_5104_; 
v_toConstantVal_5097_ = lean_ctor_get(v_val_5086_, 0);
v_name_5098_ = lean_ctor_get(v_toConstantVal_5097_, 0);
v___x_5099_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__4, &l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__4_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__4);
lean_inc(v_name_5098_);
v___x_5100_ = l_Lean_MessageData_ofName(v_name_5098_);
v___x_5101_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5101_, 0, v___x_5099_);
lean_ctor_set(v___x_5101_, 1, v___x_5100_);
v___x_5102_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3);
v___x_5103_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5103_, 0, v___x_5101_);
lean_ctor_set(v___x_5103_, 1, v___x_5102_);
v___x_5104_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4621_, v___x_5103_, v_a_4446_, v_a_4447_);
if (lean_ptr_tag(v___x_5104_) == 0)
{
lean_object* v_a_5105_; lean_object* v___x_5106_; 
v_a_5105_ = lean_ctor_get(v___x_5104_, 0);
lean_inc(v_a_5105_);
lean_dec_ref_known(v___x_5104_, 1);
v___x_5106_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__10(v_val_5086_, v___f_5087_, v_a_5105_, v_a_4446_, v_a_4447_);
lean_dec_ref(v_val_5086_);
v___y_4914_ = v_a_4942_;
v___y_4915_ = v___x_5036_;
v___y_4916_ = v___x_5106_;
goto v___jp_4913_;
}
else
{
lean_object* v_a_5107_; 
lean_dec_ref(v___f_5087_);
lean_dec_ref(v_val_5086_);
v_a_5107_ = lean_ctor_get(v___x_5104_, 0);
lean_inc(v_a_5107_);
lean_dec_ref_known(v___x_5104_, 1);
v___y_4909_ = v_a_4942_;
v___y_4910_ = v___x_5036_;
v_a_4911_ = v_a_5107_;
goto v___jp_4908_;
}
}
}
else
{
lean_dec_ref(v_val_5086_);
v___y_4927_ = v___f_5087_;
v___y_4928_ = v_a_4942_;
v___y_4929_ = v___x_5056_;
v___y_4930_ = v___x_5036_;
goto v___jp_4926_;
}
}
}
else
{
lean_dec(v___x_5090_);
lean_dec_ref(v_env_5089_);
lean_dec_ref(v_val_5086_);
v___y_4927_ = v___f_5087_;
v___y_4928_ = v_a_4942_;
v___y_4929_ = v___x_5056_;
v___y_4930_ = v___x_5036_;
goto v___jp_4926_;
}
}
case 0:
{
lean_object* v_val_5108_; lean_object* v_toConstantVal_5109_; lean_object* v_name_5110_; lean_object* v___x_5112_; 
lean_dec_ref(v___f_5058_);
v_val_5108_ = lean_ctor_get(v_decl_4444_, 0);
v_toConstantVal_5109_ = lean_ctor_get(v_val_5108_, 0);
v_name_5110_ = lean_ctor_get(v_toConstantVal_5109_, 0);
lean_inc_ref(v_val_5108_);
if (v_isShared_4945_ == 0)
{
lean_ctor_set(v___x_4944_, 0, v_val_5108_);
v___x_5112_ = v___x_4944_;
goto v_reusejp_5111_;
}
else
{
lean_object* v_reuseFailAlloc_5118_; 
v_reuseFailAlloc_5118_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5118_, 0, v_val_5108_);
v___x_5112_ = v_reuseFailAlloc_5118_;
goto v_reusejp_5111_;
}
v_reusejp_5111_:
{
uint8_t v___x_5113_; lean_object* v___x_5114_; lean_object* v___x_5115_; lean_object* v___x_5116_; lean_object* v___x_5117_; 
v___x_5113_ = 2;
v___x_5114_ = lean_box(v___x_5113_);
v___x_5115_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5115_, 0, v___x_5112_);
lean_ctor_set(v___x_5115_, 1, v___x_5114_);
lean_inc(v_name_5110_);
v___x_5116_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5116_, 0, v_name_5110_);
lean_ctor_set(v___x_5116_, 1, v___x_5115_);
v___x_5117_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__14(v_decl_4444_, v___x_4947_, v_cls_4621_, v___x_5052_, v___x_5056_, v___x_5116_, v___x_5056_, v_a_4446_, v_a_4447_);
v___y_4914_ = v_a_4942_;
v___y_4915_ = v___x_5036_;
v___y_4916_ = v___x_5117_;
goto v___jp_4913_;
}
}
default: 
{
lean_object* v___x_5119_; 
lean_dec_ref(v___f_5058_);
lean_del_object(v___x_4944_);
lean_inc(v_decl_4444_);
v___x_5119_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4(v_decl_4444_, v_cls_4621_, v_decl_4444_, v_a_4446_, v_a_4447_);
lean_dec(v_decl_4444_);
v___y_4914_ = v_a_4942_;
v___y_4915_ = v___x_5036_;
v___y_4916_ = v___x_5119_;
goto v___jp_4913_;
}
}
}
}
}
}
}
}
v___jp_4449_:
{
lean_object* v___x_4453_; lean_object* v___x_4455_; uint8_t v_isShared_4456_; uint8_t v_isSharedCheck_4460_; 
v___x_4453_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_4450_, v___y_4451_);
v_isSharedCheck_4460_ = !lean_is_exclusive(v___x_4453_);
if (v_isSharedCheck_4460_ == 0)
{
lean_object* v_unused_4461_; 
v_unused_4461_ = lean_ctor_get(v___x_4453_, 0);
lean_dec(v_unused_4461_);
v___x_4455_ = v___x_4453_;
v_isShared_4456_ = v_isSharedCheck_4460_;
goto v_resetjp_4454_;
}
else
{
lean_dec(v___x_4453_);
v___x_4455_ = lean_box(0);
v_isShared_4456_ = v_isSharedCheck_4460_;
goto v_resetjp_4454_;
}
v_resetjp_4454_:
{
lean_object* v___x_4458_; 
if (v_isShared_4456_ == 0)
{
lean_ctor_set_tag(v___x_4455_, 1);
lean_ctor_set(v___x_4455_, 0, v_a_4452_);
v___x_4458_ = v___x_4455_;
goto v_reusejp_4457_;
}
else
{
lean_object* v_reuseFailAlloc_4459_; 
v_reuseFailAlloc_4459_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4459_, 0, v_a_4452_);
v___x_4458_ = v_reuseFailAlloc_4459_;
goto v_reusejp_4457_;
}
v_reusejp_4457_:
{
return v___x_4458_;
}
}
}
v___jp_4462_:
{
lean_object* v___x_4466_; lean_object* v___x_4468_; uint8_t v_isShared_4469_; uint8_t v_isSharedCheck_4473_; 
v___x_4466_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_4464_, v___y_4463_);
v_isSharedCheck_4473_ = !lean_is_exclusive(v___x_4466_);
if (v_isSharedCheck_4473_ == 0)
{
lean_object* v_unused_4474_; 
v_unused_4474_ = lean_ctor_get(v___x_4466_, 0);
lean_dec(v_unused_4474_);
v___x_4468_ = v___x_4466_;
v_isShared_4469_ = v_isSharedCheck_4473_;
goto v_resetjp_4467_;
}
else
{
lean_dec(v___x_4466_);
v___x_4468_ = lean_box(0);
v_isShared_4469_ = v_isSharedCheck_4473_;
goto v_resetjp_4467_;
}
v_resetjp_4467_:
{
lean_object* v___x_4471_; 
if (v_isShared_4469_ == 0)
{
lean_ctor_set_tag(v___x_4468_, 1);
lean_ctor_set(v___x_4468_, 0, v_a_4465_);
v___x_4471_ = v___x_4468_;
goto v_reusejp_4470_;
}
else
{
lean_object* v_reuseFailAlloc_4472_; 
v_reuseFailAlloc_4472_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4472_, 0, v_a_4465_);
v___x_4471_ = v_reuseFailAlloc_4472_;
goto v_reusejp_4470_;
}
v_reusejp_4470_:
{
return v___x_4471_;
}
}
}
v___jp_4479_:
{
lean_object* v___x_4492_; 
lean_inc_ref(v___y_4488_);
v___x_4492_ = l_Lean_Environment_AddConstAsyncResult_commitConst(v___y_4487_, v___y_4488_, v___y_4486_, v___y_4491_);
if (lean_ptr_tag(v___x_4492_) == 0)
{
lean_object* v___x_4493_; lean_object* v___x_4495_; uint8_t v_isShared_4496_; uint8_t v_isSharedCheck_4548_; 
lean_dec_ref_known(v___x_4492_, 1);
lean_dec(v___y_4482_);
lean_inc_ref(v___y_4489_);
v___x_4493_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_4489_, v___y_4490_);
v_isSharedCheck_4548_ = !lean_is_exclusive(v___x_4493_);
if (v_isSharedCheck_4548_ == 0)
{
lean_object* v_unused_4549_; 
v_unused_4549_ = lean_ctor_get(v___x_4493_, 0);
lean_dec(v_unused_4549_);
v___x_4495_ = v___x_4493_;
v_isShared_4496_ = v_isSharedCheck_4548_;
goto v_resetjp_4494_;
}
else
{
lean_dec(v___x_4493_);
v___x_4495_ = lean_box(0);
v_isShared_4496_ = v_isSharedCheck_4548_;
goto v_resetjp_4494_;
}
v_resetjp_4494_:
{
lean_object* v___x_4497_; lean_object* v___x_4498_; uint8_t v___x_4499_; 
v___x_4497_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_4481_);
v___x_4498_ = l_Lean_Elab_async;
v___x_4499_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v___x_4497_, v___x_4498_);
lean_dec_ref(v___x_4497_);
if (v___x_4499_ == 0)
{
lean_object* v___x_4500_; lean_object* v_r_4501_; 
lean_del_object(v___x_4495_);
lean_dec_ref(v___y_4485_);
lean_dec_ref(v___y_4480_);
v___x_4500_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_4488_, v___y_4490_);
lean_dec_ref(v___x_4500_);
v_r_4501_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_4444_, v___y_4481_, v___y_4490_);
if (lean_ptr_tag(v_r_4501_) == 0)
{
lean_object* v_a_4502_; lean_object* v___x_4504_; uint8_t v_isShared_4505_; uint8_t v_isSharedCheck_4520_; 
v_a_4502_ = lean_ctor_get(v_r_4501_, 0);
v_isSharedCheck_4520_ = !lean_is_exclusive(v_r_4501_);
if (v_isSharedCheck_4520_ == 0)
{
v___x_4504_ = v_r_4501_;
v_isShared_4505_ = v_isSharedCheck_4520_;
goto v_resetjp_4503_;
}
else
{
lean_inc(v_a_4502_);
lean_dec(v_r_4501_);
v___x_4504_ = lean_box(0);
v_isShared_4505_ = v_isSharedCheck_4520_;
goto v_resetjp_4503_;
}
v_resetjp_4503_:
{
lean_object* v___x_4507_; 
lean_inc(v_a_4502_);
if (v_isShared_4505_ == 0)
{
lean_ctor_set_tag(v___x_4504_, 1);
v___x_4507_ = v___x_4504_;
goto v_reusejp_4506_;
}
else
{
lean_object* v_reuseFailAlloc_4519_; 
v_reuseFailAlloc_4519_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4519_, 0, v_a_4502_);
v___x_4507_ = v_reuseFailAlloc_4519_;
goto v_reusejp_4506_;
}
v_reusejp_4506_:
{
lean_object* v___x_4508_; 
v___x_4508_ = lean_apply_2(v___y_4484_, v___x_4507_, lean_box(0));
if (lean_ptr_tag(v___x_4508_) == 0)
{
lean_object* v___x_4509_; lean_object* v___x_4511_; uint8_t v_isShared_4512_; uint8_t v_isSharedCheck_4516_; 
lean_dec_ref_known(v___x_4508_, 1);
v___x_4509_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_4489_, v___y_4490_);
v_isSharedCheck_4516_ = !lean_is_exclusive(v___x_4509_);
if (v_isSharedCheck_4516_ == 0)
{
lean_object* v_unused_4517_; 
v_unused_4517_ = lean_ctor_get(v___x_4509_, 0);
lean_dec(v_unused_4517_);
v___x_4511_ = v___x_4509_;
v_isShared_4512_ = v_isSharedCheck_4516_;
goto v_resetjp_4510_;
}
else
{
lean_dec(v___x_4509_);
v___x_4511_ = lean_box(0);
v_isShared_4512_ = v_isSharedCheck_4516_;
goto v_resetjp_4510_;
}
v_resetjp_4510_:
{
lean_object* v___x_4514_; 
if (v_isShared_4512_ == 0)
{
lean_ctor_set(v___x_4511_, 0, v_a_4502_);
v___x_4514_ = v___x_4511_;
goto v_reusejp_4513_;
}
else
{
lean_object* v_reuseFailAlloc_4515_; 
v_reuseFailAlloc_4515_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4515_, 0, v_a_4502_);
v___x_4514_ = v_reuseFailAlloc_4515_;
goto v_reusejp_4513_;
}
v_reusejp_4513_:
{
return v___x_4514_;
}
}
}
else
{
lean_object* v_a_4518_; 
lean_dec(v_a_4502_);
v_a_4518_ = lean_ctor_get(v___x_4508_, 0);
lean_inc(v_a_4518_);
lean_dec_ref_known(v___x_4508_, 1);
v___y_4463_ = v___y_4490_;
v___y_4464_ = v___y_4489_;
v_a_4465_ = v_a_4518_;
goto v___jp_4462_;
}
}
}
}
else
{
lean_object* v_a_4521_; lean_object* v___x_4522_; lean_object* v___x_4523_; 
v_a_4521_ = lean_ctor_get(v_r_4501_, 0);
lean_inc(v_a_4521_);
lean_dec_ref_known(v_r_4501_, 1);
v___x_4522_ = lean_box(0);
v___x_4523_ = lean_apply_2(v___y_4484_, v___x_4522_, lean_box(0));
if (lean_ptr_tag(v___x_4523_) == 0)
{
lean_dec_ref_known(v___x_4523_, 1);
v___y_4463_ = v___y_4490_;
v___y_4464_ = v___y_4489_;
v_a_4465_ = v_a_4521_;
goto v___jp_4462_;
}
else
{
lean_object* v_a_4524_; 
lean_dec(v_a_4521_);
v_a_4524_ = lean_ctor_get(v___x_4523_, 0);
lean_inc(v_a_4524_);
lean_dec_ref_known(v___x_4523_, 1);
v___y_4463_ = v___y_4490_;
v___y_4464_ = v___y_4489_;
v_a_4465_ = v_a_4524_;
goto v___jp_4462_;
}
}
}
else
{
lean_object* v___x_4525_; lean_object* v___x_4527_; 
lean_dec_ref(v___y_4489_);
lean_dec_ref(v___y_4488_);
lean_dec_ref(v___y_4484_);
lean_dec(v_decl_4444_);
v___x_4525_ = l_IO_CancelToken_new();
if (v_isShared_4496_ == 0)
{
lean_ctor_set_tag(v___x_4495_, 1);
lean_ctor_set(v___x_4495_, 0, v___x_4525_);
v___x_4527_ = v___x_4495_;
goto v_reusejp_4526_;
}
else
{
lean_object* v_reuseFailAlloc_4547_; 
v_reuseFailAlloc_4547_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4547_, 0, v___x_4525_);
v___x_4527_ = v_reuseFailAlloc_4547_;
goto v_reusejp_4526_;
}
v_reusejp_4526_:
{
lean_object* v___x_4528_; lean_object* v___x_4529_; lean_object* v___x_4530_; lean_object* v___x_4531_; 
v___x_4528_ = lean_unsigned_to_nat(0u);
v___x_4529_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__1));
v___x_4530_ = l_Lean_Name_toString(v___x_4529_, v___y_4483_);
lean_inc_ref(v___x_4527_);
v___x_4531_ = l_Lean_Core_wrapAsyncAsSnapshot___redArg(v___y_4480_, v___x_4527_, v___x_4530_, v___y_4481_, v___y_4490_);
if (lean_ptr_tag(v___x_4531_) == 0)
{
lean_object* v_a_4532_; lean_object* v_checked_4533_; lean_object* v___x_4534_; lean_object* v___x_4535_; lean_object* v___x_4536_; lean_object* v___x_4537_; lean_object* v___x_4538_; 
v_a_4532_ = lean_ctor_get(v___x_4531_, 0);
lean_inc(v_a_4532_);
lean_dec_ref_known(v___x_4531_, 1);
v_checked_4533_ = lean_ctor_get(v___y_4485_, 2);
lean_inc_ref(v_checked_4533_);
lean_dec_ref(v___y_4485_);
v___x_4534_ = lean_io_map_task(v_a_4532_, v_checked_4533_, v___x_4528_, v_hasTrace_4478_);
v___x_4535_ = lean_box(0);
v___x_4536_ = lean_box(2);
v___x_4537_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_4537_, 0, v___x_4535_);
lean_ctor_set(v___x_4537_, 1, v___x_4536_);
lean_ctor_set(v___x_4537_, 2, v___x_4527_);
lean_ctor_set(v___x_4537_, 3, v___x_4534_);
v___x_4538_ = l_Lean_Core_logSnapshotTask___redArg(v___x_4537_, v___y_4490_);
return v___x_4538_;
}
else
{
lean_object* v_a_4539_; lean_object* v___x_4541_; uint8_t v_isShared_4542_; uint8_t v_isSharedCheck_4546_; 
lean_dec_ref(v___x_4527_);
lean_dec_ref(v___y_4485_);
v_a_4539_ = lean_ctor_get(v___x_4531_, 0);
v_isSharedCheck_4546_ = !lean_is_exclusive(v___x_4531_);
if (v_isSharedCheck_4546_ == 0)
{
v___x_4541_ = v___x_4531_;
v_isShared_4542_ = v_isSharedCheck_4546_;
goto v_resetjp_4540_;
}
else
{
lean_inc(v_a_4539_);
lean_dec(v___x_4531_);
v___x_4541_ = lean_box(0);
v_isShared_4542_ = v_isSharedCheck_4546_;
goto v_resetjp_4540_;
}
v_resetjp_4540_:
{
lean_object* v___x_4544_; 
if (v_isShared_4542_ == 0)
{
v___x_4544_ = v___x_4541_;
goto v_reusejp_4543_;
}
else
{
lean_object* v_reuseFailAlloc_4545_; 
v_reuseFailAlloc_4545_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4545_, 0, v_a_4539_);
v___x_4544_ = v_reuseFailAlloc_4545_;
goto v_reusejp_4543_;
}
v_reusejp_4543_:
{
return v___x_4544_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_4550_; lean_object* v___x_4552_; uint8_t v_isShared_4553_; uint8_t v_isSharedCheck_4561_; 
lean_dec_ref(v___y_4489_);
lean_dec_ref(v___y_4488_);
lean_dec_ref(v___y_4485_);
lean_dec_ref(v___y_4484_);
lean_dec_ref(v___y_4480_);
lean_dec(v_decl_4444_);
v_a_4550_ = lean_ctor_get(v___x_4492_, 0);
v_isSharedCheck_4561_ = !lean_is_exclusive(v___x_4492_);
if (v_isSharedCheck_4561_ == 0)
{
v___x_4552_ = v___x_4492_;
v_isShared_4553_ = v_isSharedCheck_4561_;
goto v_resetjp_4551_;
}
else
{
lean_inc(v_a_4550_);
lean_dec(v___x_4492_);
v___x_4552_ = lean_box(0);
v_isShared_4553_ = v_isSharedCheck_4561_;
goto v_resetjp_4551_;
}
v_resetjp_4551_:
{
lean_object* v___x_4554_; lean_object* v___x_4555_; lean_object* v___x_4556_; lean_object* v___x_4557_; lean_object* v___x_4559_; 
v___x_4554_ = lean_io_error_to_string(v_a_4550_);
v___x_4555_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4555_, 0, v___x_4554_);
v___x_4556_ = l_Lean_MessageData_ofFormat(v___x_4555_);
v___x_4557_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4557_, 0, v___y_4482_);
lean_ctor_set(v___x_4557_, 1, v___x_4556_);
if (v_isShared_4553_ == 0)
{
lean_ctor_set(v___x_4552_, 0, v___x_4557_);
v___x_4559_ = v___x_4552_;
goto v_reusejp_4558_;
}
else
{
lean_object* v_reuseFailAlloc_4560_; 
v_reuseFailAlloc_4560_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4560_, 0, v___x_4557_);
v___x_4559_ = v_reuseFailAlloc_4560_;
goto v_reusejp_4558_;
}
v_reusejp_4558_:
{
return v___x_4559_;
}
}
}
}
v___jp_4562_:
{
lean_object* v_ref_4571_; uint8_t v___x_4572_; lean_object* v___x_4573_; 
v_ref_4571_ = lean_ctor_get(v___y_4564_, 2);
v___x_4572_ = 1;
lean_inc_ref(v___y_4569_);
v___x_4573_ = l_Lean_Environment_addConstAsync(v___y_4569_, v___y_4566_, v___y_4567_, v___y_4570_, v_hasTrace_4478_, v___x_4572_);
if (lean_ptr_tag(v___x_4573_) == 0)
{
lean_object* v_a_4574_; lean_object* v_mainEnv_4575_; lean_object* v_asyncEnv_4576_; lean_object* v___f_4577_; lean_object* v___f_4578_; lean_object* v___x_4579_; 
v_a_4574_ = lean_ctor_get(v___x_4573_, 0);
lean_inc_n(v_a_4574_, 3);
lean_dec_ref_known(v___x_4573_, 1);
v_mainEnv_4575_ = lean_ctor_get(v_a_4574_, 0);
lean_inc_ref(v_mainEnv_4575_);
v_asyncEnv_4576_ = lean_ctor_get(v_a_4574_, 1);
lean_inc_ref_n(v_asyncEnv_4576_, 2);
lean_inc(v_ref_4571_);
lean_inc(v___y_4568_);
v___f_4577_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__0___boxed), 5, 3);
lean_closure_set(v___f_4577_, 0, v___y_4568_);
lean_closure_set(v___f_4577_, 1, v_a_4574_);
lean_closure_set(v___f_4577_, 2, v_ref_4571_);
lean_inc(v_decl_4444_);
v___f_4578_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__2___boxed), 7, 3);
lean_closure_set(v___f_4578_, 0, v_a_4574_);
lean_closure_set(v___f_4578_, 1, v_asyncEnv_4576_);
lean_closure_set(v___f_4578_, 2, v_decl_4444_);
v___x_4579_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4579_, 0, v___y_4563_);
if (!lean_is_scalar(v___y_4565_))
{
lean_inc(v_ref_4571_);
v___y_4480_ = v___f_4578_;
v___y_4481_ = v___y_4564_;
v___y_4482_ = v_ref_4571_;
v___y_4483_ = v___x_4572_;
v___y_4484_ = v___f_4577_;
v___y_4485_ = v___y_4569_;
v___y_4486_ = v___x_4579_;
v___y_4487_ = v_a_4574_;
v___y_4488_ = v_asyncEnv_4576_;
v___y_4489_ = v_mainEnv_4575_;
v___y_4490_ = v___y_4568_;
v___y_4491_ = v___y_4565_;
goto v___jp_4479_;
}
else
{
lean_inc_ref(v___x_4579_);
lean_inc(v_ref_4571_);
v___y_4480_ = v___f_4578_;
v___y_4481_ = v___y_4564_;
v___y_4482_ = v_ref_4571_;
v___y_4483_ = v___x_4572_;
v___y_4484_ = v___f_4577_;
v___y_4485_ = v___y_4569_;
v___y_4486_ = v___x_4579_;
v___y_4487_ = v_a_4574_;
v___y_4488_ = v_asyncEnv_4576_;
v___y_4489_ = v_mainEnv_4575_;
v___y_4490_ = v___y_4568_;
v___y_4491_ = v___x_4579_;
goto v___jp_4479_;
}
}
else
{
lean_object* v_a_4580_; lean_object* v___x_4582_; uint8_t v_isShared_4583_; uint8_t v_isSharedCheck_4591_; 
lean_dec_ref(v___y_4569_);
lean_dec(v___y_4565_);
lean_dec_ref(v___y_4563_);
lean_dec(v_decl_4444_);
v_a_4580_ = lean_ctor_get(v___x_4573_, 0);
v_isSharedCheck_4591_ = !lean_is_exclusive(v___x_4573_);
if (v_isSharedCheck_4591_ == 0)
{
v___x_4582_ = v___x_4573_;
v_isShared_4583_ = v_isSharedCheck_4591_;
goto v_resetjp_4581_;
}
else
{
lean_inc(v_a_4580_);
lean_dec(v___x_4573_);
v___x_4582_ = lean_box(0);
v_isShared_4583_ = v_isSharedCheck_4591_;
goto v_resetjp_4581_;
}
v_resetjp_4581_:
{
lean_object* v___x_4584_; lean_object* v___x_4585_; lean_object* v___x_4586_; lean_object* v___x_4587_; lean_object* v___x_4589_; 
v___x_4584_ = lean_io_error_to_string(v_a_4580_);
v___x_4585_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4585_, 0, v___x_4584_);
v___x_4586_ = l_Lean_MessageData_ofFormat(v___x_4585_);
lean_inc(v_ref_4571_);
v___x_4587_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4587_, 0, v_ref_4571_);
lean_ctor_set(v___x_4587_, 1, v___x_4586_);
if (v_isShared_4583_ == 0)
{
lean_ctor_set(v___x_4582_, 0, v___x_4587_);
v___x_4589_ = v___x_4582_;
goto v_reusejp_4588_;
}
else
{
lean_object* v_reuseFailAlloc_4590_; 
v_reuseFailAlloc_4590_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4590_, 0, v___x_4587_);
v___x_4589_ = v_reuseFailAlloc_4590_;
goto v_reusejp_4588_;
}
v_reusejp_4588_:
{
return v___x_4589_;
}
}
}
}
v___jp_4592_:
{
lean_object* v___x_4599_; 
v___x_4599_ = lean_st_ref_get(v___y_4598_);
if (!lean_is_scalar(v_exportedInfo_x3f_4596_))
{
lean_object* v_env_4602_; lean_object* v_val_4603_; uint8_t v___x_4604_; lean_object* v___x_4605_; lean_object* v___x_4606_; 
v_env_4602_ = lean_ctor_get(v___x_4599_, 0);
lean_inc_ref(v_env_4602_);
lean_dec(v___x_4599_);
v_val_4603_ = lean_ctor_get(v_exportedInfo_x3f_4596_, 0);
v___x_4604_ = l_Lean_ConstantKind_ofConstantInfo(v_val_4603_);
v___x_4605_ = lean_box(v___x_4604_);
v___x_4606_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4606_, 0, v___x_4605_);
v___y_4563_ = v___y_4593_;
v___y_4564_ = v___y_4597_;
v___y_4565_ = v_exportedInfo_x3f_4596_;
v___y_4566_ = v___y_4594_;
v___y_4567_ = v___y_4595_;
v___y_4568_ = v___y_4598_;
v___y_4569_ = v_env_4602_;
v___y_4570_ = v___x_4606_;
goto v___jp_4562_;
}
else
{
lean_object* v_env_4600_; lean_object* v___x_4601_; 
v_env_4600_ = lean_ctor_get(v___x_4599_, 0);
lean_inc_ref(v_env_4600_);
lean_dec(v___x_4599_);
v___x_4601_ = lean_box(0);
v___y_4563_ = v___y_4593_;
v___y_4564_ = v___y_4597_;
v___y_4565_ = v_exportedInfo_x3f_4596_;
v___y_4566_ = v___y_4594_;
v___y_4567_ = v___y_4595_;
v___y_4568_ = v___y_4598_;
v___y_4569_ = v_env_4600_;
v___y_4570_ = v___x_4601_;
goto v___jp_4562_;
}
}
v___jp_4607_:
{
lean_object* v___x_4613_; 
lean_inc_ref(v___y_4608_);
v___x_4613_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4613_, 0, v___y_4608_);
v___y_4593_ = v___y_4608_;
v___y_4594_ = v___y_4610_;
v___y_4595_ = v___y_4609_;
v_exportedInfo_x3f_4596_ = v___x_4613_;
v___y_4597_ = v___y_4611_;
v___y_4598_ = v___y_4612_;
goto v___jp_4592_;
}
v___jp_4614_:
{
lean_object* v___x_4620_; 
lean_inc_ref(v___y_4615_);
v___x_4620_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4620_, 0, v___y_4615_);
v___y_4593_ = v___y_4615_;
v___y_4594_ = v___y_4617_;
v___y_4595_ = v___y_4616_;
v_exportedInfo_x3f_4596_ = v___x_4620_;
v___y_4597_ = v___y_4618_;
v___y_4598_ = v___y_4619_;
goto v___jp_4592_;
}
v___jp_4622_:
{
lean_object* v___x_4627_; uint8_t v___x_4628_; 
v___x_4627_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0, &l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0);
v___x_4628_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4625_, v_options_4624_, v___x_4627_);
if (v___x_4628_ == 0)
{
lean_object* v___x_4629_; 
v___x_4629_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_4444_, v___y_4623_, v___y_4626_);
return v___x_4629_;
}
else
{
lean_object* v___x_4630_; lean_object* v___x_4631_; 
v___x_4630_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4___closed__1, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4___closed__1_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4___closed__1);
v___x_4631_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4621_, v___x_4630_, v___y_4623_, v___y_4626_);
if (lean_ptr_tag(v___x_4631_) == 0)
{
lean_object* v___x_4632_; 
lean_dec_ref_known(v___x_4631_, 1);
v___x_4632_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_4444_, v___y_4623_, v___y_4626_);
return v___x_4632_;
}
else
{
lean_dec(v_decl_4444_);
return v___x_4631_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___boxed(lean_object* v_decl_5493_, lean_object* v_forceExpose_5494_, lean_object* v_a_5495_, lean_object* v_a_5496_, lean_object* v_a_5497_){
_start:
{
uint8_t v_forceExpose_boxed_5498_; lean_object* v_res_5499_; 
v_forceExpose_boxed_5498_ = lean_unbox(v_forceExpose_5494_);
v_res_5499_ = l___private_Lean_AddDecl_0__Lean_addDeclCore(v_decl_5493_, v_forceExpose_boxed_5498_, v_a_5495_, v_a_5496_);
lean_dec(v_a_5496_);
lean_dec_ref(v_a_5495_);
return v_res_5499_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3(lean_object* v_opt_5500_, lean_object* v___y_5501_, lean_object* v___y_5502_){
_start:
{
lean_object* v___x_5504_; 
v___x_5504_ = l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3___redArg(v_opt_5500_, v___y_5501_);
return v___x_5504_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3___boxed(lean_object* v_opt_5505_, lean_object* v___y_5506_, lean_object* v___y_5507_, lean_object* v___y_5508_){
_start:
{
lean_object* v_res_5509_; 
v_res_5509_ = l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3(v_opt_5505_, v___y_5506_, v___y_5507_);
lean_dec(v___y_5507_);
lean_dec_ref(v___y_5506_);
lean_dec_ref(v_opt_5505_);
return v_res_5509_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_addDecl_spec__0(lean_object* v_x_5510_, lean_object* v_x_5511_, lean_object* v___y_5512_, lean_object* v___y_5513_){
_start:
{
if (!lean_is_scalar(v_x_5510_))
{
lean_object* v_head_5517_; lean_object* v_tail_5518_; lean_object* v___x_5520_; uint8_t v_isShared_5521_; uint8_t v_isSharedCheck_5536_; 
v_head_5517_ = lean_ctor_get(v_x_5510_, 0);
v_tail_5518_ = lean_ctor_get(v_x_5510_, 1);
v_isSharedCheck_5536_ = !lean_is_exclusive(v_x_5510_);
if (v_isSharedCheck_5536_ == 0)
{
v___x_5520_ = v_x_5510_;
v_isShared_5521_ = v_isSharedCheck_5536_;
goto v_resetjp_5519_;
}
else
{
lean_inc(v_tail_5518_);
lean_inc(v_head_5517_);
lean_dec(v_x_5510_);
v___x_5520_ = lean_box(0);
v_isShared_5521_ = v_isSharedCheck_5536_;
goto v_resetjp_5519_;
}
v_resetjp_5519_:
{
lean_object* v___x_5522_; 
v___x_5522_ = l_Lean_snapshotEnvLinterOptions(v_head_5517_, v___y_5512_, v___y_5513_);
if (lean_ptr_tag(v___x_5522_) == 0)
{
lean_object* v_a_5523_; lean_object* v___x_5525_; 
v_a_5523_ = lean_ctor_get(v___x_5522_, 0);
lean_inc(v_a_5523_);
lean_dec_ref_known(v___x_5522_, 1);
if (v_isShared_5521_ == 0)
{
lean_ctor_set(v___x_5520_, 1, v_x_5511_);
lean_ctor_set(v___x_5520_, 0, v_a_5523_);
v___x_5525_ = v___x_5520_;
goto v_reusejp_5524_;
}
else
{
lean_object* v_reuseFailAlloc_5527_; 
v_reuseFailAlloc_5527_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5527_, 0, v_a_5523_);
lean_ctor_set(v_reuseFailAlloc_5527_, 1, v_x_5511_);
v___x_5525_ = v_reuseFailAlloc_5527_;
goto v_reusejp_5524_;
}
v_reusejp_5524_:
{
v_x_5510_ = v_tail_5518_;
v_x_5511_ = v___x_5525_;
goto _start;
}
}
else
{
lean_object* v_a_5528_; lean_object* v___x_5530_; uint8_t v_isShared_5531_; uint8_t v_isSharedCheck_5535_; 
lean_del_object(v___x_5520_);
lean_dec(v_tail_5518_);
lean_dec(v_x_5511_);
v_a_5528_ = lean_ctor_get(v___x_5522_, 0);
v_isSharedCheck_5535_ = !lean_is_exclusive(v___x_5522_);
if (v_isSharedCheck_5535_ == 0)
{
v___x_5530_ = v___x_5522_;
v_isShared_5531_ = v_isSharedCheck_5535_;
goto v_resetjp_5529_;
}
else
{
lean_inc(v_a_5528_);
lean_dec(v___x_5522_);
v___x_5530_ = lean_box(0);
v_isShared_5531_ = v_isSharedCheck_5535_;
goto v_resetjp_5529_;
}
v_resetjp_5529_:
{
lean_object* v___x_5533_; 
if (v_isShared_5531_ == 0)
{
v___x_5533_ = v___x_5530_;
goto v_reusejp_5532_;
}
else
{
lean_object* v_reuseFailAlloc_5534_; 
v_reuseFailAlloc_5534_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5534_, 0, v_a_5528_);
v___x_5533_ = v_reuseFailAlloc_5534_;
goto v_reusejp_5532_;
}
v_reusejp_5532_:
{
return v___x_5533_;
}
}
}
}
}
else
{
lean_object* v___x_5515_; lean_object* v___x_5516_; 
v___x_5515_ = l_List_reverse___redArg(v_x_5511_);
v___x_5516_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5516_, 0, v___x_5515_);
return v___x_5516_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_addDecl_spec__0___boxed(lean_object* v_x_5537_, lean_object* v_x_5538_, lean_object* v___y_5539_, lean_object* v___y_5540_, lean_object* v___y_5541_){
_start:
{
lean_object* v_res_5542_; 
v_res_5542_ = l_List_mapM_loop___at___00Lean_addDecl_spec__0(v_x_5537_, v_x_5538_, v___y_5539_, v___y_5540_);
lean_dec(v___y_5540_);
lean_dec_ref(v___y_5539_);
return v_res_5542_;
}
}
LEAN_EXPORT lean_object* l_Lean_addDecl(lean_object* v_decl_5543_, uint8_t v_forceExpose_5544_, lean_object* v_a_5545_, lean_object* v_a_5546_){
_start:
{
lean_object* v___x_5548_; 
lean_inc(v_decl_5543_);
v___x_5548_ = l___private_Lean_AddDecl_0__Lean_addDeclCore(v_decl_5543_, v_forceExpose_5544_, v_a_5545_, v_a_5546_);
if (lean_ptr_tag(v___x_5548_) == 0)
{
lean_object* v___x_5549_; lean_object* v___x_5550_; lean_object* v___x_5551_; lean_object* v___x_5552_; 
lean_dec_ref_known(v___x_5548_, 1);
v___x_5549_ = l_Lean_Declaration_getTopLevelNames(v_decl_5543_);
v___x_5550_ = lean_box(0);
v___x_5551_ = lean_box(0);
v___x_5552_ = l_List_mapM_loop___at___00Lean_addDecl_spec__0(v___x_5549_, v___x_5550_, v_a_5545_, v_a_5546_);
if (lean_ptr_tag(v___x_5552_) == 0)
{
lean_object* v___x_5554_; uint8_t v_isShared_5555_; uint8_t v_isSharedCheck_5559_; 
v_isSharedCheck_5559_ = !lean_is_exclusive(v___x_5552_);
if (v_isSharedCheck_5559_ == 0)
{
lean_object* v_unused_5560_; 
v_unused_5560_ = lean_ctor_get(v___x_5552_, 0);
lean_dec(v_unused_5560_);
v___x_5554_ = v___x_5552_;
v_isShared_5555_ = v_isSharedCheck_5559_;
goto v_resetjp_5553_;
}
else
{
lean_dec(v___x_5552_);
v___x_5554_ = lean_box(0);
v_isShared_5555_ = v_isSharedCheck_5559_;
goto v_resetjp_5553_;
}
v_resetjp_5553_:
{
lean_object* v___x_5557_; 
if (v_isShared_5555_ == 0)
{
lean_ctor_set(v___x_5554_, 0, v___x_5551_);
v___x_5557_ = v___x_5554_;
goto v_reusejp_5556_;
}
else
{
lean_object* v_reuseFailAlloc_5558_; 
v_reuseFailAlloc_5558_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5558_, 0, v___x_5551_);
v___x_5557_ = v_reuseFailAlloc_5558_;
goto v_reusejp_5556_;
}
v_reusejp_5556_:
{
return v___x_5557_;
}
}
}
else
{
lean_object* v_a_5561_; lean_object* v___x_5563_; uint8_t v_isShared_5564_; uint8_t v_isSharedCheck_5568_; 
v_a_5561_ = lean_ctor_get(v___x_5552_, 0);
v_isSharedCheck_5568_ = !lean_is_exclusive(v___x_5552_);
if (v_isSharedCheck_5568_ == 0)
{
v___x_5563_ = v___x_5552_;
v_isShared_5564_ = v_isSharedCheck_5568_;
goto v_resetjp_5562_;
}
else
{
lean_inc(v_a_5561_);
lean_dec(v___x_5552_);
v___x_5563_ = lean_box(0);
v_isShared_5564_ = v_isSharedCheck_5568_;
goto v_resetjp_5562_;
}
v_resetjp_5562_:
{
lean_object* v___x_5566_; 
if (v_isShared_5564_ == 0)
{
v___x_5566_ = v___x_5563_;
goto v_reusejp_5565_;
}
else
{
lean_object* v_reuseFailAlloc_5567_; 
v_reuseFailAlloc_5567_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5567_, 0, v_a_5561_);
v___x_5566_ = v_reuseFailAlloc_5567_;
goto v_reusejp_5565_;
}
v_reusejp_5565_:
{
return v___x_5566_;
}
}
}
}
else
{
lean_dec(v_decl_5543_);
return v___x_5548_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_addDecl___boxed(lean_object* v_decl_5569_, lean_object* v_forceExpose_5570_, lean_object* v_a_5571_, lean_object* v_a_5572_, lean_object* v_a_5573_){
_start:
{
uint8_t v_forceExpose_boxed_5574_; lean_object* v_res_5575_; 
v_forceExpose_boxed_5574_ = lean_unbox(v_forceExpose_5570_);
v_res_5575_ = l_Lean_addDecl(v_decl_5569_, v_forceExpose_boxed_5574_, v_a_5571_, v_a_5572_);
lean_dec(v_a_5572_);
lean_dec_ref(v_a_5571_);
return v_res_5575_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_addAndCompile_spec__0___redArg(lean_object* v_as_x27_5576_, lean_object* v_b_5577_, lean_object* v___y_5578_){
_start:
{
if (!lean_is_scalar(v_as_x27_5576_))
{
lean_object* v_head_5581_; lean_object* v_tail_5582_; lean_object* v___x_5583_; lean_object* v___x_5584_; lean_object* v_env_5585_; lean_object* v_nextMacroScope_5586_; lean_object* v_ngen_5587_; lean_object* v_auxDeclNGen_5588_; lean_object* v_traceState_5589_; lean_object* v_recordedDeps_5590_; lean_object* v_messages_5591_; lean_object* v_infoState_5592_; lean_object* v_snapshotTasks_5593_; lean_object* v___x_5595_; uint8_t v_isShared_5596_; uint8_t v_isSharedCheck_5604_; 
v_head_5581_ = lean_ctor_get(v_as_x27_5576_, 0);
v_tail_5582_ = lean_ctor_get(v_as_x27_5576_, 1);
v___x_5583_ = lean_box(0);
v___x_5584_ = lean_st_ref_take(v___y_5578_);
v_env_5585_ = lean_ctor_get(v___x_5584_, 0);
v_nextMacroScope_5586_ = lean_ctor_get(v___x_5584_, 1);
v_ngen_5587_ = lean_ctor_get(v___x_5584_, 2);
v_auxDeclNGen_5588_ = lean_ctor_get(v___x_5584_, 3);
v_traceState_5589_ = lean_ctor_get(v___x_5584_, 4);
v_recordedDeps_5590_ = lean_ctor_get(v___x_5584_, 6);
v_messages_5591_ = lean_ctor_get(v___x_5584_, 7);
v_infoState_5592_ = lean_ctor_get(v___x_5584_, 8);
v_snapshotTasks_5593_ = lean_ctor_get(v___x_5584_, 9);
v_isSharedCheck_5604_ = !lean_is_exclusive(v___x_5584_);
if (v_isSharedCheck_5604_ == 0)
{
lean_object* v_unused_5605_; 
v_unused_5605_ = lean_ctor_get(v___x_5584_, 5);
lean_dec(v_unused_5605_);
v___x_5595_ = v___x_5584_;
v_isShared_5596_ = v_isSharedCheck_5604_;
goto v_resetjp_5594_;
}
else
{
lean_inc(v_snapshotTasks_5593_);
lean_inc(v_infoState_5592_);
lean_inc(v_messages_5591_);
lean_inc(v_recordedDeps_5590_);
lean_inc(v_traceState_5589_);
lean_inc(v_auxDeclNGen_5588_);
lean_inc(v_ngen_5587_);
lean_inc(v_nextMacroScope_5586_);
lean_inc(v_env_5585_);
lean_dec(v___x_5584_);
v___x_5595_ = lean_box(0);
v_isShared_5596_ = v_isSharedCheck_5604_;
goto v_resetjp_5594_;
}
v_resetjp_5594_:
{
lean_object* v___x_5597_; lean_object* v___x_5598_; lean_object* v___x_5600_; 
lean_inc(v_head_5581_);
v___x_5597_ = l_Lean_markMeta(v_env_5585_, v_head_5581_);
v___x_5598_ = lean_obj_once(&l_Lean_snapshotEnvLinterOptions___closed__2, &l_Lean_snapshotEnvLinterOptions___closed__2_once, _init_l_Lean_snapshotEnvLinterOptions___closed__2);
if (v_isShared_5596_ == 0)
{
lean_ctor_set(v___x_5595_, 5, v___x_5598_);
lean_ctor_set(v___x_5595_, 0, v___x_5597_);
v___x_5600_ = v___x_5595_;
goto v_reusejp_5599_;
}
else
{
lean_object* v_reuseFailAlloc_5603_; 
v_reuseFailAlloc_5603_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_5603_, 0, v___x_5597_);
lean_ctor_set(v_reuseFailAlloc_5603_, 1, v_nextMacroScope_5586_);
lean_ctor_set(v_reuseFailAlloc_5603_, 2, v_ngen_5587_);
lean_ctor_set(v_reuseFailAlloc_5603_, 3, v_auxDeclNGen_5588_);
lean_ctor_set(v_reuseFailAlloc_5603_, 4, v_traceState_5589_);
lean_ctor_set(v_reuseFailAlloc_5603_, 5, v___x_5598_);
lean_ctor_set(v_reuseFailAlloc_5603_, 6, v_recordedDeps_5590_);
lean_ctor_set(v_reuseFailAlloc_5603_, 7, v_messages_5591_);
lean_ctor_set(v_reuseFailAlloc_5603_, 8, v_infoState_5592_);
lean_ctor_set(v_reuseFailAlloc_5603_, 9, v_snapshotTasks_5593_);
v___x_5600_ = v_reuseFailAlloc_5603_;
goto v_reusejp_5599_;
}
v_reusejp_5599_:
{
lean_object* v___x_5601_; 
v___x_5601_ = lean_st_ref_put(v___y_5578_, v___x_5600_);
v_as_x27_5576_ = v_tail_5582_;
v_b_5577_ = v___x_5583_;
goto _start;
}
}
}
else
{
lean_object* v___x_5580_; 
v___x_5580_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5580_, 0, v_b_5577_);
return v___x_5580_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_addAndCompile_spec__0___redArg___boxed(lean_object* v_as_x27_5606_, lean_object* v_b_5607_, lean_object* v___y_5608_, lean_object* v___y_5609_){
_start:
{
lean_object* v_res_5610_; 
v_res_5610_ = l_List_forIn_x27_loop___at___00Lean_addAndCompile_spec__0___redArg(v_as_x27_5606_, v_b_5607_, v___y_5608_);
lean_dec(v___y_5608_);
lean_dec(v_as_x27_5606_);
return v_res_5610_;
}
}
LEAN_EXPORT lean_object* l_Lean_addAndCompile(lean_object* v_decl_5611_, uint8_t v_logCompileErrors_5612_, uint8_t v_markMeta_5613_, lean_object* v_a_5614_, lean_object* v_a_5615_){
_start:
{
uint8_t v___x_5617_; lean_object* v___x_5618_; 
v___x_5617_ = 0;
lean_inc(v_decl_5611_);
v___x_5618_ = l_Lean_addDecl(v_decl_5611_, v___x_5617_, v_a_5614_, v_a_5615_);
if (lean_ptr_tag(v___x_5618_) == 0)
{
lean_dec_ref_known(v___x_5618_, 1);
if (v_markMeta_5613_ == 0)
{
lean_object* v___x_5619_; 
v___x_5619_ = l_Lean_compileDecl(v_decl_5611_, v_logCompileErrors_5612_, v_a_5614_, v_a_5615_);
return v___x_5619_;
}
else
{
lean_object* v___x_5620_; lean_object* v___x_5621_; lean_object* v___x_5622_; lean_object* v___x_5623_; 
lean_inc(v_decl_5611_);
v___x_5620_ = l_Lean_Declaration_getNames(v_decl_5611_);
v___x_5621_ = lean_box(0);
v___x_5622_ = l_List_forIn_x27_loop___at___00Lean_addAndCompile_spec__0___redArg(v___x_5620_, v___x_5621_, v_a_5615_);
lean_dec(v___x_5620_);
lean_dec_ref(v___x_5622_);
v___x_5623_ = l_Lean_compileDecl(v_decl_5611_, v_logCompileErrors_5612_, v_a_5614_, v_a_5615_);
return v___x_5623_;
}
}
else
{
lean_dec(v_decl_5611_);
return v___x_5618_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_addAndCompile___boxed(lean_object* v_decl_5624_, lean_object* v_logCompileErrors_5625_, lean_object* v_markMeta_5626_, lean_object* v_a_5627_, lean_object* v_a_5628_, lean_object* v_a_5629_){
_start:
{
uint8_t v_logCompileErrors_boxed_5630_; uint8_t v_markMeta_boxed_5631_; lean_object* v_res_5632_; 
v_logCompileErrors_boxed_5630_ = lean_unbox(v_logCompileErrors_5625_);
v_markMeta_boxed_5631_ = lean_unbox(v_markMeta_5626_);
v_res_5632_ = l_Lean_addAndCompile(v_decl_5624_, v_logCompileErrors_boxed_5630_, v_markMeta_boxed_5631_, v_a_5627_, v_a_5628_);
lean_dec(v_a_5628_);
lean_dec_ref(v_a_5627_);
return v_res_5632_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_addAndCompile_spec__0(lean_object* v_as_5633_, lean_object* v_as_x27_5634_, lean_object* v_b_5635_, lean_object* v_a_5636_, lean_object* v___y_5637_, lean_object* v___y_5638_){
_start:
{
lean_object* v___x_5640_; 
v___x_5640_ = l_List_forIn_x27_loop___at___00Lean_addAndCompile_spec__0___redArg(v_as_x27_5634_, v_b_5635_, v___y_5638_);
return v___x_5640_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_addAndCompile_spec__0___boxed(lean_object* v_as_5641_, lean_object* v_as_x27_5642_, lean_object* v_b_5643_, lean_object* v_a_5644_, lean_object* v___y_5645_, lean_object* v___y_5646_, lean_object* v___y_5647_){
_start:
{
lean_object* v_res_5648_; 
v_res_5648_ = l_List_forIn_x27_loop___at___00Lean_addAndCompile_spec__0(v_as_5641_, v_as_x27_5642_, v_b_5643_, v_a_5644_, v___y_5645_, v___y_5646_);
lean_dec(v___y_5646_);
lean_dec_ref(v___y_5645_);
lean_dec(v_as_x27_5642_);
lean_dec(v_as_5641_);
return v_res_5648_;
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
res = l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4_();
if (lean_io_result_is_error(res)) return res;
l_Lean_warn_sorry = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_warn_sorry);
lean_dec_ref(res);
res = l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_2905870216____hygCtx___hyg_4_();
if (lean_io_result_is_error(res)) return res;
l_Lean_trustEvalAsAxioms = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_trustEvalAsAxioms);
lean_dec_ref(res);
res = l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2_();
if (lean_io_result_is_error(res)) return res;
l_Lean_nativeComputationRefExt = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_nativeComputationRefExt);
lean_dec_ref(res);
res = l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2_();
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
