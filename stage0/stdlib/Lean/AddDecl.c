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
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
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
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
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
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static double l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__0;
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "<exception thrown while producing trace node message>"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__1 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__1_value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__2;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static double l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0___closed__7_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0 = (const lean_object*)&l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0_value;
static lean_once_cell_t l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static double l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__1;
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
if (lean_obj_tag(v___x_6_) == 0)
{
lean_inc(v_defValue_4_);
return v_defValue_4_;
}
else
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
if (lean_obj_tag(v___x_30_) == 0)
{
uint8_t v___x_31_; 
v___x_31_ = lean_unbox(v_defValue_28_);
return v___x_31_;
}
else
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
if (lean_obj_tag(v___x_152_) == 0)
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
if (lean_obj_tag(v___x_161_) == 0)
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
if (lean_obj_tag(v___x_290_) == 0)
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
lean_object* v___y_499_; uint8_t v___y_500_; lean_object* v___y_501_; lean_object* v___y_502_; lean_object* v___y_503_; uint8_t v___y_504_; lean_object* v___y_505_; lean_object* v_toCold_506_; lean_object* v___y_507_; lean_object* v___y_536_; lean_object* v___y_537_; uint8_t v___y_538_; lean_object* v___y_539_; uint8_t v___y_540_; uint8_t v___y_541_; lean_object* v___y_542_; lean_object* v___y_543_; lean_object* v___y_563_; lean_object* v___y_564_; uint8_t v___y_565_; uint8_t v___y_566_; lean_object* v___y_567_; uint8_t v___y_568_; lean_object* v___y_569_; uint8_t v___y_573_; uint8_t v___y_574_; uint8_t v___x_584_; uint8_t v___y_586_; uint8_t v___x_592_; 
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
lean_inc_ref(v___y_501_);
lean_inc_ref(v___y_503_);
v___x_512_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_512_, 0, v___y_503_);
lean_ctor_set(v___x_512_, 1, v___y_502_);
lean_ctor_set(v___x_512_, 2, v___y_505_);
lean_ctor_set(v___x_512_, 3, v___y_501_);
lean_ctor_set(v___x_512_, 4, v___x_511_);
lean_ctor_set_uint8(v___x_512_, sizeof(void*)*5, v___y_504_);
lean_ctor_set_uint8(v___x_512_, sizeof(void*)*5 + 1, v___y_500_);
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
v___x_552_ = l_Lean_FileMap_toPosition(v_fileMap_545_, v___y_542_);
lean_dec(v___y_542_);
v___x_553_ = l_Lean_FileMap_toPosition(v_fileMap_545_, v___y_543_);
lean_dec(v___y_543_);
v___x_554_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_554_, 0, v___x_553_);
v___x_555_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___closed__0));
if (v___y_540_ == 0)
{
lean_del_object(v___x_550_);
lean_dec_ref(v___y_536_);
v___y_499_ = v_a_548_;
v___y_500_ = v___y_538_;
v___y_501_ = v___x_555_;
v___y_502_ = v___x_552_;
v___y_503_ = v_fileName_544_;
v___y_504_ = v___y_541_;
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
v___y_500_ = v___y_538_;
v___y_501_ = v___x_555_;
v___y_502_ = v___x_552_;
v___y_503_ = v_fileName_544_;
v___y_504_ = v___y_541_;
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
v___x_570_ = l_Lean_Syntax_getTailPos_x3f(v___y_567_, v___y_568_);
lean_dec(v___y_567_);
if (lean_obj_tag(v___x_570_) == 0)
{
lean_inc(v___y_569_);
v___y_536_ = v___y_563_;
v___y_537_ = v___y_564_;
v___y_538_ = v___y_566_;
v___y_539_ = v___y_564_;
v___y_540_ = v___y_565_;
v___y_541_ = v___y_568_;
v___y_542_ = v___y_569_;
v___y_543_ = v___y_569_;
goto v___jp_535_;
}
else
{
lean_object* v_val_571_; 
v_val_571_ = lean_ctor_get(v___x_570_, 0);
lean_inc(v_val_571_);
lean_dec_ref_known(v___x_570_, 1);
v___y_536_ = v___y_563_;
v___y_537_ = v___y_564_;
v___y_538_ = v___y_566_;
v___y_539_ = v___y_564_;
v___y_540_ = v___y_565_;
v___y_541_ = v___y_568_;
v___y_542_ = v___y_569_;
v___y_543_ = v_val_571_;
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
if (lean_obj_tag(v___x_581_) == 0)
{
lean_object* v___x_582_; 
v___x_582_ = lean_unsigned_to_nat(0u);
v___y_563_ = v___f_579_;
v___y_564_ = v_toCold_575_;
v___y_565_ = v_suppressElabErrors_577_;
v___y_566_ = v___y_574_;
v___y_567_ = v_ref_580_;
v___y_568_ = v___y_573_;
v___y_569_ = v___x_582_;
goto v___jp_562_;
}
else
{
lean_object* v_val_583_; 
v_val_583_ = lean_ctor_get(v___x_581_, 0);
lean_inc(v_val_583_);
lean_dec_ref_known(v___x_581_, 1);
v___y_563_ = v___f_579_;
v___y_564_ = v_toCold_575_;
v___y_565_ = v_suppressElabErrors_577_;
v___y_566_ = v___y_574_;
v___y_567_ = v_ref_580_;
v___y_568_ = v___y_573_;
v___y_569_ = v_val_583_;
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
if (lean_obj_tag(v___x_671_) == 0)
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
if (lean_obj_tag(v_x_722_) == 0)
{
lean_object* v___x_723_; 
v___x_723_ = lean_box(0);
return v___x_723_;
}
else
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
if (lean_obj_tag(v___x_787_) == 0)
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
if (lean_obj_tag(v___x_825_) == 0)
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
if (lean_obj_tag(v_x_852_) == 0)
{
lean_dec(v_b_851_);
lean_dec_ref(v_a_850_);
return v_x_852_;
}
else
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
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__19___redArg(lean_object* v_a_868_, lean_object* v_x_869_){
_start:
{
if (lean_obj_tag(v_x_869_) == 0)
{
uint8_t v___x_870_; 
v___x_870_ = 0;
return v___x_870_;
}
else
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
if (lean_obj_tag(v_x_880_) == 0)
{
return v_x_879_;
}
else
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
lean_object* v_es_912_; lean_object* v___x_913_; lean_object* v_source_914_; lean_object* v_target_915_; lean_object* v___x_916_; lean_object* v___x_917_; 
v_es_912_ = lean_array_fget(v_source_908_, v_i_907_);
v___x_913_ = lean_box(0);
v_source_914_ = lean_array_fset(v_source_908_, v_i_907_, v___x_913_);
v_target_915_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__20_spec__21_spec__25___redArg(v_target_909_, v_es_912_);
v___x_916_ = lean_unsigned_to_nat(1u);
v___x_917_ = lean_nat_add(v_i_907_, v___x_916_);
lean_dec(v_i_907_);
v_i_907_ = v___x_917_;
v_source_908_ = v_source_914_;
v_target_909_ = v_target_915_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__20___redArg(lean_object* v_data_919_){
_start:
{
lean_object* v___x_920_; lean_object* v___x_921_; lean_object* v_nbuckets_922_; lean_object* v___x_923_; lean_object* v___x_924_; lean_object* v___x_925_; lean_object* v___x_926_; lean_object* v___x_927_; 
v___x_920_ = lean_array_get_size(v_data_919_);
v___x_921_ = lean_unsigned_to_nat(2u);
v_nbuckets_922_ = lean_nat_mul(v___x_920_, v___x_921_);
v___x_923_ = lean_unsigned_to_nat(0u);
v___x_924_ = lean_box(0);
v___x_925_ = lean_mk_array(v_nbuckets_922_, v___x_924_);
v___x_926_ = lean_array_propagate_mark(v_data_919_, v___x_925_);
v___x_927_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__20_spec__21___redArg(v___x_923_, v_data_919_, v___x_926_);
return v___x_927_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12___redArg(lean_object* v_m_928_, lean_object* v_a_929_, lean_object* v_b_930_){
_start:
{
lean_object* v_size_931_; lean_object* v_buckets_932_; lean_object* v___x_934_; uint8_t v_isShared_935_; uint8_t v_isSharedCheck_975_; 
v_size_931_ = lean_ctor_get(v_m_928_, 0);
v_buckets_932_ = lean_ctor_get(v_m_928_, 1);
v_isSharedCheck_975_ = !lean_is_exclusive(v_m_928_);
if (v_isSharedCheck_975_ == 0)
{
v___x_934_ = v_m_928_;
v_isShared_935_ = v_isSharedCheck_975_;
goto v_resetjp_933_;
}
else
{
lean_inc(v_buckets_932_);
lean_inc(v_size_931_);
lean_dec(v_m_928_);
v___x_934_ = lean_box(0);
v_isShared_935_ = v_isSharedCheck_975_;
goto v_resetjp_933_;
}
v_resetjp_933_:
{
lean_object* v___x_936_; uint64_t v___x_937_; uint64_t v___x_938_; uint64_t v___x_939_; uint64_t v_fold_940_; uint64_t v___x_941_; uint64_t v___x_942_; uint64_t v___x_943_; size_t v___x_944_; size_t v___x_945_; size_t v___x_946_; size_t v___x_947_; size_t v___x_948_; lean_object* v_bkt_949_; uint8_t v___x_950_; 
v___x_936_ = lean_array_get_size(v_buckets_932_);
v___x_937_ = l_Lean_Expr_hash(v_a_929_);
v___x_938_ = 32ULL;
v___x_939_ = lean_uint64_shift_right(v___x_937_, v___x_938_);
v_fold_940_ = lean_uint64_xor(v___x_937_, v___x_939_);
v___x_941_ = 16ULL;
v___x_942_ = lean_uint64_shift_right(v_fold_940_, v___x_941_);
v___x_943_ = lean_uint64_xor(v_fold_940_, v___x_942_);
v___x_944_ = lean_uint64_to_usize(v___x_943_);
v___x_945_ = lean_usize_of_nat(v___x_936_);
v___x_946_ = ((size_t)1ULL);
v___x_947_ = lean_usize_sub(v___x_945_, v___x_946_);
v___x_948_ = lean_usize_land(v___x_944_, v___x_947_);
v_bkt_949_ = lean_array_uget_borrowed(v_buckets_932_, v___x_948_);
v___x_950_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__19___redArg(v_a_929_, v_bkt_949_);
if (v___x_950_ == 0)
{
lean_object* v___x_951_; lean_object* v_size_x27_952_; lean_object* v___x_953_; lean_object* v_buckets_x27_954_; lean_object* v___x_955_; lean_object* v___x_956_; lean_object* v___x_957_; lean_object* v___x_958_; lean_object* v___x_959_; uint8_t v___x_960_; 
v___x_951_ = lean_unsigned_to_nat(1u);
v_size_x27_952_ = lean_nat_add(v_size_931_, v___x_951_);
lean_dec(v_size_931_);
lean_inc(v_bkt_949_);
v___x_953_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_953_, 0, v_a_929_);
lean_ctor_set(v___x_953_, 1, v_b_930_);
lean_ctor_set(v___x_953_, 2, v_bkt_949_);
v_buckets_x27_954_ = lean_array_uset(v_buckets_932_, v___x_948_, v___x_953_);
v___x_955_ = lean_unsigned_to_nat(4u);
v___x_956_ = lean_nat_mul(v_size_x27_952_, v___x_955_);
v___x_957_ = lean_unsigned_to_nat(3u);
v___x_958_ = lean_nat_div(v___x_956_, v___x_957_);
lean_dec(v___x_956_);
v___x_959_ = lean_array_get_size(v_buckets_x27_954_);
v___x_960_ = lean_nat_dec_le(v___x_958_, v___x_959_);
lean_dec(v___x_958_);
if (v___x_960_ == 0)
{
lean_object* v_val_961_; lean_object* v___x_963_; 
v_val_961_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__20___redArg(v_buckets_x27_954_);
if (v_isShared_935_ == 0)
{
lean_ctor_set(v___x_934_, 1, v_val_961_);
lean_ctor_set(v___x_934_, 0, v_size_x27_952_);
v___x_963_ = v___x_934_;
goto v_reusejp_962_;
}
else
{
lean_object* v_reuseFailAlloc_964_; 
v_reuseFailAlloc_964_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_964_, 0, v_size_x27_952_);
lean_ctor_set(v_reuseFailAlloc_964_, 1, v_val_961_);
v___x_963_ = v_reuseFailAlloc_964_;
goto v_reusejp_962_;
}
v_reusejp_962_:
{
return v___x_963_;
}
}
else
{
lean_object* v___x_966_; 
if (v_isShared_935_ == 0)
{
lean_ctor_set(v___x_934_, 1, v_buckets_x27_954_);
lean_ctor_set(v___x_934_, 0, v_size_x27_952_);
v___x_966_ = v___x_934_;
goto v_reusejp_965_;
}
else
{
lean_object* v_reuseFailAlloc_967_; 
v_reuseFailAlloc_967_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_967_, 0, v_size_x27_952_);
lean_ctor_set(v_reuseFailAlloc_967_, 1, v_buckets_x27_954_);
v___x_966_ = v_reuseFailAlloc_967_;
goto v_reusejp_965_;
}
v_reusejp_965_:
{
return v___x_966_;
}
}
}
else
{
lean_object* v___x_968_; lean_object* v_buckets_x27_969_; lean_object* v___x_970_; lean_object* v___x_971_; lean_object* v___x_973_; 
lean_inc(v_bkt_949_);
v___x_968_ = lean_box(0);
v_buckets_x27_969_ = lean_array_uset(v_buckets_932_, v___x_948_, v___x_968_);
v___x_970_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__21___redArg(v_a_929_, v_b_930_, v_bkt_949_);
v___x_971_ = lean_array_uset(v_buckets_x27_969_, v___x_948_, v___x_970_);
if (v_isShared_935_ == 0)
{
lean_ctor_set(v___x_934_, 1, v___x_971_);
v___x_973_ = v___x_934_;
goto v_reusejp_972_;
}
else
{
lean_object* v_reuseFailAlloc_974_; 
v_reuseFailAlloc_974_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_974_, 0, v_size_931_);
lean_ctor_set(v_reuseFailAlloc_974_, 1, v___x_971_);
v___x_973_ = v_reuseFailAlloc_974_;
goto v_reusejp_972_;
}
v_reusejp_972_:
{
return v___x_973_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8___lam__1(lean_object* v_a_976_, lean_object* v_e_977_, lean_object* v_a_978_){
_start:
{
lean_object* v___x_980_; lean_object* v___x_981_; lean_object* v___x_982_; lean_object* v___x_983_; 
v___x_980_ = lean_st_ref_take(v_a_976_);
v___x_981_ = lean_box(0);
v___x_982_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12___redArg(v___x_980_, v_e_977_, v_a_978_);
v___x_983_ = lean_st_ref_put(v_a_976_, v___x_982_);
return v___x_981_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8___lam__1___boxed(lean_object* v_a_984_, lean_object* v_e_985_, lean_object* v_a_986_, lean_object* v___y_987_){
_start:
{
lean_object* v_res_988_; 
v_res_988_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8___lam__1(v_a_984_, v_e_985_, v_a_986_);
lean_dec(v_a_984_);
return v_res_988_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23___lam__0___boxed(lean_object* v_fvars_989_, lean_object* v_fn_990_, lean_object* v_body_991_, lean_object* v_x_992_, lean_object* v___y_993_, lean_object* v___y_994_, lean_object* v___y_995_, lean_object* v___y_996_, lean_object* v___y_997_, lean_object* v___y_998_, lean_object* v___y_999_){
_start:
{
lean_object* v_res_1000_; 
v_res_1000_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23___lam__0(v_fvars_989_, v_fn_990_, v_body_991_, v_x_992_, v___y_993_, v___y_994_, v___y_995_, v___y_996_, v___y_997_, v___y_998_);
lean_dec(v___y_998_);
lean_dec_ref(v___y_997_);
lean_dec(v___y_996_);
lean_dec_ref(v___y_995_);
lean_dec(v___y_994_);
lean_dec(v___y_993_);
return v_res_1000_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13(lean_object* v_fn_1003_, lean_object* v_e_1004_, lean_object* v___y_1005_, lean_object* v___y_1006_, lean_object* v___y_1007_, lean_object* v___y_1008_, lean_object* v___y_1009_, lean_object* v___y_1010_){
_start:
{
lean_object* v___x_1012_; lean_object* v___x_1013_; 
v___x_1012_ = ((lean_object*)(l_Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13___closed__0));
v___x_1013_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23(v_fn_1003_, v___x_1012_, v_e_1004_, v___y_1005_, v___y_1006_, v___y_1007_, v___y_1008_, v___y_1009_, v___y_1010_);
return v___x_1013_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14_spec__25___lam__0(lean_object* v_fvars_1014_, lean_object* v_fn_1015_, lean_object* v_body_1016_, lean_object* v_x_1017_, lean_object* v___y_1018_, lean_object* v___y_1019_, lean_object* v___y_1020_, lean_object* v___y_1021_, lean_object* v___y_1022_, lean_object* v___y_1023_){
_start:
{
lean_object* v___x_1025_; lean_object* v___x_1026_; 
v___x_1025_ = lean_array_push(v_fvars_1014_, v_x_1017_);
v___x_1026_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14_spec__25(v_fn_1015_, v___x_1025_, v_body_1016_, v___y_1018_, v___y_1019_, v___y_1020_, v___y_1021_, v___y_1022_, v___y_1023_);
return v___x_1026_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14_spec__25___lam__0___boxed(lean_object* v_fvars_1027_, lean_object* v_fn_1028_, lean_object* v_body_1029_, lean_object* v_x_1030_, lean_object* v___y_1031_, lean_object* v___y_1032_, lean_object* v___y_1033_, lean_object* v___y_1034_, lean_object* v___y_1035_, lean_object* v___y_1036_, lean_object* v___y_1037_){
_start:
{
lean_object* v_res_1038_; 
v_res_1038_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14_spec__25___lam__0(v_fvars_1027_, v_fn_1028_, v_body_1029_, v_x_1030_, v___y_1031_, v___y_1032_, v___y_1033_, v___y_1034_, v___y_1035_, v___y_1036_);
lean_dec(v___y_1036_);
lean_dec_ref(v___y_1035_);
lean_dec(v___y_1034_);
lean_dec_ref(v___y_1033_);
lean_dec(v___y_1032_);
lean_dec(v___y_1031_);
return v_res_1038_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14_spec__25(lean_object* v_fn_1039_, lean_object* v_fvars_1040_, lean_object* v_a_1041_, lean_object* v___y_1042_, lean_object* v___y_1043_, lean_object* v___y_1044_, lean_object* v___y_1045_, lean_object* v___y_1046_, lean_object* v___y_1047_){
_start:
{
if (lean_obj_tag(v_a_1041_) == 6)
{
lean_object* v_binderName_1049_; lean_object* v_binderType_1050_; lean_object* v_body_1051_; uint8_t v_binderInfo_1052_; lean_object* v___f_1053_; lean_object* v_d_1054_; lean_object* v___x_1055_; 
v_binderName_1049_ = lean_ctor_get(v_a_1041_, 0);
lean_inc(v_binderName_1049_);
v_binderType_1050_ = lean_ctor_get(v_a_1041_, 1);
lean_inc_ref(v_binderType_1050_);
v_body_1051_ = lean_ctor_get(v_a_1041_, 2);
lean_inc_ref(v_body_1051_);
v_binderInfo_1052_ = lean_ctor_get_uint8(v_a_1041_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_a_1041_, 3);
lean_inc_ref(v_fn_1039_);
lean_inc_ref(v_fvars_1040_);
v___f_1053_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14_spec__25___lam__0___boxed), 11, 3);
lean_closure_set(v___f_1053_, 0, v_fvars_1040_);
lean_closure_set(v___f_1053_, 1, v_fn_1039_);
lean_closure_set(v___f_1053_, 2, v_body_1051_);
v_d_1054_ = lean_expr_instantiate_rev(v_binderType_1050_, v_fvars_1040_);
lean_dec_ref(v_fvars_1040_);
lean_dec_ref(v_binderType_1050_);
lean_inc_ref(v_d_1054_);
v___x_1055_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8(v_fn_1039_, v_d_1054_, v___y_1042_, v___y_1043_, v___y_1044_, v___y_1045_, v___y_1046_, v___y_1047_);
if (lean_obj_tag(v___x_1055_) == 0)
{
uint8_t v___x_1056_; lean_object* v___x_1057_; 
lean_dec_ref_known(v___x_1055_, 1);
v___x_1056_ = 0;
v___x_1057_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23_spec__25___redArg(v_binderName_1049_, v_binderInfo_1052_, v_d_1054_, v___f_1053_, v___x_1056_, v___y_1042_, v___y_1043_, v___y_1044_, v___y_1045_, v___y_1046_, v___y_1047_);
return v___x_1057_;
}
else
{
lean_dec_ref(v_d_1054_);
lean_dec_ref(v___f_1053_);
lean_dec(v_binderName_1049_);
return v___x_1055_;
}
}
else
{
lean_object* v___x_1058_; lean_object* v___x_1059_; 
v___x_1058_ = lean_expr_instantiate_rev(v_a_1041_, v_fvars_1040_);
lean_dec_ref(v_fvars_1040_);
lean_dec_ref(v_a_1041_);
v___x_1059_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8(v_fn_1039_, v___x_1058_, v___y_1042_, v___y_1043_, v___y_1044_, v___y_1045_, v___y_1046_, v___y_1047_);
return v___x_1059_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14(lean_object* v_fn_1060_, lean_object* v_e_1061_, lean_object* v___y_1062_, lean_object* v___y_1063_, lean_object* v___y_1064_, lean_object* v___y_1065_, lean_object* v___y_1066_, lean_object* v___y_1067_){
_start:
{
lean_object* v___x_1069_; lean_object* v___x_1070_; 
v___x_1069_ = ((lean_object*)(l_Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13___closed__0));
v___x_1070_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14_spec__25(v_fn_1060_, v___x_1069_, v_e_1061_, v___y_1062_, v___y_1063_, v___y_1064_, v___y_1065_, v___y_1066_, v___y_1067_);
return v___x_1070_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27___lam__0(lean_object* v_fvars_1071_, lean_object* v_fn_1072_, lean_object* v_body_1073_, lean_object* v_x_1074_, lean_object* v___y_1075_, lean_object* v___y_1076_, lean_object* v___y_1077_, lean_object* v___y_1078_, lean_object* v___y_1079_, lean_object* v___y_1080_){
_start:
{
lean_object* v___x_1082_; lean_object* v___x_1083_; 
v___x_1082_ = lean_array_push(v_fvars_1071_, v_x_1074_);
v___x_1083_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27(v_fn_1072_, v___x_1082_, v_body_1073_, v___y_1075_, v___y_1076_, v___y_1077_, v___y_1078_, v___y_1079_, v___y_1080_);
return v___x_1083_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27___lam__0___boxed(lean_object* v_fvars_1084_, lean_object* v_fn_1085_, lean_object* v_body_1086_, lean_object* v_x_1087_, lean_object* v___y_1088_, lean_object* v___y_1089_, lean_object* v___y_1090_, lean_object* v___y_1091_, lean_object* v___y_1092_, lean_object* v___y_1093_, lean_object* v___y_1094_){
_start:
{
lean_object* v_res_1095_; 
v_res_1095_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27___lam__0(v_fvars_1084_, v_fn_1085_, v_body_1086_, v_x_1087_, v___y_1088_, v___y_1089_, v___y_1090_, v___y_1091_, v___y_1092_, v___y_1093_);
lean_dec(v___y_1093_);
lean_dec_ref(v___y_1092_);
lean_dec(v___y_1091_);
lean_dec_ref(v___y_1090_);
lean_dec(v___y_1089_);
lean_dec(v___y_1088_);
return v_res_1095_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27(lean_object* v_fn_1096_, lean_object* v_fvars_1097_, lean_object* v_a_1098_, lean_object* v___y_1099_, lean_object* v___y_1100_, lean_object* v___y_1101_, lean_object* v___y_1102_, lean_object* v___y_1103_, lean_object* v___y_1104_){
_start:
{
if (lean_obj_tag(v_a_1098_) == 8)
{
lean_object* v_declName_1106_; lean_object* v_type_1107_; lean_object* v_value_1108_; lean_object* v_body_1109_; lean_object* v___f_1110_; lean_object* v_d_1111_; lean_object* v_v_1112_; lean_object* v___x_1113_; 
v_declName_1106_ = lean_ctor_get(v_a_1098_, 0);
lean_inc(v_declName_1106_);
v_type_1107_ = lean_ctor_get(v_a_1098_, 1);
lean_inc_ref(v_type_1107_);
v_value_1108_ = lean_ctor_get(v_a_1098_, 2);
lean_inc_ref(v_value_1108_);
v_body_1109_ = lean_ctor_get(v_a_1098_, 3);
lean_inc_ref(v_body_1109_);
lean_dec_ref_known(v_a_1098_, 4);
lean_inc_ref_n(v_fn_1096_, 2);
lean_inc_ref(v_fvars_1097_);
v___f_1110_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27___lam__0___boxed), 11, 3);
lean_closure_set(v___f_1110_, 0, v_fvars_1097_);
lean_closure_set(v___f_1110_, 1, v_fn_1096_);
lean_closure_set(v___f_1110_, 2, v_body_1109_);
v_d_1111_ = lean_expr_instantiate_rev(v_type_1107_, v_fvars_1097_);
lean_dec_ref(v_type_1107_);
v_v_1112_ = lean_expr_instantiate_rev(v_value_1108_, v_fvars_1097_);
lean_dec_ref(v_fvars_1097_);
lean_dec_ref(v_value_1108_);
lean_inc_ref(v_d_1111_);
v___x_1113_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8(v_fn_1096_, v_d_1111_, v___y_1099_, v___y_1100_, v___y_1101_, v___y_1102_, v___y_1103_, v___y_1104_);
if (lean_obj_tag(v___x_1113_) == 0)
{
lean_object* v___x_1114_; 
lean_dec_ref_known(v___x_1113_, 1);
lean_inc_ref(v_v_1112_);
v___x_1114_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8(v_fn_1096_, v_v_1112_, v___y_1099_, v___y_1100_, v___y_1101_, v___y_1102_, v___y_1103_, v___y_1104_);
if (lean_obj_tag(v___x_1114_) == 0)
{
uint8_t v___x_1115_; uint8_t v___x_1116_; lean_object* v___x_1117_; 
lean_dec_ref_known(v___x_1114_, 1);
v___x_1115_ = 0;
v___x_1116_ = 0;
v___x_1117_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27_spec__30___redArg(v_declName_1106_, v_d_1111_, v_v_1112_, v___f_1110_, v___x_1115_, v___x_1116_, v___y_1099_, v___y_1100_, v___y_1101_, v___y_1102_, v___y_1103_, v___y_1104_);
return v___x_1117_;
}
else
{
lean_dec_ref(v_v_1112_);
lean_dec_ref(v_d_1111_);
lean_dec_ref(v___f_1110_);
lean_dec(v_declName_1106_);
return v___x_1114_;
}
}
else
{
lean_dec_ref(v_v_1112_);
lean_dec_ref(v_d_1111_);
lean_dec_ref(v___f_1110_);
lean_dec(v_declName_1106_);
lean_dec_ref(v_fn_1096_);
return v___x_1113_;
}
}
else
{
lean_object* v___x_1118_; lean_object* v___x_1119_; 
v___x_1118_ = lean_expr_instantiate_rev(v_a_1098_, v_fvars_1097_);
lean_dec_ref(v_fvars_1097_);
lean_dec_ref(v_a_1098_);
v___x_1119_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8(v_fn_1096_, v___x_1118_, v___y_1099_, v___y_1100_, v___y_1101_, v___y_1102_, v___y_1103_, v___y_1104_);
return v___x_1119_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15(lean_object* v_fn_1120_, lean_object* v_e_1121_, lean_object* v___y_1122_, lean_object* v___y_1123_, lean_object* v___y_1124_, lean_object* v___y_1125_, lean_object* v___y_1126_, lean_object* v___y_1127_){
_start:
{
lean_object* v___x_1129_; lean_object* v___x_1130_; 
v___x_1129_ = ((lean_object*)(l_Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13___closed__0));
v___x_1130_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27(v_fn_1120_, v___x_1129_, v_e_1121_, v___y_1122_, v___y_1123_, v___y_1124_, v___y_1125_, v___y_1126_, v___y_1127_);
return v___x_1130_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8(lean_object* v_fn_1131_, lean_object* v_e_1132_, lean_object* v_a_1133_, lean_object* v___y_1134_, lean_object* v___y_1135_, lean_object* v___y_1136_, lean_object* v___y_1137_, lean_object* v___y_1138_){
_start:
{
lean_object* v_a_1141_; lean_object* v___y_1153_; lean_object* v___x_1155_; lean_object* v___x_1156_; 
lean_inc(v_a_1133_);
v___x_1155_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_1155_, 0, lean_box(0));
lean_closure_set(v___x_1155_, 1, lean_box(0));
lean_closure_set(v___x_1155_, 2, v_a_1133_);
v___x_1156_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8___lam__0(lean_box(0), v___x_1155_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_, v___y_1138_);
if (lean_obj_tag(v___x_1156_) == 0)
{
lean_object* v_a_1157_; lean_object* v___x_1159_; uint8_t v_isShared_1160_; uint8_t v_isSharedCheck_1190_; 
v_a_1157_ = lean_ctor_get(v___x_1156_, 0);
v_isSharedCheck_1190_ = !lean_is_exclusive(v___x_1156_);
if (v_isSharedCheck_1190_ == 0)
{
v___x_1159_ = v___x_1156_;
v_isShared_1160_ = v_isSharedCheck_1190_;
goto v_resetjp_1158_;
}
else
{
lean_inc(v_a_1157_);
lean_dec(v___x_1156_);
v___x_1159_ = lean_box(0);
v_isShared_1160_ = v_isSharedCheck_1190_;
goto v_resetjp_1158_;
}
v_resetjp_1158_:
{
lean_object* v___x_1161_; 
v___x_1161_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11___redArg(v_a_1157_, v_e_1132_);
lean_dec(v_a_1157_);
if (lean_obj_tag(v___x_1161_) == 0)
{
lean_object* v___x_1162_; 
lean_del_object(v___x_1159_);
lean_inc_ref(v_fn_1131_);
lean_inc(v___y_1138_);
lean_inc_ref(v___y_1137_);
lean_inc(v___y_1136_);
lean_inc_ref(v___y_1135_);
lean_inc(v___y_1134_);
lean_inc_ref(v_e_1132_);
v___x_1162_ = lean_apply_7(v_fn_1131_, v_e_1132_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_, v___y_1138_, lean_box(0));
if (lean_obj_tag(v___x_1162_) == 0)
{
lean_object* v_a_1163_; uint8_t v___x_1164_; 
v_a_1163_ = lean_ctor_get(v___x_1162_, 0);
lean_inc(v_a_1163_);
lean_dec_ref_known(v___x_1162_, 1);
v___x_1164_ = lean_unbox(v_a_1163_);
lean_dec(v_a_1163_);
if (v___x_1164_ == 0)
{
lean_object* v___x_1165_; 
lean_dec_ref(v_fn_1131_);
v___x_1165_ = lean_box(0);
v_a_1141_ = v___x_1165_;
goto v___jp_1140_;
}
else
{
switch(lean_obj_tag(v_e_1132_))
{
case 7:
{
lean_object* v___x_1166_; 
lean_inc_ref(v_e_1132_);
v___x_1166_ = l_Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13(v_fn_1131_, v_e_1132_, v_a_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_, v___y_1138_);
v___y_1153_ = v___x_1166_;
goto v___jp_1152_;
}
case 6:
{
lean_object* v___x_1167_; 
lean_inc_ref(v_e_1132_);
v___x_1167_ = l_Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14(v_fn_1131_, v_e_1132_, v_a_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_, v___y_1138_);
v___y_1153_ = v___x_1167_;
goto v___jp_1152_;
}
case 8:
{
lean_object* v___x_1168_; 
lean_inc_ref(v_e_1132_);
v___x_1168_ = l_Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15(v_fn_1131_, v_e_1132_, v_a_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_, v___y_1138_);
v___y_1153_ = v___x_1168_;
goto v___jp_1152_;
}
case 5:
{
lean_object* v_fn_1169_; lean_object* v_arg_1170_; lean_object* v___x_1171_; 
v_fn_1169_ = lean_ctor_get(v_e_1132_, 0);
v_arg_1170_ = lean_ctor_get(v_e_1132_, 1);
lean_inc_ref(v_fn_1169_);
lean_inc_ref(v_fn_1131_);
v___x_1171_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8(v_fn_1131_, v_fn_1169_, v_a_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_, v___y_1138_);
if (lean_obj_tag(v___x_1171_) == 0)
{
lean_object* v___x_1172_; 
lean_dec_ref_known(v___x_1171_, 1);
lean_inc_ref(v_arg_1170_);
v___x_1172_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8(v_fn_1131_, v_arg_1170_, v_a_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_, v___y_1138_);
v___y_1153_ = v___x_1172_;
goto v___jp_1152_;
}
else
{
lean_dec_ref_known(v_e_1132_, 2);
lean_dec_ref(v_fn_1131_);
return v___x_1171_;
}
}
case 10:
{
lean_object* v_expr_1173_; lean_object* v___x_1174_; 
v_expr_1173_ = lean_ctor_get(v_e_1132_, 1);
lean_inc_ref(v_expr_1173_);
v___x_1174_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8(v_fn_1131_, v_expr_1173_, v_a_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_, v___y_1138_);
v___y_1153_ = v___x_1174_;
goto v___jp_1152_;
}
case 11:
{
lean_object* v_struct_1175_; lean_object* v___x_1176_; 
v_struct_1175_ = lean_ctor_get(v_e_1132_, 2);
lean_inc_ref(v_struct_1175_);
v___x_1176_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8(v_fn_1131_, v_struct_1175_, v_a_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_, v___y_1138_);
v___y_1153_ = v___x_1176_;
goto v___jp_1152_;
}
default: 
{
lean_object* v___x_1177_; 
lean_dec_ref(v_fn_1131_);
v___x_1177_ = lean_box(0);
v_a_1141_ = v___x_1177_;
goto v___jp_1140_;
}
}
}
}
else
{
lean_object* v_a_1178_; lean_object* v___x_1180_; uint8_t v_isShared_1181_; uint8_t v_isSharedCheck_1185_; 
lean_dec_ref(v_e_1132_);
lean_dec_ref(v_fn_1131_);
v_a_1178_ = lean_ctor_get(v___x_1162_, 0);
v_isSharedCheck_1185_ = !lean_is_exclusive(v___x_1162_);
if (v_isSharedCheck_1185_ == 0)
{
v___x_1180_ = v___x_1162_;
v_isShared_1181_ = v_isSharedCheck_1185_;
goto v_resetjp_1179_;
}
else
{
lean_inc(v_a_1178_);
lean_dec(v___x_1162_);
v___x_1180_ = lean_box(0);
v_isShared_1181_ = v_isSharedCheck_1185_;
goto v_resetjp_1179_;
}
v_resetjp_1179_:
{
lean_object* v___x_1183_; 
if (v_isShared_1181_ == 0)
{
v___x_1183_ = v___x_1180_;
goto v_reusejp_1182_;
}
else
{
lean_object* v_reuseFailAlloc_1184_; 
v_reuseFailAlloc_1184_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1184_, 0, v_a_1178_);
v___x_1183_ = v_reuseFailAlloc_1184_;
goto v_reusejp_1182_;
}
v_reusejp_1182_:
{
return v___x_1183_;
}
}
}
}
else
{
lean_object* v_val_1186_; lean_object* v___x_1188_; 
lean_dec_ref(v_e_1132_);
lean_dec_ref(v_fn_1131_);
v_val_1186_ = lean_ctor_get(v___x_1161_, 0);
lean_inc(v_val_1186_);
lean_dec_ref_known(v___x_1161_, 1);
if (v_isShared_1160_ == 0)
{
lean_ctor_set(v___x_1159_, 0, v_val_1186_);
v___x_1188_ = v___x_1159_;
goto v_reusejp_1187_;
}
else
{
lean_object* v_reuseFailAlloc_1189_; 
v_reuseFailAlloc_1189_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1189_, 0, v_val_1186_);
v___x_1188_ = v_reuseFailAlloc_1189_;
goto v_reusejp_1187_;
}
v_reusejp_1187_:
{
return v___x_1188_;
}
}
}
}
else
{
lean_object* v_a_1191_; lean_object* v___x_1193_; uint8_t v_isShared_1194_; uint8_t v_isSharedCheck_1198_; 
lean_dec_ref(v_e_1132_);
lean_dec_ref(v_fn_1131_);
v_a_1191_ = lean_ctor_get(v___x_1156_, 0);
v_isSharedCheck_1198_ = !lean_is_exclusive(v___x_1156_);
if (v_isSharedCheck_1198_ == 0)
{
v___x_1193_ = v___x_1156_;
v_isShared_1194_ = v_isSharedCheck_1198_;
goto v_resetjp_1192_;
}
else
{
lean_inc(v_a_1191_);
lean_dec(v___x_1156_);
v___x_1193_ = lean_box(0);
v_isShared_1194_ = v_isSharedCheck_1198_;
goto v_resetjp_1192_;
}
v_resetjp_1192_:
{
lean_object* v___x_1196_; 
if (v_isShared_1194_ == 0)
{
v___x_1196_ = v___x_1193_;
goto v_reusejp_1195_;
}
else
{
lean_object* v_reuseFailAlloc_1197_; 
v_reuseFailAlloc_1197_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1197_, 0, v_a_1191_);
v___x_1196_ = v_reuseFailAlloc_1197_;
goto v_reusejp_1195_;
}
v_reusejp_1195_:
{
return v___x_1196_;
}
}
}
v___jp_1140_:
{
lean_object* v___f_1142_; lean_object* v___x_1143_; 
lean_inc(v_a_1133_);
v___f_1142_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8___lam__1___boxed), 4, 3);
lean_closure_set(v___f_1142_, 0, v_a_1133_);
lean_closure_set(v___f_1142_, 1, v_e_1132_);
lean_closure_set(v___f_1142_, 2, v_a_1141_);
v___x_1143_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8___lam__0(lean_box(0), v___f_1142_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_, v___y_1138_);
if (lean_obj_tag(v___x_1143_) == 0)
{
lean_object* v___x_1145_; uint8_t v_isShared_1146_; uint8_t v_isSharedCheck_1150_; 
v_isSharedCheck_1150_ = !lean_is_exclusive(v___x_1143_);
if (v_isSharedCheck_1150_ == 0)
{
lean_object* v_unused_1151_; 
v_unused_1151_ = lean_ctor_get(v___x_1143_, 0);
lean_dec(v_unused_1151_);
v___x_1145_ = v___x_1143_;
v_isShared_1146_ = v_isSharedCheck_1150_;
goto v_resetjp_1144_;
}
else
{
lean_dec(v___x_1143_);
v___x_1145_ = lean_box(0);
v_isShared_1146_ = v_isSharedCheck_1150_;
goto v_resetjp_1144_;
}
v_resetjp_1144_:
{
lean_object* v___x_1148_; 
if (v_isShared_1146_ == 0)
{
lean_ctor_set(v___x_1145_, 0, v_a_1141_);
v___x_1148_ = v___x_1145_;
goto v_reusejp_1147_;
}
else
{
lean_object* v_reuseFailAlloc_1149_; 
v_reuseFailAlloc_1149_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1149_, 0, v_a_1141_);
v___x_1148_ = v_reuseFailAlloc_1149_;
goto v_reusejp_1147_;
}
v_reusejp_1147_:
{
return v___x_1148_;
}
}
}
else
{
return v___x_1143_;
}
}
v___jp_1152_:
{
if (lean_obj_tag(v___y_1153_) == 0)
{
lean_object* v_a_1154_; 
v_a_1154_ = lean_ctor_get(v___y_1153_, 0);
lean_inc(v_a_1154_);
lean_dec_ref_known(v___y_1153_, 1);
v_a_1141_ = v_a_1154_;
goto v___jp_1140_;
}
else
{
lean_dec_ref(v_e_1132_);
return v___y_1153_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23(lean_object* v_fn_1199_, lean_object* v_fvars_1200_, lean_object* v_a_1201_, lean_object* v___y_1202_, lean_object* v___y_1203_, lean_object* v___y_1204_, lean_object* v___y_1205_, lean_object* v___y_1206_, lean_object* v___y_1207_){
_start:
{
if (lean_obj_tag(v_a_1201_) == 7)
{
lean_object* v_binderName_1209_; lean_object* v_binderType_1210_; lean_object* v_body_1211_; uint8_t v_binderInfo_1212_; lean_object* v___f_1213_; lean_object* v_d_1214_; lean_object* v___x_1215_; 
v_binderName_1209_ = lean_ctor_get(v_a_1201_, 0);
lean_inc(v_binderName_1209_);
v_binderType_1210_ = lean_ctor_get(v_a_1201_, 1);
lean_inc_ref(v_binderType_1210_);
v_body_1211_ = lean_ctor_get(v_a_1201_, 2);
lean_inc_ref(v_body_1211_);
v_binderInfo_1212_ = lean_ctor_get_uint8(v_a_1201_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_a_1201_, 3);
lean_inc_ref(v_fn_1199_);
lean_inc_ref(v_fvars_1200_);
v___f_1213_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23___lam__0___boxed), 11, 3);
lean_closure_set(v___f_1213_, 0, v_fvars_1200_);
lean_closure_set(v___f_1213_, 1, v_fn_1199_);
lean_closure_set(v___f_1213_, 2, v_body_1211_);
v_d_1214_ = lean_expr_instantiate_rev(v_binderType_1210_, v_fvars_1200_);
lean_dec_ref(v_fvars_1200_);
lean_dec_ref(v_binderType_1210_);
lean_inc_ref(v_d_1214_);
v___x_1215_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8(v_fn_1199_, v_d_1214_, v___y_1202_, v___y_1203_, v___y_1204_, v___y_1205_, v___y_1206_, v___y_1207_);
if (lean_obj_tag(v___x_1215_) == 0)
{
uint8_t v___x_1216_; lean_object* v___x_1217_; 
lean_dec_ref_known(v___x_1215_, 1);
v___x_1216_ = 0;
v___x_1217_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23_spec__25___redArg(v_binderName_1209_, v_binderInfo_1212_, v_d_1214_, v___f_1213_, v___x_1216_, v___y_1202_, v___y_1203_, v___y_1204_, v___y_1205_, v___y_1206_, v___y_1207_);
return v___x_1217_;
}
else
{
lean_dec_ref(v_d_1214_);
lean_dec_ref(v___f_1213_);
lean_dec(v_binderName_1209_);
return v___x_1215_;
}
}
else
{
lean_object* v___x_1218_; lean_object* v___x_1219_; 
v___x_1218_ = lean_expr_instantiate_rev(v_a_1201_, v_fvars_1200_);
lean_dec_ref(v_fvars_1200_);
lean_dec_ref(v_a_1201_);
v___x_1219_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8(v_fn_1199_, v___x_1218_, v___y_1202_, v___y_1203_, v___y_1204_, v___y_1205_, v___y_1206_, v___y_1207_);
return v___x_1219_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23___lam__0(lean_object* v_fvars_1220_, lean_object* v_fn_1221_, lean_object* v_body_1222_, lean_object* v_x_1223_, lean_object* v___y_1224_, lean_object* v___y_1225_, lean_object* v___y_1226_, lean_object* v___y_1227_, lean_object* v___y_1228_, lean_object* v___y_1229_){
_start:
{
lean_object* v___x_1231_; lean_object* v___x_1232_; 
v___x_1231_ = lean_array_push(v_fvars_1220_, v_x_1223_);
v___x_1232_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23(v_fn_1221_, v___x_1231_, v_body_1222_, v___y_1224_, v___y_1225_, v___y_1226_, v___y_1227_, v___y_1228_, v___y_1229_);
return v___x_1232_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13___boxed(lean_object* v_fn_1233_, lean_object* v_e_1234_, lean_object* v___y_1235_, lean_object* v___y_1236_, lean_object* v___y_1237_, lean_object* v___y_1238_, lean_object* v___y_1239_, lean_object* v___y_1240_, lean_object* v___y_1241_){
_start:
{
lean_object* v_res_1242_; 
v_res_1242_ = l_Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13(v_fn_1233_, v_e_1234_, v___y_1235_, v___y_1236_, v___y_1237_, v___y_1238_, v___y_1239_, v___y_1240_);
lean_dec(v___y_1240_);
lean_dec_ref(v___y_1239_);
lean_dec(v___y_1238_);
lean_dec_ref(v___y_1237_);
lean_dec(v___y_1236_);
lean_dec(v___y_1235_);
return v_res_1242_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14___boxed(lean_object* v_fn_1243_, lean_object* v_e_1244_, lean_object* v___y_1245_, lean_object* v___y_1246_, lean_object* v___y_1247_, lean_object* v___y_1248_, lean_object* v___y_1249_, lean_object* v___y_1250_, lean_object* v___y_1251_){
_start:
{
lean_object* v_res_1252_; 
v_res_1252_ = l_Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14(v_fn_1243_, v_e_1244_, v___y_1245_, v___y_1246_, v___y_1247_, v___y_1248_, v___y_1249_, v___y_1250_);
lean_dec(v___y_1250_);
lean_dec_ref(v___y_1249_);
lean_dec(v___y_1248_);
lean_dec_ref(v___y_1247_);
lean_dec(v___y_1246_);
lean_dec(v___y_1245_);
return v_res_1252_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15___boxed(lean_object* v_fn_1253_, lean_object* v_e_1254_, lean_object* v___y_1255_, lean_object* v___y_1256_, lean_object* v___y_1257_, lean_object* v___y_1258_, lean_object* v___y_1259_, lean_object* v___y_1260_, lean_object* v___y_1261_){
_start:
{
lean_object* v_res_1262_; 
v_res_1262_ = l_Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15(v_fn_1253_, v_e_1254_, v___y_1255_, v___y_1256_, v___y_1257_, v___y_1258_, v___y_1259_, v___y_1260_);
lean_dec(v___y_1260_);
lean_dec_ref(v___y_1259_);
lean_dec(v___y_1258_);
lean_dec_ref(v___y_1257_);
lean_dec(v___y_1256_);
lean_dec(v___y_1255_);
return v_res_1262_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23___boxed(lean_object* v_fn_1263_, lean_object* v_fvars_1264_, lean_object* v_a_1265_, lean_object* v___y_1266_, lean_object* v___y_1267_, lean_object* v___y_1268_, lean_object* v___y_1269_, lean_object* v___y_1270_, lean_object* v___y_1271_, lean_object* v___y_1272_){
_start:
{
lean_object* v_res_1273_; 
v_res_1273_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23(v_fn_1263_, v_fvars_1264_, v_a_1265_, v___y_1266_, v___y_1267_, v___y_1268_, v___y_1269_, v___y_1270_, v___y_1271_);
lean_dec(v___y_1271_);
lean_dec_ref(v___y_1270_);
lean_dec(v___y_1269_);
lean_dec_ref(v___y_1268_);
lean_dec(v___y_1267_);
lean_dec(v___y_1266_);
return v_res_1273_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14_spec__25___boxed(lean_object* v_fn_1274_, lean_object* v_fvars_1275_, lean_object* v_a_1276_, lean_object* v___y_1277_, lean_object* v___y_1278_, lean_object* v___y_1279_, lean_object* v___y_1280_, lean_object* v___y_1281_, lean_object* v___y_1282_, lean_object* v___y_1283_){
_start:
{
lean_object* v_res_1284_; 
v_res_1284_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14_spec__25(v_fn_1274_, v_fvars_1275_, v_a_1276_, v___y_1277_, v___y_1278_, v___y_1279_, v___y_1280_, v___y_1281_, v___y_1282_);
lean_dec(v___y_1282_);
lean_dec_ref(v___y_1281_);
lean_dec(v___y_1280_);
lean_dec_ref(v___y_1279_);
lean_dec(v___y_1278_);
lean_dec(v___y_1277_);
return v_res_1284_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27___boxed(lean_object* v_fn_1285_, lean_object* v_fvars_1286_, lean_object* v_a_1287_, lean_object* v___y_1288_, lean_object* v___y_1289_, lean_object* v___y_1290_, lean_object* v___y_1291_, lean_object* v___y_1292_, lean_object* v___y_1293_, lean_object* v___y_1294_){
_start:
{
lean_object* v_res_1295_; 
v_res_1295_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27(v_fn_1285_, v_fvars_1286_, v_a_1287_, v___y_1288_, v___y_1289_, v___y_1290_, v___y_1291_, v___y_1292_, v___y_1293_);
lean_dec(v___y_1293_);
lean_dec_ref(v___y_1292_);
lean_dec(v___y_1291_);
lean_dec_ref(v___y_1290_);
lean_dec(v___y_1289_);
lean_dec(v___y_1288_);
return v_res_1295_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8___boxed(lean_object* v_fn_1296_, lean_object* v_e_1297_, lean_object* v_a_1298_, lean_object* v___y_1299_, lean_object* v___y_1300_, lean_object* v___y_1301_, lean_object* v___y_1302_, lean_object* v___y_1303_, lean_object* v___y_1304_){
_start:
{
lean_object* v_res_1305_; 
v_res_1305_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8(v_fn_1296_, v_e_1297_, v_a_1298_, v___y_1299_, v___y_1300_, v___y_1301_, v___y_1302_, v___y_1303_);
lean_dec(v___y_1303_);
lean_dec_ref(v___y_1302_);
lean_dec(v___y_1301_);
lean_dec_ref(v___y_1300_);
lean_dec(v___y_1299_);
lean_dec(v_a_1298_);
return v_res_1305_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___lam__0(lean_object* v_00_u03b1_1306_, lean_object* v_x_1307_, lean_object* v___y_1308_, lean_object* v___y_1309_, lean_object* v___y_1310_, lean_object* v___y_1311_, lean_object* v___y_1312_){
_start:
{
lean_object* v___x_1314_; lean_object* v___x_1315_; 
v___x_1314_ = lean_apply_1(v_x_1307_, lean_box(0));
v___x_1315_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1315_, 0, v___x_1314_);
return v___x_1315_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___lam__0___boxed(lean_object* v_00_u03b1_1316_, lean_object* v_x_1317_, lean_object* v___y_1318_, lean_object* v___y_1319_, lean_object* v___y_1320_, lean_object* v___y_1321_, lean_object* v___y_1322_, lean_object* v___y_1323_){
_start:
{
lean_object* v_res_1324_; 
v_res_1324_ = l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___lam__0(v_00_u03b1_1316_, v_x_1317_, v___y_1318_, v___y_1319_, v___y_1320_, v___y_1321_, v___y_1322_);
lean_dec(v___y_1322_);
lean_dec_ref(v___y_1321_);
lean_dec(v___y_1320_);
lean_dec_ref(v___y_1319_);
lean_dec(v___y_1318_);
return v_res_1324_;
}
}
static lean_object* _init_l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___closed__0(void){
_start:
{
lean_object* v___x_1325_; lean_object* v___x_1326_; lean_object* v___x_1327_; 
v___x_1325_ = lean_box(0);
v___x_1326_ = lean_unsigned_to_nat(16u);
v___x_1327_ = lean_mk_array(v___x_1326_, v___x_1325_);
return v___x_1327_;
}
}
static lean_object* _init_l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___closed__1(void){
_start:
{
lean_object* v___x_1328_; lean_object* v___x_1329_; lean_object* v___x_1330_; 
v___x_1328_ = lean_obj_once(&l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___closed__0, &l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___closed__0_once, _init_l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___closed__0);
v___x_1329_ = lean_unsigned_to_nat(0u);
v___x_1330_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1330_, 0, v___x_1329_);
lean_ctor_set(v___x_1330_, 1, v___x_1328_);
return v___x_1330_;
}
}
static lean_object* _init_l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___closed__2(void){
_start:
{
lean_object* v___x_1331_; lean_object* v___x_1332_; 
v___x_1331_ = lean_obj_once(&l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___closed__1, &l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___closed__1_once, _init_l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___closed__1);
v___x_1332_ = lean_alloc_closure((void*)(l_ST_Prim_mkRef___boxed), 4, 3);
lean_closure_set(v___x_1332_, 0, lean_box(0));
lean_closure_set(v___x_1332_, 1, lean_box(0));
lean_closure_set(v___x_1332_, 2, v___x_1331_);
return v___x_1332_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5(lean_object* v_input_1333_, lean_object* v_fn_1334_, lean_object* v___y_1335_, lean_object* v___y_1336_, lean_object* v___y_1337_, lean_object* v___y_1338_, lean_object* v___y_1339_){
_start:
{
lean_object* v___x_1341_; lean_object* v___x_1342_; lean_object* v_a_1343_; lean_object* v___x_1344_; 
v___x_1341_ = lean_obj_once(&l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___closed__2, &l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___closed__2_once, _init_l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___closed__2);
v___x_1342_ = l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___lam__0(lean_box(0), v___x_1341_, v___y_1335_, v___y_1336_, v___y_1337_, v___y_1338_, v___y_1339_);
v_a_1343_ = lean_ctor_get(v___x_1342_, 0);
lean_inc(v_a_1343_);
lean_dec_ref(v___x_1342_);
v___x_1344_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8(v_fn_1334_, v_input_1333_, v_a_1343_, v___y_1335_, v___y_1336_, v___y_1337_, v___y_1338_, v___y_1339_);
if (lean_obj_tag(v___x_1344_) == 0)
{
lean_object* v_a_1345_; lean_object* v___x_1346_; lean_object* v___x_1347_; lean_object* v___x_1349_; uint8_t v_isShared_1350_; uint8_t v_isSharedCheck_1354_; 
v_a_1345_ = lean_ctor_get(v___x_1344_, 0);
lean_inc(v_a_1345_);
lean_dec_ref_known(v___x_1344_, 1);
v___x_1346_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_1346_, 0, lean_box(0));
lean_closure_set(v___x_1346_, 1, lean_box(0));
lean_closure_set(v___x_1346_, 2, v_a_1343_);
v___x_1347_ = l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___lam__0(lean_box(0), v___x_1346_, v___y_1335_, v___y_1336_, v___y_1337_, v___y_1338_, v___y_1339_);
v_isSharedCheck_1354_ = !lean_is_exclusive(v___x_1347_);
if (v_isSharedCheck_1354_ == 0)
{
lean_object* v_unused_1355_; 
v_unused_1355_ = lean_ctor_get(v___x_1347_, 0);
lean_dec(v_unused_1355_);
v___x_1349_ = v___x_1347_;
v_isShared_1350_ = v_isSharedCheck_1354_;
goto v_resetjp_1348_;
}
else
{
lean_dec(v___x_1347_);
v___x_1349_ = lean_box(0);
v_isShared_1350_ = v_isSharedCheck_1354_;
goto v_resetjp_1348_;
}
v_resetjp_1348_:
{
lean_object* v___x_1352_; 
if (v_isShared_1350_ == 0)
{
lean_ctor_set(v___x_1349_, 0, v_a_1345_);
v___x_1352_ = v___x_1349_;
goto v_reusejp_1351_;
}
else
{
lean_object* v_reuseFailAlloc_1353_; 
v_reuseFailAlloc_1353_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1353_, 0, v_a_1345_);
v___x_1352_ = v_reuseFailAlloc_1353_;
goto v_reusejp_1351_;
}
v_reusejp_1351_:
{
return v___x_1352_;
}
}
}
else
{
lean_dec(v_a_1343_);
return v___x_1344_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___boxed(lean_object* v_input_1356_, lean_object* v_fn_1357_, lean_object* v___y_1358_, lean_object* v___y_1359_, lean_object* v___y_1360_, lean_object* v___y_1361_, lean_object* v___y_1362_, lean_object* v___y_1363_){
_start:
{
lean_object* v_res_1364_; 
v_res_1364_ = l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5(v_input_1356_, v_fn_1357_, v___y_1358_, v___y_1359_, v___y_1360_, v___y_1361_, v___y_1362_);
lean_dec(v___y_1362_);
lean_dec_ref(v___y_1361_);
lean_dec(v___y_1360_);
lean_dec_ref(v___y_1359_);
lean_dec(v___y_1358_);
return v_res_1364_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4(lean_object* v_input_1365_, lean_object* v_fn_1366_, lean_object* v___y_1367_, lean_object* v___y_1368_, lean_object* v___y_1369_, lean_object* v___y_1370_, lean_object* v___y_1371_){
_start:
{
lean_object* v___f_1373_; lean_object* v___x_1374_; 
v___f_1373_ = lean_alloc_closure((void*)(l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4___lam__0___boxed), 8, 1);
lean_closure_set(v___f_1373_, 0, v_fn_1366_);
v___x_1374_ = l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5(v_input_1365_, v___f_1373_, v___y_1367_, v___y_1368_, v___y_1369_, v___y_1370_, v___y_1371_);
return v___x_1374_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4___boxed(lean_object* v_input_1375_, lean_object* v_fn_1376_, lean_object* v___y_1377_, lean_object* v___y_1378_, lean_object* v___y_1379_, lean_object* v___y_1380_, lean_object* v___y_1381_, lean_object* v___y_1382_){
_start:
{
lean_object* v_res_1383_; 
v_res_1383_ = l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4(v_input_1375_, v_fn_1376_, v___y_1377_, v___y_1378_, v___y_1379_, v___y_1380_, v___y_1381_);
lean_dec(v___y_1381_);
lean_dec_ref(v___y_1380_);
lean_dec(v___y_1379_);
lean_dec_ref(v___y_1378_);
lean_dec(v___y_1377_);
return v_res_1383_;
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5_spec__7(lean_object* v_fn_1384_, lean_object* v_x_1385_, lean_object* v_x_1386_, lean_object* v___y_1387_, lean_object* v___y_1388_, lean_object* v___y_1389_, lean_object* v___y_1390_, lean_object* v___y_1391_){
_start:
{
if (lean_obj_tag(v_x_1386_) == 0)
{
lean_object* v___x_1393_; 
lean_dec_ref(v_fn_1384_);
v___x_1393_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1393_, 0, v_x_1385_);
return v___x_1393_;
}
else
{
lean_object* v_head_1394_; lean_object* v_tail_1395_; lean_object* v_type_1396_; lean_object* v___x_1397_; 
v_head_1394_ = lean_ctor_get(v_x_1386_, 0);
lean_inc(v_head_1394_);
v_tail_1395_ = lean_ctor_get(v_x_1386_, 1);
lean_inc(v_tail_1395_);
lean_dec_ref_known(v_x_1386_, 2);
v_type_1396_ = lean_ctor_get(v_head_1394_, 1);
lean_inc_ref(v_type_1396_);
lean_dec(v_head_1394_);
lean_inc_ref(v_fn_1384_);
v___x_1397_ = l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4(v_type_1396_, v_fn_1384_, v___y_1387_, v___y_1388_, v___y_1389_, v___y_1390_, v___y_1391_);
if (lean_obj_tag(v___x_1397_) == 0)
{
lean_object* v_a_1398_; 
v_a_1398_ = lean_ctor_get(v___x_1397_, 0);
lean_inc(v_a_1398_);
lean_dec_ref_known(v___x_1397_, 1);
v_x_1385_ = v_a_1398_;
v_x_1386_ = v_tail_1395_;
goto _start;
}
else
{
lean_dec(v_tail_1395_);
lean_dec_ref(v_fn_1384_);
return v___x_1397_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5_spec__7___boxed(lean_object* v_fn_1400_, lean_object* v_x_1401_, lean_object* v_x_1402_, lean_object* v___y_1403_, lean_object* v___y_1404_, lean_object* v___y_1405_, lean_object* v___y_1406_, lean_object* v___y_1407_, lean_object* v___y_1408_){
_start:
{
lean_object* v_res_1409_; 
v_res_1409_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5_spec__7(v_fn_1400_, v_x_1401_, v_x_1402_, v___y_1403_, v___y_1404_, v___y_1405_, v___y_1406_, v___y_1407_);
lean_dec(v___y_1407_);
lean_dec_ref(v___y_1406_);
lean_dec(v___y_1405_);
lean_dec_ref(v___y_1404_);
lean_dec(v___y_1403_);
return v_res_1409_;
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5_spec__9(lean_object* v_fn_1410_, lean_object* v_x_1411_, lean_object* v_x_1412_, lean_object* v___y_1413_, lean_object* v___y_1414_, lean_object* v___y_1415_, lean_object* v___y_1416_, lean_object* v___y_1417_){
_start:
{
if (lean_obj_tag(v_x_1412_) == 0)
{
lean_object* v___x_1419_; 
lean_dec_ref(v_fn_1410_);
v___x_1419_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1419_, 0, v_x_1411_);
return v___x_1419_;
}
else
{
lean_object* v_head_1420_; lean_object* v_tail_1421_; lean_object* v_type_1422_; lean_object* v_ctors_1423_; lean_object* v___x_1424_; 
v_head_1420_ = lean_ctor_get(v_x_1412_, 0);
lean_inc(v_head_1420_);
v_tail_1421_ = lean_ctor_get(v_x_1412_, 1);
lean_inc(v_tail_1421_);
lean_dec_ref_known(v_x_1412_, 2);
v_type_1422_ = lean_ctor_get(v_head_1420_, 1);
lean_inc_ref(v_type_1422_);
v_ctors_1423_ = lean_ctor_get(v_head_1420_, 2);
lean_inc(v_ctors_1423_);
lean_dec(v_head_1420_);
lean_inc_ref(v_fn_1410_);
v___x_1424_ = l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4(v_type_1422_, v_fn_1410_, v___y_1413_, v___y_1414_, v___y_1415_, v___y_1416_, v___y_1417_);
if (lean_obj_tag(v___x_1424_) == 0)
{
lean_object* v_a_1425_; lean_object* v___x_1426_; 
v_a_1425_ = lean_ctor_get(v___x_1424_, 0);
lean_inc(v_a_1425_);
lean_dec_ref_known(v___x_1424_, 1);
lean_inc_ref(v_fn_1410_);
v___x_1426_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5_spec__7(v_fn_1410_, v_a_1425_, v_ctors_1423_, v___y_1413_, v___y_1414_, v___y_1415_, v___y_1416_, v___y_1417_);
if (lean_obj_tag(v___x_1426_) == 0)
{
lean_object* v_a_1427_; 
v_a_1427_ = lean_ctor_get(v___x_1426_, 0);
lean_inc(v_a_1427_);
lean_dec_ref_known(v___x_1426_, 1);
v_x_1411_ = v_a_1427_;
v_x_1412_ = v_tail_1421_;
goto _start;
}
else
{
lean_dec(v_tail_1421_);
lean_dec_ref(v_fn_1410_);
return v___x_1426_;
}
}
else
{
lean_dec(v_ctors_1423_);
lean_dec(v_tail_1421_);
lean_dec_ref(v_fn_1410_);
return v___x_1424_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5_spec__9___boxed(lean_object* v_fn_1429_, lean_object* v_x_1430_, lean_object* v_x_1431_, lean_object* v___y_1432_, lean_object* v___y_1433_, lean_object* v___y_1434_, lean_object* v___y_1435_, lean_object* v___y_1436_, lean_object* v___y_1437_){
_start:
{
lean_object* v_res_1438_; 
v_res_1438_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5_spec__9(v_fn_1429_, v_x_1430_, v_x_1431_, v___y_1432_, v___y_1433_, v___y_1434_, v___y_1435_, v___y_1436_);
lean_dec(v___y_1436_);
lean_dec_ref(v___y_1435_);
lean_dec(v___y_1434_);
lean_dec_ref(v___y_1433_);
lean_dec(v___y_1432_);
return v_res_1438_;
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5_spec__8(lean_object* v_fn_1439_, lean_object* v_x_1440_, lean_object* v_x_1441_, lean_object* v___y_1442_, lean_object* v___y_1443_, lean_object* v___y_1444_, lean_object* v___y_1445_, lean_object* v___y_1446_){
_start:
{
if (lean_obj_tag(v_x_1441_) == 0)
{
lean_object* v___x_1448_; 
lean_dec_ref(v_fn_1439_);
v___x_1448_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1448_, 0, v_x_1440_);
return v___x_1448_;
}
else
{
lean_object* v_head_1449_; lean_object* v_toConstantVal_1450_; lean_object* v_tail_1451_; lean_object* v_value_1452_; lean_object* v_type_1453_; lean_object* v___x_1454_; 
v_head_1449_ = lean_ctor_get(v_x_1441_, 0);
lean_inc(v_head_1449_);
v_toConstantVal_1450_ = lean_ctor_get(v_head_1449_, 0);
lean_inc_ref(v_toConstantVal_1450_);
v_tail_1451_ = lean_ctor_get(v_x_1441_, 1);
lean_inc(v_tail_1451_);
lean_dec_ref_known(v_x_1441_, 2);
v_value_1452_ = lean_ctor_get(v_head_1449_, 1);
lean_inc_ref(v_value_1452_);
lean_dec(v_head_1449_);
v_type_1453_ = lean_ctor_get(v_toConstantVal_1450_, 2);
lean_inc_ref(v_type_1453_);
lean_dec_ref(v_toConstantVal_1450_);
lean_inc_ref(v_fn_1439_);
v___x_1454_ = l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4(v_type_1453_, v_fn_1439_, v___y_1442_, v___y_1443_, v___y_1444_, v___y_1445_, v___y_1446_);
if (lean_obj_tag(v___x_1454_) == 0)
{
lean_object* v___x_1455_; 
lean_dec_ref_known(v___x_1454_, 1);
lean_inc_ref(v_fn_1439_);
v___x_1455_ = l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4(v_value_1452_, v_fn_1439_, v___y_1442_, v___y_1443_, v___y_1444_, v___y_1445_, v___y_1446_);
if (lean_obj_tag(v___x_1455_) == 0)
{
lean_object* v_a_1456_; 
v_a_1456_ = lean_ctor_get(v___x_1455_, 0);
lean_inc(v_a_1456_);
lean_dec_ref_known(v___x_1455_, 1);
v_x_1440_ = v_a_1456_;
v_x_1441_ = v_tail_1451_;
goto _start;
}
else
{
lean_dec(v_tail_1451_);
lean_dec_ref(v_fn_1439_);
return v___x_1455_;
}
}
else
{
lean_dec_ref(v_value_1452_);
lean_dec(v_tail_1451_);
lean_dec_ref(v_fn_1439_);
return v___x_1454_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5_spec__8___boxed(lean_object* v_fn_1458_, lean_object* v_x_1459_, lean_object* v_x_1460_, lean_object* v___y_1461_, lean_object* v___y_1462_, lean_object* v___y_1463_, lean_object* v___y_1464_, lean_object* v___y_1465_, lean_object* v___y_1466_){
_start:
{
lean_object* v_res_1467_; 
v_res_1467_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5_spec__8(v_fn_1458_, v_x_1459_, v_x_1460_, v___y_1461_, v___y_1462_, v___y_1463_, v___y_1464_, v___y_1465_);
lean_dec(v___y_1465_);
lean_dec_ref(v___y_1464_);
lean_dec(v___y_1463_);
lean_dec_ref(v___y_1462_);
lean_dec(v___y_1461_);
return v_res_1467_;
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5(lean_object* v_fn_1468_, lean_object* v_d_1469_, lean_object* v_a_1470_, lean_object* v___y_1471_, lean_object* v___y_1472_, lean_object* v___y_1473_, lean_object* v___y_1474_, lean_object* v___y_1475_){
_start:
{
switch(lean_obj_tag(v_d_1469_))
{
case 0:
{
lean_object* v_val_1477_; lean_object* v_toConstantVal_1478_; lean_object* v_type_1479_; lean_object* v___x_1480_; 
v_val_1477_ = lean_ctor_get(v_d_1469_, 0);
lean_inc_ref(v_val_1477_);
lean_dec_ref_known(v_d_1469_, 1);
v_toConstantVal_1478_ = lean_ctor_get(v_val_1477_, 0);
lean_inc_ref(v_toConstantVal_1478_);
lean_dec_ref(v_val_1477_);
v_type_1479_ = lean_ctor_get(v_toConstantVal_1478_, 2);
lean_inc_ref(v_type_1479_);
lean_dec_ref(v_toConstantVal_1478_);
v___x_1480_ = l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4(v_type_1479_, v_fn_1468_, v___y_1471_, v___y_1472_, v___y_1473_, v___y_1474_, v___y_1475_);
return v___x_1480_;
}
case 4:
{
lean_object* v___x_1481_; 
lean_dec_ref(v_fn_1468_);
v___x_1481_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1481_, 0, v_a_1470_);
return v___x_1481_;
}
case 5:
{
lean_object* v_defns_1482_; lean_object* v___x_1483_; 
v_defns_1482_ = lean_ctor_get(v_d_1469_, 0);
lean_inc(v_defns_1482_);
lean_dec_ref_known(v_d_1469_, 1);
v___x_1483_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5_spec__8(v_fn_1468_, v_a_1470_, v_defns_1482_, v___y_1471_, v___y_1472_, v___y_1473_, v___y_1474_, v___y_1475_);
return v___x_1483_;
}
case 6:
{
lean_object* v_types_1484_; lean_object* v___x_1485_; 
v_types_1484_ = lean_ctor_get(v_d_1469_, 2);
lean_inc(v_types_1484_);
lean_dec_ref_known(v_d_1469_, 3);
v___x_1485_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5_spec__9(v_fn_1468_, v_a_1470_, v_types_1484_, v___y_1471_, v___y_1472_, v___y_1473_, v___y_1474_, v___y_1475_);
return v___x_1485_;
}
default: 
{
lean_object* v_val_1486_; lean_object* v_toConstantVal_1487_; lean_object* v_value_1488_; lean_object* v_type_1489_; lean_object* v___x_1490_; 
v_val_1486_ = lean_ctor_get(v_d_1469_, 0);
lean_inc_ref(v_val_1486_);
lean_dec(v_d_1469_);
v_toConstantVal_1487_ = lean_ctor_get(v_val_1486_, 0);
lean_inc_ref(v_toConstantVal_1487_);
v_value_1488_ = lean_ctor_get(v_val_1486_, 1);
lean_inc_ref(v_value_1488_);
lean_dec_ref(v_val_1486_);
v_type_1489_ = lean_ctor_get(v_toConstantVal_1487_, 2);
lean_inc_ref(v_type_1489_);
lean_dec_ref(v_toConstantVal_1487_);
lean_inc_ref(v_fn_1468_);
v___x_1490_ = l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4(v_type_1489_, v_fn_1468_, v___y_1471_, v___y_1472_, v___y_1473_, v___y_1474_, v___y_1475_);
if (lean_obj_tag(v___x_1490_) == 0)
{
lean_object* v___x_1491_; 
lean_dec_ref_known(v___x_1490_, 1);
v___x_1491_ = l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4(v_value_1488_, v_fn_1468_, v___y_1471_, v___y_1472_, v___y_1473_, v___y_1474_, v___y_1475_);
return v___x_1491_;
}
else
{
lean_dec_ref(v_value_1488_);
lean_dec_ref(v_fn_1468_);
return v___x_1490_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5___boxed(lean_object* v_fn_1492_, lean_object* v_d_1493_, lean_object* v_a_1494_, lean_object* v___y_1495_, lean_object* v___y_1496_, lean_object* v___y_1497_, lean_object* v___y_1498_, lean_object* v___y_1499_, lean_object* v___y_1500_){
_start:
{
lean_object* v_res_1501_; 
v_res_1501_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5(v_fn_1492_, v_d_1493_, v_a_1494_, v___y_1495_, v___y_1496_, v___y_1497_, v___y_1498_, v___y_1499_);
lean_dec(v___y_1499_);
lean_dec_ref(v___y_1498_);
lean_dec(v___y_1497_);
lean_dec_ref(v___y_1496_);
lean_dec(v___y_1495_);
return v_res_1501_;
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3(lean_object* v_decl_1502_, lean_object* v_fn_1503_, lean_object* v___y_1504_, lean_object* v___y_1505_, lean_object* v___y_1506_, lean_object* v___y_1507_, lean_object* v___y_1508_){
_start:
{
lean_object* v___x_1510_; lean_object* v___x_1511_; 
v___x_1510_ = lean_box(0);
v___x_1511_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5(v_fn_1503_, v_decl_1502_, v___x_1510_, v___y_1504_, v___y_1505_, v___y_1506_, v___y_1507_, v___y_1508_);
return v___x_1511_;
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3___boxed(lean_object* v_decl_1512_, lean_object* v_fn_1513_, lean_object* v___y_1514_, lean_object* v___y_1515_, lean_object* v___y_1516_, lean_object* v___y_1517_, lean_object* v___y_1518_, lean_object* v___y_1519_){
_start:
{
lean_object* v_res_1520_; 
v_res_1520_ = l_Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3(v_decl_1512_, v_fn_1513_, v___y_1514_, v___y_1515_, v___y_1516_, v___y_1517_, v___y_1518_);
lean_dec(v___y_1518_);
lean_dec_ref(v___y_1517_);
lean_dec(v___y_1516_);
lean_dec_ref(v___y_1515_);
lean_dec(v___y_1514_);
return v_res_1520_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__2(void){
_start:
{
lean_object* v___x_1524_; lean_object* v___x_1525_; 
v___x_1524_ = lean_obj_once(&l_Lean_snapshotEnvLinterOptions___closed__0, &l_Lean_snapshotEnvLinterOptions___closed__0_once, _init_l_Lean_snapshotEnvLinterOptions___closed__0);
v___x_1525_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1525_, 0, v___x_1524_);
return v___x_1525_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__3(void){
_start:
{
lean_object* v___x_1526_; lean_object* v___x_1527_; lean_object* v___x_1528_; lean_object* v___x_1529_; 
v___x_1526_ = lean_box(1);
v___x_1527_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__3);
v___x_1528_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__2, &l_Lean_warnIfUsesSorry___closed__2_once, _init_l_Lean_warnIfUsesSorry___closed__2);
v___x_1529_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1529_, 0, v___x_1528_);
lean_ctor_set(v___x_1529_, 1, v___x_1527_);
lean_ctor_set(v___x_1529_, 2, v___x_1526_);
return v___x_1529_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__4(void){
_start:
{
lean_object* v___x_1530_; lean_object* v___x_1531_; lean_object* v___x_1532_; 
v___x_1530_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__2, &l_Lean_warnIfUsesSorry___closed__2_once, _init_l_Lean_warnIfUsesSorry___closed__2);
v___x_1531_ = lean_unsigned_to_nat(0u);
v___x_1532_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_1532_, 0, v___x_1531_);
lean_ctor_set(v___x_1532_, 1, v___x_1531_);
lean_ctor_set(v___x_1532_, 2, v___x_1531_);
lean_ctor_set(v___x_1532_, 3, v___x_1531_);
lean_ctor_set(v___x_1532_, 4, v___x_1530_);
lean_ctor_set(v___x_1532_, 5, v___x_1530_);
lean_ctor_set(v___x_1532_, 6, v___x_1530_);
lean_ctor_set(v___x_1532_, 7, v___x_1530_);
lean_ctor_set(v___x_1532_, 8, v___x_1530_);
lean_ctor_set(v___x_1532_, 9, v___x_1530_);
lean_ctor_set(v___x_1532_, 10, v___x_1530_);
return v___x_1532_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__5(void){
_start:
{
lean_object* v___x_1533_; 
v___x_1533_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1_spec__1___redArg();
return v___x_1533_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__6(void){
_start:
{
lean_object* v___x_1534_; lean_object* v___x_1535_; 
v___x_1534_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__2, &l_Lean_warnIfUsesSorry___closed__2_once, _init_l_Lean_warnIfUsesSorry___closed__2);
v___x_1535_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1535_, 0, v___x_1534_);
lean_ctor_set(v___x_1535_, 1, v___x_1534_);
return v___x_1535_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__7(void){
_start:
{
lean_object* v___x_1536_; lean_object* v___x_1537_; lean_object* v___x_1538_; 
v___x_1536_ = lean_unsigned_to_nat(0u);
v___x_1537_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__2, &l_Lean_warnIfUsesSorry___closed__2_once, _init_l_Lean_warnIfUsesSorry___closed__2);
v___x_1538_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1538_, 0, v___x_1537_);
lean_ctor_set(v___x_1538_, 1, v___x_1537_);
lean_ctor_set(v___x_1538_, 2, v___x_1536_);
return v___x_1538_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__8(void){
_start:
{
lean_object* v___x_1539_; lean_object* v___x_1540_; 
v___x_1539_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___closed__0);
v___x_1540_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1540_, 0, v___x_1539_);
lean_ctor_set(v___x_1540_, 1, v___x_1539_);
return v___x_1540_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__9(void){
_start:
{
lean_object* v___x_1541_; lean_object* v___x_1542_; lean_object* v___x_1543_; lean_object* v___x_1544_; lean_object* v___x_1545_; lean_object* v___x_1546_; lean_object* v___x_1547_; 
v___x_1541_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___closed__0);
v___x_1542_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__8, &l_Lean_warnIfUsesSorry___closed__8_once, _init_l_Lean_warnIfUsesSorry___closed__8);
v___x_1543_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__7, &l_Lean_warnIfUsesSorry___closed__7_once, _init_l_Lean_warnIfUsesSorry___closed__7);
v___x_1544_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__6, &l_Lean_warnIfUsesSorry___closed__6_once, _init_l_Lean_warnIfUsesSorry___closed__6);
v___x_1545_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__2, &l_Lean_warnIfUsesSorry___closed__2_once, _init_l_Lean_warnIfUsesSorry___closed__2);
v___x_1546_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__5, &l_Lean_warnIfUsesSorry___closed__5_once, _init_l_Lean_warnIfUsesSorry___closed__5);
v___x_1547_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_1547_, 0, v___x_1546_);
lean_ctor_set(v___x_1547_, 1, v___x_1545_);
lean_ctor_set(v___x_1547_, 2, v___x_1544_);
lean_ctor_set(v___x_1547_, 3, v___x_1545_);
lean_ctor_set(v___x_1547_, 4, v___x_1545_);
lean_ctor_set(v___x_1547_, 5, v___x_1545_);
lean_ctor_set(v___x_1547_, 6, v___x_1543_);
lean_ctor_set(v___x_1547_, 7, v___x_1542_);
lean_ctor_set(v___x_1547_, 8, v___x_1541_);
return v___x_1547_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__10(void){
_start:
{
lean_object* v___x_1548_; lean_object* v___x_1549_; 
v___x_1548_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__2, &l_Lean_warnIfUsesSorry___closed__2_once, _init_l_Lean_warnIfUsesSorry___closed__2);
v___x_1549_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1549_, 0, v___x_1548_);
lean_ctor_set(v___x_1549_, 1, v___x_1548_);
lean_ctor_set(v___x_1549_, 2, v___x_1548_);
lean_ctor_set(v___x_1549_, 3, v___x_1548_);
lean_ctor_set(v___x_1549_, 4, v___x_1548_);
return v___x_1549_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__11(void){
_start:
{
lean_object* v___x_1550_; lean_object* v___x_1551_; lean_object* v___x_1552_; lean_object* v___x_1553_; lean_object* v___x_1554_; lean_object* v___x_1555_; 
v___x_1550_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__10, &l_Lean_warnIfUsesSorry___closed__10_once, _init_l_Lean_warnIfUsesSorry___closed__10);
v___x_1551_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__3);
v___x_1552_ = lean_box(1);
v___x_1553_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__9, &l_Lean_warnIfUsesSorry___closed__9_once, _init_l_Lean_warnIfUsesSorry___closed__9);
v___x_1554_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__4, &l_Lean_warnIfUsesSorry___closed__4_once, _init_l_Lean_warnIfUsesSorry___closed__4);
v___x_1555_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1555_, 0, v___x_1554_);
lean_ctor_set(v___x_1555_, 1, v___x_1553_);
lean_ctor_set(v___x_1555_, 2, v___x_1552_);
lean_ctor_set(v___x_1555_, 3, v___x_1551_);
lean_ctor_set(v___x_1555_, 4, v___x_1550_);
return v___x_1555_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__15(void){
_start:
{
lean_object* v___x_1560_; lean_object* v___x_1561_; 
v___x_1560_ = ((lean_object*)(l_Lean_warnIfUsesSorry___closed__14));
v___x_1561_ = l_Lean_stringToMessageData(v___x_1560_);
return v___x_1561_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__17(void){
_start:
{
lean_object* v___x_1563_; lean_object* v___x_1564_; 
v___x_1563_ = ((lean_object*)(l_Lean_warnIfUsesSorry___closed__16));
v___x_1564_ = l_Lean_stringToMessageData(v___x_1563_);
return v___x_1564_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__19(void){
_start:
{
lean_object* v___x_1566_; lean_object* v___x_1567_; 
v___x_1566_ = ((lean_object*)(l_Lean_warnIfUsesSorry___closed__18));
v___x_1567_ = l_Lean_stringToMessageData(v___x_1566_);
return v___x_1567_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__20(void){
_start:
{
lean_object* v___x_1568_; lean_object* v___x_1569_; lean_object* v___x_1570_; 
v___x_1568_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__19, &l_Lean_warnIfUsesSorry___closed__19_once, _init_l_Lean_warnIfUsesSorry___closed__19);
v___x_1569_ = ((lean_object*)(l_Lean_warnIfUsesSorry___closed__13));
v___x_1570_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1570_, 0, v___x_1569_);
lean_ctor_set(v___x_1570_, 1, v___x_1568_);
return v___x_1570_;
}
}
LEAN_EXPORT lean_object* l_Lean_warnIfUsesSorry(lean_object* v_decl_1574_, lean_object* v_a_1575_, lean_object* v_a_1576_){
_start:
{
lean_object* v___x_1578_; lean_object* v___x_1579_; uint8_t v___x_1580_; 
v___x_1578_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_1575_);
v___x_1579_ = l_Lean_warn_sorry;
v___x_1580_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v___x_1578_, v___x_1579_);
lean_dec_ref(v___x_1578_);
if (v___x_1580_ == 0)
{
lean_object* v___x_1581_; lean_object* v___x_1582_; 
lean_dec(v_decl_1574_);
v___x_1581_ = lean_box(0);
v___x_1582_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1582_, 0, v___x_1581_);
return v___x_1582_;
}
else
{
lean_object* v___f_1583_; lean_object* v___x_1584_; lean_object* v___x_1585_; lean_object* v_messages_1589_; uint8_t v___x_1590_; 
v___f_1583_ = ((lean_object*)(l_Lean_warnIfUsesSorry___closed__0));
v___x_1584_ = lean_box(1);
v___x_1585_ = lean_st_ref_get(v_a_1576_);
v_messages_1589_ = lean_ctor_get(v___x_1585_, 7);
lean_inc_ref(v_messages_1589_);
lean_dec(v___x_1585_);
v___x_1590_ = l_Lean_MessageLog_hasErrors(v_messages_1589_);
lean_dec_ref(v_messages_1589_);
if (v___x_1590_ == 0)
{
uint8_t v___x_1591_; 
v___x_1591_ = l_Lean_Declaration_hasSorry(v_decl_1574_);
if (v___x_1591_ == 0)
{
lean_dec(v_decl_1574_);
goto v___jp_1586_;
}
else
{
lean_object* v___x_1592_; lean_object* v___x_1593_; uint8_t v___x_1594_; uint8_t v___x_1595_; uint8_t v___x_1596_; lean_object* v___x_1597_; uint64_t v___x_1598_; lean_object* v___x_1599_; lean_object* v___x_1600_; lean_object* v___x_1601_; lean_object* v___x_1602_; lean_object* v___x_1603_; lean_object* v___x_1604_; lean_object* v___x_1605_; lean_object* v___x_1606_; 
v___x_1592_ = lean_unsigned_to_nat(0u);
v___x_1593_ = ((lean_object*)(l_Lean_warnIfUsesSorry___closed__1));
v___x_1594_ = 1;
v___x_1595_ = 0;
v___x_1596_ = 2;
v___x_1597_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v___x_1597_, 0, v___x_1590_);
lean_ctor_set_uint8(v___x_1597_, 1, v___x_1590_);
lean_ctor_set_uint8(v___x_1597_, 2, v___x_1590_);
lean_ctor_set_uint8(v___x_1597_, 3, v___x_1590_);
lean_ctor_set_uint8(v___x_1597_, 4, v___x_1590_);
lean_ctor_set_uint8(v___x_1597_, 5, v___x_1591_);
lean_ctor_set_uint8(v___x_1597_, 6, v___x_1591_);
lean_ctor_set_uint8(v___x_1597_, 7, v___x_1590_);
lean_ctor_set_uint8(v___x_1597_, 8, v___x_1591_);
lean_ctor_set_uint8(v___x_1597_, 9, v___x_1594_);
lean_ctor_set_uint8(v___x_1597_, 10, v___x_1595_);
lean_ctor_set_uint8(v___x_1597_, 11, v___x_1591_);
lean_ctor_set_uint8(v___x_1597_, 12, v___x_1591_);
lean_ctor_set_uint8(v___x_1597_, 13, v___x_1591_);
lean_ctor_set_uint8(v___x_1597_, 14, v___x_1596_);
lean_ctor_set_uint8(v___x_1597_, 15, v___x_1591_);
lean_ctor_set_uint8(v___x_1597_, 16, v___x_1591_);
lean_ctor_set_uint8(v___x_1597_, 17, v___x_1591_);
lean_ctor_set_uint8(v___x_1597_, 18, v___x_1591_);
lean_ctor_set_uint8(v___x_1597_, 19, v___x_1590_);
lean_ctor_set_uint8(v___x_1597_, 20, v___x_1591_);
v___x_1598_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_1597_);
v___x_1599_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_1599_, 0, v___x_1597_);
lean_ctor_set_uint64(v___x_1599_, sizeof(void*)*1, v___x_1598_);
v___x_1600_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__3, &l_Lean_warnIfUsesSorry___closed__3_once, _init_l_Lean_warnIfUsesSorry___closed__3);
v___x_1601_ = lean_box(0);
v___x_1602_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_1602_, 0, v___x_1599_);
lean_ctor_set(v___x_1602_, 1, v___x_1584_);
lean_ctor_set(v___x_1602_, 2, v___x_1600_);
lean_ctor_set(v___x_1602_, 3, v___x_1593_);
lean_ctor_set(v___x_1602_, 4, v___x_1601_);
lean_ctor_set(v___x_1602_, 5, v___x_1592_);
lean_ctor_set(v___x_1602_, 6, v___x_1601_);
lean_ctor_set_uint8(v___x_1602_, sizeof(void*)*7, v___x_1590_);
lean_ctor_set_uint8(v___x_1602_, sizeof(void*)*7 + 1, v___x_1590_);
lean_ctor_set_uint8(v___x_1602_, sizeof(void*)*7 + 2, v___x_1590_);
lean_ctor_set_uint8(v___x_1602_, sizeof(void*)*7 + 3, v___x_1580_);
v___x_1603_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__11, &l_Lean_warnIfUsesSorry___closed__11_once, _init_l_Lean_warnIfUsesSorry___closed__11);
v___x_1604_ = lean_st_mk_ref(v___x_1603_);
v___x_1605_ = lean_st_mk_ref(v___x_1593_);
v___x_1606_ = l_Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3(v_decl_1574_, v___f_1583_, v___x_1605_, v___x_1602_, v___x_1604_, v_a_1575_, v_a_1576_);
lean_dec_ref_known(v___x_1602_, 7);
if (lean_obj_tag(v___x_1606_) == 0)
{
lean_object* v___x_1607_; lean_object* v___x_1608_; lean_object* v_val_1610_; lean_object* v___x_1632_; size_t v_sz_1633_; size_t v___x_1634_; lean_object* v___x_1635_; lean_object* v_fst_1636_; 
lean_dec_ref_known(v___x_1606_, 1);
v___x_1607_ = lean_st_ref_get(v___x_1605_);
lean_dec(v___x_1605_);
v___x_1608_ = lean_st_ref_get(v___x_1604_);
lean_dec(v___x_1604_);
lean_dec(v___x_1608_);
v___x_1632_ = ((lean_object*)(l_Lean_warnIfUsesSorry___closed__21));
v_sz_1633_ = lean_array_size(v___x_1607_);
v___x_1634_ = ((size_t)0ULL);
v___x_1635_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_warnIfUsesSorry_spec__5(v___x_1607_, v_sz_1633_, v___x_1634_, v___x_1632_);
v_fst_1636_ = lean_ctor_get(v___x_1635_, 0);
lean_inc(v_fst_1636_);
lean_dec_ref(v___x_1635_);
if (lean_obj_tag(v_fst_1636_) == 0)
{
goto v___jp_1626_;
}
else
{
lean_object* v_val_1637_; 
v_val_1637_ = lean_ctor_get(v_fst_1636_, 0);
lean_inc(v_val_1637_);
lean_dec_ref_known(v_fst_1636_, 1);
if (lean_obj_tag(v_val_1637_) == 0)
{
goto v___jp_1626_;
}
else
{
lean_object* v_val_1638_; 
lean_dec(v___x_1607_);
v_val_1638_ = lean_ctor_get(v_val_1637_, 0);
lean_inc(v_val_1638_);
lean_dec_ref_known(v_val_1637_, 1);
v_val_1610_ = v_val_1638_;
goto v___jp_1609_;
}
}
v___jp_1609_:
{
lean_object* v_snd_1611_; lean_object* v___x_1613_; uint8_t v_isShared_1614_; uint8_t v_isSharedCheck_1624_; 
v_snd_1611_ = lean_ctor_get(v_val_1610_, 1);
v_isSharedCheck_1624_ = !lean_is_exclusive(v_val_1610_);
if (v_isSharedCheck_1624_ == 0)
{
lean_object* v_unused_1625_; 
v_unused_1625_ = lean_ctor_get(v_val_1610_, 0);
lean_dec(v_unused_1625_);
v___x_1613_ = v_val_1610_;
v_isShared_1614_ = v_isSharedCheck_1624_;
goto v_resetjp_1612_;
}
else
{
lean_inc(v_snd_1611_);
lean_dec(v_val_1610_);
v___x_1613_ = lean_box(0);
v_isShared_1614_ = v_isSharedCheck_1624_;
goto v_resetjp_1612_;
}
v_resetjp_1612_:
{
lean_object* v___x_1615_; lean_object* v___x_1616_; lean_object* v___x_1618_; 
v___x_1615_ = ((lean_object*)(l_Lean_warnIfUsesSorry___closed__13));
v___x_1616_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__15, &l_Lean_warnIfUsesSorry___closed__15_once, _init_l_Lean_warnIfUsesSorry___closed__15);
if (v_isShared_1614_ == 0)
{
lean_ctor_set_tag(v___x_1613_, 7);
lean_ctor_set(v___x_1613_, 0, v___x_1616_);
v___x_1618_ = v___x_1613_;
goto v_reusejp_1617_;
}
else
{
lean_object* v_reuseFailAlloc_1623_; 
v_reuseFailAlloc_1623_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1623_, 0, v___x_1616_);
lean_ctor_set(v_reuseFailAlloc_1623_, 1, v_snd_1611_);
v___x_1618_ = v_reuseFailAlloc_1623_;
goto v_reusejp_1617_;
}
v_reusejp_1617_:
{
lean_object* v___x_1619_; lean_object* v___x_1620_; lean_object* v___x_1621_; lean_object* v___x_1622_; 
v___x_1619_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__17, &l_Lean_warnIfUsesSorry___closed__17_once, _init_l_Lean_warnIfUsesSorry___closed__17);
v___x_1620_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1620_, 0, v___x_1618_);
lean_ctor_set(v___x_1620_, 1, v___x_1619_);
v___x_1621_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1621_, 0, v___x_1615_);
lean_ctor_set(v___x_1621_, 1, v___x_1620_);
v___x_1622_ = l_Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4(v___x_1621_, v_a_1575_, v_a_1576_);
return v___x_1622_;
}
}
}
v___jp_1626_:
{
lean_object* v___x_1627_; uint8_t v___x_1628_; 
v___x_1627_ = lean_array_get_size(v___x_1607_);
v___x_1628_ = lean_nat_dec_lt(v___x_1592_, v___x_1627_);
if (v___x_1628_ == 0)
{
lean_object* v___x_1629_; lean_object* v___x_1630_; 
lean_dec(v___x_1607_);
v___x_1629_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__20, &l_Lean_warnIfUsesSorry___closed__20_once, _init_l_Lean_warnIfUsesSorry___closed__20);
v___x_1630_ = l_Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4(v___x_1629_, v_a_1575_, v_a_1576_);
return v___x_1630_;
}
else
{
lean_object* v___x_1631_; 
v___x_1631_ = lean_array_fget(v___x_1607_, v___x_1592_);
lean_dec(v___x_1607_);
v_val_1610_ = v___x_1631_;
goto v___jp_1609_;
}
}
}
else
{
lean_dec(v___x_1605_);
lean_dec(v___x_1604_);
return v___x_1606_;
}
}
}
else
{
lean_dec(v_decl_1574_);
goto v___jp_1586_;
}
v___jp_1586_:
{
lean_object* v___x_1587_; lean_object* v___x_1588_; 
v___x_1587_ = lean_box(0);
v___x_1588_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1588_, 0, v___x_1587_);
return v___x_1588_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_warnIfUsesSorry___boxed(lean_object* v_decl_1639_, lean_object* v_a_1640_, lean_object* v_a_1641_, lean_object* v_a_1642_){
_start:
{
lean_object* v_res_1643_; 
v_res_1643_ = l_Lean_warnIfUsesSorry(v_decl_1639_, v_a_1640_, v_a_1641_);
lean_dec(v_a_1641_);
lean_dec_ref(v_a_1640_);
return v_res_1643_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1_spec__1(lean_object* v_00_u03b2_1644_){
_start:
{
lean_object* v___x_1645_; 
v___x_1645_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__5, &l_Lean_warnIfUsesSorry___closed__5_once, _init_l_Lean_warnIfUsesSorry___closed__5);
return v___x_1645_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1___redArg(){
_start:
{
lean_object* v___x_1647_; 
v___x_1647_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__5, &l_Lean_warnIfUsesSorry___closed__5_once, _init_l_Lean_warnIfUsesSorry___closed__5);
return v___x_1647_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1___redArg___boxed(lean_object* v___dummy_1648_){
_start:
{
lean_object* v_res_1649_; 
v_res_1649_ = l_Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1___redArg();
return v_res_1649_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1(lean_object* v_00_u03b2_1650_){
_start:
{
lean_object* v___x_1651_; 
v___x_1651_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__5, &l_Lean_warnIfUsesSorry___closed__5_once, _init_l_Lean_warnIfUsesSorry___closed__5);
return v___x_1651_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11(lean_object* v_00_u03b2_1652_, lean_object* v_m_1653_, lean_object* v_a_1654_){
_start:
{
lean_object* v___x_1655_; 
v___x_1655_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11___redArg(v_m_1653_, v_a_1654_);
return v___x_1655_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11___boxed(lean_object* v_00_u03b2_1656_, lean_object* v_m_1657_, lean_object* v_a_1658_){
_start:
{
lean_object* v_res_1659_; 
v_res_1659_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11(v_00_u03b2_1656_, v_m_1657_, v_a_1658_);
lean_dec_ref(v_a_1658_);
lean_dec_ref(v_m_1657_);
return v_res_1659_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12(lean_object* v_00_u03b2_1660_, lean_object* v_m_1661_, lean_object* v_a_1662_, lean_object* v_b_1663_){
_start:
{
lean_object* v___x_1664_; 
v___x_1664_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12___redArg(v_m_1661_, v_a_1662_, v_b_1663_);
return v___x_1664_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11_spec__17(lean_object* v_00_u03b2_1665_, lean_object* v_a_1666_, lean_object* v_x_1667_){
_start:
{
lean_object* v___x_1668_; 
v___x_1668_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11_spec__17___redArg(v_a_1666_, v_x_1667_);
return v___x_1668_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11_spec__17___boxed(lean_object* v_00_u03b2_1669_, lean_object* v_a_1670_, lean_object* v_x_1671_){
_start:
{
lean_object* v_res_1672_; 
v_res_1672_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11_spec__17(v_00_u03b2_1669_, v_a_1670_, v_x_1671_);
lean_dec(v_x_1671_);
lean_dec_ref(v_a_1670_);
return v_res_1672_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__19(lean_object* v_00_u03b2_1673_, lean_object* v_a_1674_, lean_object* v_x_1675_){
_start:
{
uint8_t v___x_1676_; 
v___x_1676_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__19___redArg(v_a_1674_, v_x_1675_);
return v___x_1676_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__19___boxed(lean_object* v_00_u03b2_1677_, lean_object* v_a_1678_, lean_object* v_x_1679_){
_start:
{
uint8_t v_res_1680_; lean_object* v_r_1681_; 
v_res_1680_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__19(v_00_u03b2_1677_, v_a_1678_, v_x_1679_);
lean_dec(v_x_1679_);
lean_dec_ref(v_a_1678_);
v_r_1681_ = lean_box(v_res_1680_);
return v_r_1681_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__20(lean_object* v_00_u03b2_1682_, lean_object* v_data_1683_){
_start:
{
lean_object* v___x_1684_; 
v___x_1684_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__20___redArg(v_data_1683_);
return v___x_1684_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__21(lean_object* v_00_u03b2_1685_, lean_object* v_a_1686_, lean_object* v_b_1687_, lean_object* v_x_1688_){
_start:
{
lean_object* v___x_1689_; 
v___x_1689_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__21___redArg(v_a_1686_, v_b_1687_, v_x_1688_);
return v___x_1689_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23_spec__25(lean_object* v_00_u03b1_1690_, lean_object* v_name_1691_, uint8_t v_bi_1692_, lean_object* v_type_1693_, lean_object* v_k_1694_, uint8_t v_kind_1695_, lean_object* v___y_1696_, lean_object* v___y_1697_, lean_object* v___y_1698_, lean_object* v___y_1699_, lean_object* v___y_1700_, lean_object* v___y_1701_){
_start:
{
lean_object* v___x_1703_; 
v___x_1703_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23_spec__25___redArg(v_name_1691_, v_bi_1692_, v_type_1693_, v_k_1694_, v_kind_1695_, v___y_1696_, v___y_1697_, v___y_1698_, v___y_1699_, v___y_1700_, v___y_1701_);
return v___x_1703_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23_spec__25___boxed(lean_object* v_00_u03b1_1704_, lean_object* v_name_1705_, lean_object* v_bi_1706_, lean_object* v_type_1707_, lean_object* v_k_1708_, lean_object* v_kind_1709_, lean_object* v___y_1710_, lean_object* v___y_1711_, lean_object* v___y_1712_, lean_object* v___y_1713_, lean_object* v___y_1714_, lean_object* v___y_1715_, lean_object* v___y_1716_){
_start:
{
uint8_t v_bi_boxed_1717_; uint8_t v_kind_boxed_1718_; lean_object* v_res_1719_; 
v_bi_boxed_1717_ = lean_unbox(v_bi_1706_);
v_kind_boxed_1718_ = lean_unbox(v_kind_1709_);
v_res_1719_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23_spec__25(v_00_u03b1_1704_, v_name_1705_, v_bi_boxed_1717_, v_type_1707_, v_k_1708_, v_kind_boxed_1718_, v___y_1710_, v___y_1711_, v___y_1712_, v___y_1713_, v___y_1714_, v___y_1715_);
lean_dec(v___y_1715_);
lean_dec_ref(v___y_1714_);
lean_dec(v___y_1713_);
lean_dec_ref(v___y_1712_);
lean_dec(v___y_1711_);
lean_dec(v___y_1710_);
return v_res_1719_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27_spec__30(lean_object* v_00_u03b1_1720_, lean_object* v_name_1721_, lean_object* v_type_1722_, lean_object* v_val_1723_, lean_object* v_k_1724_, uint8_t v_nondep_1725_, uint8_t v_kind_1726_, lean_object* v___y_1727_, lean_object* v___y_1728_, lean_object* v___y_1729_, lean_object* v___y_1730_, lean_object* v___y_1731_, lean_object* v___y_1732_){
_start:
{
lean_object* v___x_1734_; 
v___x_1734_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27_spec__30___redArg(v_name_1721_, v_type_1722_, v_val_1723_, v_k_1724_, v_nondep_1725_, v_kind_1726_, v___y_1727_, v___y_1728_, v___y_1729_, v___y_1730_, v___y_1731_, v___y_1732_);
return v___x_1734_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27_spec__30___boxed(lean_object* v_00_u03b1_1735_, lean_object* v_name_1736_, lean_object* v_type_1737_, lean_object* v_val_1738_, lean_object* v_k_1739_, lean_object* v_nondep_1740_, lean_object* v_kind_1741_, lean_object* v___y_1742_, lean_object* v___y_1743_, lean_object* v___y_1744_, lean_object* v___y_1745_, lean_object* v___y_1746_, lean_object* v___y_1747_, lean_object* v___y_1748_){
_start:
{
uint8_t v_nondep_boxed_1749_; uint8_t v_kind_boxed_1750_; lean_object* v_res_1751_; 
v_nondep_boxed_1749_ = lean_unbox(v_nondep_1740_);
v_kind_boxed_1750_ = lean_unbox(v_kind_1741_);
v_res_1751_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27_spec__30(v_00_u03b1_1735_, v_name_1736_, v_type_1737_, v_val_1738_, v_k_1739_, v_nondep_boxed_1749_, v_kind_boxed_1750_, v___y_1742_, v___y_1743_, v___y_1744_, v___y_1745_, v___y_1746_, v___y_1747_);
lean_dec(v___y_1747_);
lean_dec_ref(v___y_1746_);
lean_dec(v___y_1745_);
lean_dec_ref(v___y_1744_);
lean_dec(v___y_1743_);
lean_dec(v___y_1742_);
return v_res_1751_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__20_spec__21(lean_object* v_00_u03b2_1752_, lean_object* v_i_1753_, lean_object* v_source_1754_, lean_object* v_target_1755_){
_start:
{
lean_object* v___x_1756_; 
v___x_1756_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__20_spec__21___redArg(v_i_1753_, v_source_1754_, v_target_1755_);
return v___x_1756_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__20_spec__21_spec__25(lean_object* v_00_u03b2_1757_, lean_object* v_x_1758_, lean_object* v_x_1759_){
_start:
{
lean_object* v___x_1760_; 
v___x_1760_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__20_spec__21_spec__25___redArg(v_x_1758_, v_x_1759_);
return v___x_1760_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_2905870216____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_1774_; lean_object* v___x_1775_; lean_object* v___x_1776_; lean_object* v___x_1777_; 
v___x_1774_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_initFn___closed__1_00___x40_Lean_AddDecl_2905870216____hygCtx___hyg_4_));
v___x_1775_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_initFn___closed__3_00___x40_Lean_AddDecl_2905870216____hygCtx___hyg_4_));
v___x_1776_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_initFn___closed__4_00___x40_Lean_AddDecl_2905870216____hygCtx___hyg_4_));
v___x_1777_ = l_Lean_Option_register___at___00__private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4__spec__0(v___x_1774_, v___x_1775_, v___x_1776_);
return v___x_1777_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_2905870216____hygCtx___hyg_4____boxed(lean_object* v_a_1778_){
_start:
{
lean_object* v_res_1779_; 
v_res_1779_ = l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_2905870216____hygCtx___hyg_4_();
return v_res_1779_;
}
}
LEAN_EXPORT lean_object* l_Lean_nativeComputationAxiomPrefix_x3f(lean_object* v_n_1782_){
_start:
{
lean_object* v___x_1783_; 
v___x_1783_ = l_Lean_Name_eraseMacroScopes(v_n_1782_);
if (lean_obj_tag(v___x_1783_) == 1)
{
lean_object* v_pre_1784_; 
v_pre_1784_ = lean_ctor_get(v___x_1783_, 0);
if (lean_obj_tag(v_pre_1784_) == 1)
{
lean_object* v_pre_1785_; 
v_pre_1785_ = lean_ctor_get(v_pre_1784_, 0);
lean_inc(v_pre_1785_);
if (lean_obj_tag(v_pre_1785_) == 1)
{
lean_object* v_str_1786_; lean_object* v_pre_1787_; lean_object* v_str_1788_; lean_object* v___x_1789_; uint8_t v___x_1790_; 
v_str_1786_ = lean_ctor_get(v___x_1783_, 1);
lean_inc_ref(v_str_1786_);
lean_dec_ref_known(v___x_1783_, 2);
v_pre_1787_ = lean_ctor_get(v_pre_1785_, 0);
lean_inc(v_pre_1787_);
v_str_1788_ = lean_ctor_get(v_pre_1785_, 1);
lean_inc_ref(v_str_1788_);
lean_dec_ref_known(v_pre_1785_, 2);
v___x_1789_ = ((lean_object*)(l_Lean_nativeComputationAxiomPrefix_x3f___closed__0));
v___x_1790_ = lean_string_dec_eq(v_str_1788_, v___x_1789_);
lean_dec_ref(v_str_1788_);
if (v___x_1790_ == 0)
{
lean_object* v___x_1791_; 
lean_dec(v_pre_1787_);
lean_dec_ref(v_str_1786_);
v___x_1791_ = lean_box(0);
return v___x_1791_;
}
else
{
lean_object* v___x_1792_; lean_object* v___x_1793_; uint8_t v___x_1794_; 
v___x_1792_ = lean_string_utf8_byte_size(v_str_1786_);
v___x_1793_ = lean_unsigned_to_nat(2u);
v___x_1794_ = lean_nat_dec_le(v___x_1793_, v___x_1792_);
if (v___x_1794_ == 0)
{
lean_object* v___x_1795_; 
lean_dec(v_pre_1787_);
lean_dec_ref(v_str_1786_);
v___x_1795_ = lean_box(0);
return v___x_1795_;
}
else
{
lean_object* v___x_1796_; lean_object* v___x_1797_; uint8_t v___x_1798_; 
v___x_1796_ = ((lean_object*)(l_Lean_nativeComputationAxiomPrefix_x3f___closed__1));
v___x_1797_ = lean_unsigned_to_nat(0u);
v___x_1798_ = lean_string_memcmp(v_str_1786_, v___x_1796_, v___x_1797_, v___x_1797_, v___x_1793_);
lean_dec_ref(v_str_1786_);
if (v___x_1798_ == 0)
{
lean_object* v___x_1799_; 
lean_dec(v_pre_1787_);
v___x_1799_ = lean_box(0);
return v___x_1799_;
}
else
{
lean_object* v___x_1800_; 
v___x_1800_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1800_, 0, v_pre_1787_);
return v___x_1800_;
}
}
}
}
else
{
lean_object* v___x_1801_; 
lean_dec(v_pre_1785_);
lean_dec_ref_known(v___x_1783_, 2);
v___x_1801_ = lean_box(0);
return v___x_1801_;
}
}
else
{
lean_object* v___x_1802_; 
lean_dec_ref_known(v___x_1783_, 2);
v___x_1802_ = lean_box(0);
return v___x_1802_;
}
}
else
{
lean_object* v___x_1803_; 
lean_dec(v___x_1783_);
v___x_1803_ = lean_box(0);
return v___x_1803_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_nativeComputationAxiomPrefix_x3f___boxed(lean_object* v_n_1804_){
_start:
{
lean_object* v_res_1805_; 
v_res_1805_ = l_Lean_nativeComputationAxiomPrefix_x3f(v_n_1804_);
lean_dec(v_n_1804_);
return v_res_1805_;
}
}
LEAN_EXPORT uint8_t l_Lean_isNativeComputationAxiomName(lean_object* v_n_1806_){
_start:
{
lean_object* v___x_1807_; 
v___x_1807_ = l_Lean_nativeComputationAxiomPrefix_x3f(v_n_1806_);
if (lean_obj_tag(v___x_1807_) == 0)
{
uint8_t v___x_1808_; 
v___x_1808_ = 0;
return v___x_1808_;
}
else
{
uint8_t v___x_1809_; 
lean_dec_ref_known(v___x_1807_, 1);
v___x_1809_ = 1;
return v___x_1809_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isNativeComputationAxiomName___boxed(lean_object* v_n_1810_){
_start:
{
uint8_t v_res_1811_; lean_object* v_r_1812_; 
v_res_1811_ = l_Lean_isNativeComputationAxiomName(v_n_1810_);
lean_dec(v_n_1810_);
v_r_1812_ = lean_box(v_res_1811_);
return v_r_1812_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_initFn___lam__0_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2_(lean_object* v___x_1813_){
_start:
{
lean_object* v___x_1815_; 
v___x_1815_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1815_, 0, v___x_1813_);
return v___x_1815_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_initFn___lam__0_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2____boxed(lean_object* v___x_1816_, lean_object* v___y_1817_){
_start:
{
lean_object* v_res_1818_; 
v_res_1818_ = l___private_Lean_AddDecl_0__Lean_initFn___lam__0_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2_(v___x_1816_);
return v_res_1818_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_1826_; lean_object* v___x_1827_; lean_object* v___x_1828_; lean_object* v___x_1829_; uint8_t v___x_1830_; uint8_t v___x_1831_; lean_object* v___x_1832_; 
v___f_1826_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_initFn___closed__0_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2_));
v___x_1827_ = lean_box(0);
v___x_1828_ = lean_box(1);
v___x_1829_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_initFn___closed__2_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2_));
v___x_1830_ = 0;
v___x_1831_ = 1;
v___x_1832_ = l_Lean_registerEnvExtension___redArg(v___f_1826_, v___x_1827_, v___x_1828_, v___x_1829_, v___x_1830_, v___x_1831_);
return v___x_1832_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2____boxed(lean_object* v_a_1833_){
_start:
{
lean_object* v_res_1834_; 
v_res_1834_ = l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2_();
return v_res_1834_;
}
}
LEAN_EXPORT lean_object* l_Lean_addNativeComputationRef___lam__0(lean_object* v_axName_1835_, lean_object* v_ref_1836_, lean_object* v_x_1837_){
_start:
{
lean_object* v___x_1838_; 
v___x_1838_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_axName_1835_, v_ref_1836_, v_x_1837_);
return v___x_1838_;
}
}
LEAN_EXPORT lean_object* l_Lean_addNativeComputationRef(lean_object* v_env_1839_, lean_object* v_axName_1840_, lean_object* v_ref_1841_){
_start:
{
lean_object* v___x_1842_; lean_object* v_asyncMode_1843_; uint8_t v_logWrites_1844_; lean_object* v___f_1845_; lean_object* v___x_1846_; uint8_t v___x_1847_; 
v___x_1842_ = l_Lean_nativeComputationRefExt;
v_asyncMode_1843_ = lean_ctor_get(v___x_1842_, 2);
v_logWrites_1844_ = lean_ctor_get_uint8(v___x_1842_, sizeof(void*)*6);
lean_inc(v_axName_1840_);
v___f_1845_ = lean_alloc_closure((void*)(l_Lean_addNativeComputationRef___lam__0), 3, 2);
lean_closure_set(v___f_1845_, 0, v_axName_1840_);
lean_closure_set(v___f_1845_, 1, v_ref_1841_);
v___x_1846_ = lean_box(0);
v___x_1847_ = 1;
if (v_logWrites_1844_ == 0)
{
lean_object* v___x_1848_; 
lean_dec(v_axName_1840_);
v___x_1848_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v___x_1842_, v_env_1839_, v___f_1845_, v_asyncMode_1843_, v___x_1846_, v___x_1847_);
return v___x_1848_;
}
else
{
lean_object* v___x_1849_; lean_object* v___x_1850_; 
v___x_1849_ = l_Lean_Environment_logDeclChange(v_env_1839_, v_axName_1840_);
v___x_1850_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v___x_1842_, v___x_1849_, v___f_1845_, v_asyncMode_1843_, v___x_1846_, v___x_1847_);
return v___x_1850_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_hasNativeComputationAxiom___lam__0(lean_object* v_x_1851_){
_start:
{
if (lean_obj_tag(v_x_1851_) == 4)
{
lean_object* v_declName_1852_; uint8_t v___x_1853_; 
v_declName_1852_ = lean_ctor_get(v_x_1851_, 0);
v___x_1853_ = l_Lean_isNativeComputationAxiomName(v_declName_1852_);
return v___x_1853_;
}
else
{
uint8_t v___x_1854_; 
v___x_1854_ = 0;
return v___x_1854_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasNativeComputationAxiom___lam__0___boxed(lean_object* v_x_1855_){
_start:
{
uint8_t v_res_1856_; lean_object* v_r_1857_; 
v_res_1856_ = l_Lean_Expr_hasNativeComputationAxiom___lam__0(v_x_1855_);
lean_dec_ref(v_x_1855_);
v_r_1857_ = lean_box(v_res_1856_);
return v_r_1857_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_hasNativeComputationAxiom(lean_object* v_e_1859_){
_start:
{
lean_object* v___f_1860_; lean_object* v___x_1861_; 
v___f_1860_ = ((lean_object*)(l_Lean_Expr_hasNativeComputationAxiom___closed__0));
v___x_1861_ = lean_find_expr(v___f_1860_, v_e_1859_);
if (lean_obj_tag(v___x_1861_) == 0)
{
uint8_t v___x_1862_; 
v___x_1862_ = 0;
return v___x_1862_;
}
else
{
uint8_t v___x_1863_; 
lean_dec_ref_known(v___x_1861_, 1);
v___x_1863_ = 1;
return v___x_1863_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasNativeComputationAxiom___boxed(lean_object* v_e_1864_){
_start:
{
uint8_t v_res_1865_; lean_object* v_r_1866_; 
v_res_1865_ = l_Lean_Expr_hasNativeComputationAxiom(v_e_1864_);
lean_dec_ref(v_e_1864_);
v_r_1866_ = lean_box(v_res_1865_);
return v_r_1866_;
}
}
static lean_object* _init_l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__0(void){
_start:
{
lean_object* v___x_1867_; lean_object* v___x_1868_; 
v___x_1867_ = lean_unsigned_to_nat(64u);
v___x_1868_ = l_Lean_mkPtrSet___redArg(v___x_1867_);
return v___x_1868_;
}
}
static lean_object* _init_l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__1(void){
_start:
{
lean_object* v___x_1869_; lean_object* v___x_1870_; lean_object* v___x_1871_; 
v___x_1869_ = lean_box(0);
v___x_1870_ = lean_unsigned_to_nat(16u);
v___x_1871_ = lean_mk_array(v___x_1870_, v___x_1869_);
return v___x_1871_;
}
}
static lean_object* _init_l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__2(void){
_start:
{
lean_object* v___x_1872_; lean_object* v___x_1873_; lean_object* v___x_1874_; 
v___x_1872_ = lean_obj_once(&l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__1, &l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__1_once, _init_l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__1);
v___x_1873_ = lean_unsigned_to_nat(0u);
v___x_1874_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1874_, 0, v___x_1873_);
lean_ctor_set(v___x_1874_, 1, v___x_1872_);
return v___x_1874_;
}
}
static lean_object* _init_l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3(void){
_start:
{
lean_object* v___x_1875_; lean_object* v___x_1876_; lean_object* v___x_1877_; 
v___x_1875_ = lean_obj_once(&l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__2, &l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__2_once, _init_l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__2);
v___x_1876_ = lean_obj_once(&l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__0, &l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__0_once, _init_l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__0);
v___x_1877_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1877_, 0, v___x_1876_);
lean_ctor_set(v___x_1877_, 1, v___x_1875_);
return v___x_1877_;
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1(lean_object* v___f_1878_, lean_object* v_axs_1879_, lean_object* v_e_1880_){
_start:
{
lean_object* v___x_1881_; lean_object* v___x_1882_; lean_object* v_fst_1883_; 
v___x_1881_ = lean_obj_once(&l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3, &l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3_once, _init_l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3);
v___x_1882_ = l_Lean_Expr_FoldConstsImpl_fold___redArg(v___f_1878_, v_e_1880_, v_axs_1879_, v___x_1881_);
v_fst_1883_ = lean_ctor_get(v___x_1882_, 0);
lean_inc(v_fst_1883_);
lean_dec_ref(v___x_1882_);
return v_fst_1883_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Declaration_getNativeComputationAxioms_spec__0_spec__0(lean_object* v_a_1884_, lean_object* v_as_1885_, size_t v_i_1886_, size_t v_stop_1887_){
_start:
{
uint8_t v___x_1888_; 
v___x_1888_ = lean_usize_dec_eq(v_i_1886_, v_stop_1887_);
if (v___x_1888_ == 0)
{
lean_object* v___x_1889_; uint8_t v___x_1890_; 
v___x_1889_ = lean_array_uget_borrowed(v_as_1885_, v_i_1886_);
v___x_1890_ = lean_name_eq(v_a_1884_, v___x_1889_);
if (v___x_1890_ == 0)
{
size_t v___x_1891_; size_t v___x_1892_; 
v___x_1891_ = ((size_t)1ULL);
v___x_1892_ = lean_usize_add(v_i_1886_, v___x_1891_);
v_i_1886_ = v___x_1892_;
goto _start;
}
else
{
return v___x_1890_;
}
}
else
{
uint8_t v___x_1894_; 
v___x_1894_ = 0;
return v___x_1894_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Declaration_getNativeComputationAxioms_spec__0_spec__0___boxed(lean_object* v_a_1895_, lean_object* v_as_1896_, lean_object* v_i_1897_, lean_object* v_stop_1898_){
_start:
{
size_t v_i_boxed_1899_; size_t v_stop_boxed_1900_; uint8_t v_res_1901_; lean_object* v_r_1902_; 
v_i_boxed_1899_ = lean_unbox_usize(v_i_1897_);
lean_dec(v_i_1897_);
v_stop_boxed_1900_ = lean_unbox_usize(v_stop_1898_);
lean_dec(v_stop_1898_);
v_res_1901_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Declaration_getNativeComputationAxioms_spec__0_spec__0(v_a_1895_, v_as_1896_, v_i_boxed_1899_, v_stop_boxed_1900_);
lean_dec_ref(v_as_1896_);
lean_dec(v_a_1895_);
v_r_1902_ = lean_box(v_res_1901_);
return v_r_1902_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___at___00Lean_Declaration_getNativeComputationAxioms_spec__0(lean_object* v_as_1903_, lean_object* v_a_1904_){
_start:
{
lean_object* v___x_1905_; lean_object* v___x_1906_; uint8_t v___x_1907_; 
v___x_1905_ = lean_unsigned_to_nat(0u);
v___x_1906_ = lean_array_get_size(v_as_1903_);
v___x_1907_ = lean_nat_dec_lt(v___x_1905_, v___x_1906_);
if (v___x_1907_ == 0)
{
return v___x_1907_;
}
else
{
size_t v___x_1908_; size_t v___x_1909_; uint8_t v___x_1910_; 
v___x_1908_ = ((size_t)0ULL);
v___x_1909_ = lean_usize_of_nat(v___x_1906_);
v___x_1910_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Declaration_getNativeComputationAxioms_spec__0_spec__0(v_a_1904_, v_as_1903_, v___x_1908_, v___x_1909_);
return v___x_1910_;
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___at___00Lean_Declaration_getNativeComputationAxioms_spec__0___boxed(lean_object* v_as_1911_, lean_object* v_a_1912_){
_start:
{
uint8_t v_res_1913_; lean_object* v_r_1914_; 
v_res_1913_ = l_Array_contains___at___00Lean_Declaration_getNativeComputationAxioms_spec__0(v_as_1911_, v_a_1912_);
lean_dec(v_a_1912_);
lean_dec_ref(v_as_1911_);
v_r_1914_ = lean_box(v_res_1913_);
return v_r_1914_;
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__0(lean_object* v_c_1915_, lean_object* v_axs_1916_){
_start:
{
uint8_t v___x_1917_; 
v___x_1917_ = l_Lean_isNativeComputationAxiomName(v_c_1915_);
if (v___x_1917_ == 0)
{
lean_dec(v_c_1915_);
return v_axs_1916_;
}
else
{
uint8_t v___x_1918_; 
v___x_1918_ = l_Array_contains___at___00Lean_Declaration_getNativeComputationAxioms_spec__0(v_axs_1916_, v_c_1915_);
if (v___x_1918_ == 0)
{
lean_object* v___x_1919_; 
v___x_1919_ = lean_array_push(v_axs_1916_, v_c_1915_);
return v___x_1919_;
}
else
{
lean_dec(v_c_1915_);
return v_axs_1916_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__7(lean_object* v_x_1921_, lean_object* v_x_1922_){
_start:
{
if (lean_obj_tag(v_x_1922_) == 0)
{
return v_x_1921_;
}
else
{
lean_object* v_head_1923_; lean_object* v_toConstantVal_1924_; lean_object* v_tail_1925_; lean_object* v_value_1926_; lean_object* v_type_1927_; lean_object* v___f_1928_; lean_object* v___x_1929_; lean_object* v___x_1930_; 
v_head_1923_ = lean_ctor_get(v_x_1922_, 0);
lean_inc(v_head_1923_);
v_toConstantVal_1924_ = lean_ctor_get(v_head_1923_, 0);
lean_inc_ref(v_toConstantVal_1924_);
v_tail_1925_ = lean_ctor_get(v_x_1922_, 1);
lean_inc(v_tail_1925_);
lean_dec_ref_known(v_x_1922_, 2);
v_value_1926_ = lean_ctor_get(v_head_1923_, 1);
lean_inc_ref(v_value_1926_);
lean_dec(v_head_1923_);
v_type_1927_ = lean_ctor_get(v_toConstantVal_1924_, 2);
lean_inc_ref(v_type_1927_);
lean_dec_ref(v_toConstantVal_1924_);
v___f_1928_ = ((lean_object*)(l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__7___closed__0));
v___x_1929_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1(v___f_1928_, v_x_1921_, v_type_1927_);
v___x_1930_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1(v___f_1928_, v___x_1929_, v_value_1926_);
v_x_1921_ = v___x_1930_;
v_x_1922_ = v_tail_1925_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__6_spec__9(lean_object* v_x_1932_, lean_object* v_x_1933_){
_start:
{
if (lean_obj_tag(v_x_1933_) == 0)
{
return v_x_1932_;
}
else
{
lean_object* v_head_1934_; lean_object* v_tail_1935_; lean_object* v_type_1936_; lean_object* v___f_1937_; lean_object* v___x_1938_; lean_object* v___x_1939_; lean_object* v_fst_1940_; 
v_head_1934_ = lean_ctor_get(v_x_1933_, 0);
lean_inc(v_head_1934_);
v_tail_1935_ = lean_ctor_get(v_x_1933_, 1);
lean_inc(v_tail_1935_);
lean_dec_ref_known(v_x_1933_, 2);
v_type_1936_ = lean_ctor_get(v_head_1934_, 1);
lean_inc_ref(v_type_1936_);
lean_dec(v_head_1934_);
v___f_1937_ = ((lean_object*)(l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__7___closed__0));
v___x_1938_ = lean_obj_once(&l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3, &l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3_once, _init_l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3);
v___x_1939_ = l_Lean_Expr_FoldConstsImpl_fold___redArg(v___f_1937_, v_type_1936_, v_x_1932_, v___x_1938_);
v_fst_1940_ = lean_ctor_get(v___x_1939_, 0);
lean_inc(v_fst_1940_);
lean_dec_ref(v___x_1939_);
v_x_1932_ = v_fst_1940_;
v_x_1933_ = v_tail_1935_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__6(lean_object* v_x_1942_, lean_object* v_x_1943_){
_start:
{
if (lean_obj_tag(v_x_1943_) == 0)
{
return v_x_1942_;
}
else
{
lean_object* v_head_1944_; lean_object* v_tail_1945_; lean_object* v_type_1946_; lean_object* v___f_1947_; lean_object* v___x_1948_; lean_object* v___x_1949_; lean_object* v_fst_1950_; lean_object* v___x_1951_; 
v_head_1944_ = lean_ctor_get(v_x_1943_, 0);
lean_inc(v_head_1944_);
v_tail_1945_ = lean_ctor_get(v_x_1943_, 1);
lean_inc(v_tail_1945_);
lean_dec_ref_known(v_x_1943_, 2);
v_type_1946_ = lean_ctor_get(v_head_1944_, 1);
lean_inc_ref(v_type_1946_);
lean_dec(v_head_1944_);
v___f_1947_ = ((lean_object*)(l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__7___closed__0));
v___x_1948_ = lean_obj_once(&l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3, &l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3_once, _init_l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3);
v___x_1949_ = l_Lean_Expr_FoldConstsImpl_fold___redArg(v___f_1947_, v_type_1946_, v_x_1942_, v___x_1948_);
v_fst_1950_ = lean_ctor_get(v___x_1949_, 0);
lean_inc(v_fst_1950_);
lean_dec_ref(v___x_1949_);
v___x_1951_ = l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__6_spec__9(v_fst_1950_, v_tail_1945_);
return v___x_1951_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__8_spec__12(lean_object* v_x_1952_, lean_object* v_x_1953_){
_start:
{
if (lean_obj_tag(v_x_1953_) == 0)
{
return v_x_1952_;
}
else
{
lean_object* v_head_1954_; lean_object* v_tail_1955_; lean_object* v_type_1956_; lean_object* v_ctors_1957_; lean_object* v___f_1958_; lean_object* v___x_1959_; lean_object* v___x_1960_; lean_object* v_fst_1961_; lean_object* v___x_1962_; 
v_head_1954_ = lean_ctor_get(v_x_1953_, 0);
lean_inc(v_head_1954_);
v_tail_1955_ = lean_ctor_get(v_x_1953_, 1);
lean_inc(v_tail_1955_);
lean_dec_ref_known(v_x_1953_, 2);
v_type_1956_ = lean_ctor_get(v_head_1954_, 1);
lean_inc_ref(v_type_1956_);
v_ctors_1957_ = lean_ctor_get(v_head_1954_, 2);
lean_inc(v_ctors_1957_);
lean_dec(v_head_1954_);
v___f_1958_ = ((lean_object*)(l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__7___closed__0));
v___x_1959_ = lean_obj_once(&l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3, &l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3_once, _init_l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3);
v___x_1960_ = l_Lean_Expr_FoldConstsImpl_fold___redArg(v___f_1958_, v_type_1956_, v_x_1952_, v___x_1959_);
v_fst_1961_ = lean_ctor_get(v___x_1960_, 0);
lean_inc(v_fst_1961_);
lean_dec_ref(v___x_1960_);
v___x_1962_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__6(v_fst_1961_, v_ctors_1957_);
v_x_1952_ = v___x_1962_;
v_x_1953_ = v_tail_1955_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__8(lean_object* v_x_1964_, lean_object* v_x_1965_){
_start:
{
if (lean_obj_tag(v_x_1965_) == 0)
{
return v_x_1964_;
}
else
{
lean_object* v_head_1966_; lean_object* v_tail_1967_; lean_object* v_type_1968_; lean_object* v_ctors_1969_; lean_object* v___f_1970_; lean_object* v___x_1971_; lean_object* v___x_1972_; lean_object* v_fst_1973_; lean_object* v___x_1974_; lean_object* v___x_1975_; 
v_head_1966_ = lean_ctor_get(v_x_1965_, 0);
lean_inc(v_head_1966_);
v_tail_1967_ = lean_ctor_get(v_x_1965_, 1);
lean_inc(v_tail_1967_);
lean_dec_ref_known(v_x_1965_, 2);
v_type_1968_ = lean_ctor_get(v_head_1966_, 1);
lean_inc_ref(v_type_1968_);
v_ctors_1969_ = lean_ctor_get(v_head_1966_, 2);
lean_inc(v_ctors_1969_);
lean_dec(v_head_1966_);
v___f_1970_ = ((lean_object*)(l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__7___closed__0));
v___x_1971_ = lean_obj_once(&l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3, &l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3_once, _init_l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3);
v___x_1972_ = l_Lean_Expr_FoldConstsImpl_fold___redArg(v___f_1970_, v_type_1968_, v_x_1964_, v___x_1971_);
v_fst_1973_ = lean_ctor_get(v___x_1972_, 0);
lean_inc(v_fst_1973_);
lean_dec_ref(v___x_1972_);
v___x_1974_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__6(v_fst_1973_, v_ctors_1969_);
v___x_1975_ = l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__8_spec__12(v___x_1974_, v_tail_1967_);
return v___x_1975_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2(lean_object* v_d_1976_, lean_object* v_a_1977_){
_start:
{
lean_object* v___f_1978_; 
v___f_1978_ = ((lean_object*)(l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__7___closed__0));
switch(lean_obj_tag(v_d_1976_))
{
case 0:
{
lean_object* v_val_1979_; lean_object* v_toConstantVal_1980_; lean_object* v_type_1981_; lean_object* v___x_1982_; 
v_val_1979_ = lean_ctor_get(v_d_1976_, 0);
lean_inc_ref(v_val_1979_);
lean_dec_ref_known(v_d_1976_, 1);
v_toConstantVal_1980_ = lean_ctor_get(v_val_1979_, 0);
lean_inc_ref(v_toConstantVal_1980_);
lean_dec_ref(v_val_1979_);
v_type_1981_ = lean_ctor_get(v_toConstantVal_1980_, 2);
lean_inc_ref(v_type_1981_);
lean_dec_ref(v_toConstantVal_1980_);
v___x_1982_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1(v___f_1978_, v_a_1977_, v_type_1981_);
return v___x_1982_;
}
case 4:
{
return v_a_1977_;
}
case 5:
{
lean_object* v_defns_1983_; lean_object* v___x_1984_; 
v_defns_1983_ = lean_ctor_get(v_d_1976_, 0);
lean_inc(v_defns_1983_);
lean_dec_ref_known(v_d_1976_, 1);
v___x_1984_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__7(v_a_1977_, v_defns_1983_);
return v___x_1984_;
}
case 6:
{
lean_object* v_types_1985_; lean_object* v___x_1986_; 
v_types_1985_ = lean_ctor_get(v_d_1976_, 2);
lean_inc(v_types_1985_);
lean_dec_ref_known(v_d_1976_, 3);
v___x_1986_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__8(v_a_1977_, v_types_1985_);
return v___x_1986_;
}
default: 
{
lean_object* v_val_1987_; lean_object* v_toConstantVal_1988_; lean_object* v_value_1989_; lean_object* v_type_1990_; lean_object* v___x_1991_; lean_object* v___x_1992_; 
v_val_1987_ = lean_ctor_get(v_d_1976_, 0);
lean_inc_ref(v_val_1987_);
lean_dec(v_d_1976_);
v_toConstantVal_1988_ = lean_ctor_get(v_val_1987_, 0);
lean_inc_ref(v_toConstantVal_1988_);
v_value_1989_ = lean_ctor_get(v_val_1987_, 1);
lean_inc_ref(v_value_1989_);
lean_dec_ref(v_val_1987_);
v_type_1990_ = lean_ctor_get(v_toConstantVal_1988_, 2);
lean_inc_ref(v_type_1990_);
lean_dec_ref(v_toConstantVal_1988_);
v___x_1991_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1(v___f_1978_, v_a_1977_, v_type_1990_);
v___x_1992_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1(v___f_1978_, v___x_1991_, v_value_1989_);
return v___x_1992_;
}
}
}
}
LEAN_EXPORT uint8_t l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1___lam__0(uint8_t v_r_1993_, lean_object* v_e_1994_){
_start:
{
if (v_r_1993_ == 0)
{
uint8_t v___x_1995_; 
v___x_1995_ = l_Lean_Expr_hasNativeComputationAxiom(v_e_1994_);
return v___x_1995_;
}
else
{
return v_r_1993_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1___lam__0___boxed(lean_object* v_r_1996_, lean_object* v_e_1997_){
_start:
{
uint8_t v_r_boxed_1998_; uint8_t v_res_1999_; lean_object* v_r_2000_; 
v_r_boxed_1998_ = lean_unbox(v_r_1996_);
v_res_1999_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1___lam__0(v_r_boxed_1998_, v_e_1997_);
lean_dec_ref(v_e_1997_);
v_r_2000_ = lean_box(v_res_1999_);
return v_r_2000_;
}
}
LEAN_EXPORT uint8_t l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__2_spec__3(uint8_t v_x_2001_, lean_object* v_x_2002_){
_start:
{
if (lean_obj_tag(v_x_2002_) == 0)
{
return v_x_2001_;
}
else
{
if (v_x_2001_ == 0)
{
lean_object* v_head_2003_; lean_object* v_tail_2004_; lean_object* v_type_2005_; uint8_t v___x_2006_; 
v_head_2003_ = lean_ctor_get(v_x_2002_, 0);
v_tail_2004_ = lean_ctor_get(v_x_2002_, 1);
v_type_2005_ = lean_ctor_get(v_head_2003_, 1);
v___x_2006_ = l_Lean_Expr_hasNativeComputationAxiom(v_type_2005_);
v_x_2001_ = v___x_2006_;
v_x_2002_ = v_tail_2004_;
goto _start;
}
else
{
lean_object* v_tail_2008_; 
v_tail_2008_ = lean_ctor_get(v_x_2002_, 1);
v_x_2002_ = v_tail_2008_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__2_spec__3___boxed(lean_object* v_x_2010_, lean_object* v_x_2011_){
_start:
{
uint8_t v_x_2882__boxed_2012_; uint8_t v_res_2013_; lean_object* v_r_2014_; 
v_x_2882__boxed_2012_ = lean_unbox(v_x_2010_);
v_res_2013_ = l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__2_spec__3(v_x_2882__boxed_2012_, v_x_2011_);
lean_dec(v_x_2011_);
v_r_2014_ = lean_box(v_res_2013_);
return v_r_2014_;
}
}
LEAN_EXPORT uint8_t l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__2(uint8_t v_x_2015_, lean_object* v_x_2016_){
_start:
{
if (lean_obj_tag(v_x_2016_) == 0)
{
return v_x_2015_;
}
else
{
if (v_x_2015_ == 0)
{
lean_object* v_head_2017_; lean_object* v_tail_2018_; lean_object* v_type_2019_; uint8_t v___x_2020_; uint8_t v___x_2021_; 
v_head_2017_ = lean_ctor_get(v_x_2016_, 0);
v_tail_2018_ = lean_ctor_get(v_x_2016_, 1);
v_type_2019_ = lean_ctor_get(v_head_2017_, 1);
v___x_2020_ = l_Lean_Expr_hasNativeComputationAxiom(v_type_2019_);
v___x_2021_ = l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__2_spec__3(v___x_2020_, v_tail_2018_);
return v___x_2021_;
}
else
{
lean_object* v_tail_2022_; uint8_t v___x_2023_; 
v_tail_2022_ = lean_ctor_get(v_x_2016_, 1);
v___x_2023_ = l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__2_spec__3(v_x_2015_, v_tail_2022_);
return v___x_2023_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__2___boxed(lean_object* v_x_2024_, lean_object* v_x_2025_){
_start:
{
uint8_t v_x_2900__boxed_2026_; uint8_t v_res_2027_; lean_object* v_r_2028_; 
v_x_2900__boxed_2026_ = lean_unbox(v_x_2024_);
v_res_2027_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__2(v_x_2900__boxed_2026_, v_x_2025_);
lean_dec(v_x_2025_);
v_r_2028_ = lean_box(v_res_2027_);
return v_r_2028_;
}
}
LEAN_EXPORT uint8_t l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__4_spec__6(uint8_t v_x_2029_, lean_object* v_x_2030_){
_start:
{
if (lean_obj_tag(v_x_2030_) == 0)
{
return v_x_2029_;
}
else
{
lean_object* v_head_2031_; lean_object* v_tail_2032_; lean_object* v_type_2033_; lean_object* v_ctors_2034_; uint8_t v___y_2036_; 
v_head_2031_ = lean_ctor_get(v_x_2030_, 0);
v_tail_2032_ = lean_ctor_get(v_x_2030_, 1);
v_type_2033_ = lean_ctor_get(v_head_2031_, 1);
v_ctors_2034_ = lean_ctor_get(v_head_2031_, 2);
if (v_x_2029_ == 0)
{
uint8_t v___x_2039_; 
v___x_2039_ = l_Lean_Expr_hasNativeComputationAxiom(v_type_2033_);
v___y_2036_ = v___x_2039_;
goto v___jp_2035_;
}
else
{
v___y_2036_ = v_x_2029_;
goto v___jp_2035_;
}
v___jp_2035_:
{
uint8_t v___x_2037_; 
v___x_2037_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__2(v___y_2036_, v_ctors_2034_);
v_x_2029_ = v___x_2037_;
v_x_2030_ = v_tail_2032_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__4_spec__6___boxed(lean_object* v_x_2040_, lean_object* v_x_2041_){
_start:
{
uint8_t v_x_2918__boxed_2042_; uint8_t v_res_2043_; lean_object* v_r_2044_; 
v_x_2918__boxed_2042_ = lean_unbox(v_x_2040_);
v_res_2043_ = l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__4_spec__6(v_x_2918__boxed_2042_, v_x_2041_);
lean_dec(v_x_2041_);
v_r_2044_ = lean_box(v_res_2043_);
return v_r_2044_;
}
}
LEAN_EXPORT uint8_t l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__4(uint8_t v_x_2045_, lean_object* v_x_2046_){
_start:
{
if (lean_obj_tag(v_x_2046_) == 0)
{
return v_x_2045_;
}
else
{
lean_object* v_head_2047_; lean_object* v_tail_2048_; lean_object* v_type_2049_; lean_object* v_ctors_2050_; uint8_t v___y_2052_; 
v_head_2047_ = lean_ctor_get(v_x_2046_, 0);
v_tail_2048_ = lean_ctor_get(v_x_2046_, 1);
v_type_2049_ = lean_ctor_get(v_head_2047_, 1);
v_ctors_2050_ = lean_ctor_get(v_head_2047_, 2);
if (v_x_2045_ == 0)
{
uint8_t v___x_2055_; 
v___x_2055_ = l_Lean_Expr_hasNativeComputationAxiom(v_type_2049_);
v___y_2052_ = v___x_2055_;
goto v___jp_2051_;
}
else
{
v___y_2052_ = v_x_2045_;
goto v___jp_2051_;
}
v___jp_2051_:
{
uint8_t v___x_2053_; uint8_t v___x_2054_; 
v___x_2053_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__2(v___y_2052_, v_ctors_2050_);
v___x_2054_ = l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__4_spec__6(v___x_2053_, v_tail_2048_);
return v___x_2054_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__4___boxed(lean_object* v_x_2056_, lean_object* v_x_2057_){
_start:
{
uint8_t v_x_2938__boxed_2058_; uint8_t v_res_2059_; lean_object* v_r_2060_; 
v_x_2938__boxed_2058_ = lean_unbox(v_x_2056_);
v_res_2059_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__4(v_x_2938__boxed_2058_, v_x_2057_);
lean_dec(v_x_2057_);
v_r_2060_ = lean_box(v_res_2059_);
return v_r_2060_;
}
}
LEAN_EXPORT uint8_t l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__3(uint8_t v_x_2061_, lean_object* v_x_2062_){
_start:
{
if (lean_obj_tag(v_x_2062_) == 0)
{
return v_x_2061_;
}
else
{
lean_object* v_head_2063_; lean_object* v_toConstantVal_2064_; lean_object* v_tail_2065_; lean_object* v_value_2066_; lean_object* v_type_2067_; uint8_t v___x_2068_; uint8_t v___x_2069_; 
v_head_2063_ = lean_ctor_get(v_x_2062_, 0);
v_toConstantVal_2064_ = lean_ctor_get(v_head_2063_, 0);
v_tail_2065_ = lean_ctor_get(v_x_2062_, 1);
v_value_2066_ = lean_ctor_get(v_head_2063_, 1);
v_type_2067_ = lean_ctor_get(v_toConstantVal_2064_, 2);
v___x_2068_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1___lam__0(v_x_2061_, v_type_2067_);
v___x_2069_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1___lam__0(v___x_2068_, v_value_2066_);
v_x_2061_ = v___x_2069_;
v_x_2062_ = v_tail_2065_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__3___boxed(lean_object* v_x_2071_, lean_object* v_x_2072_){
_start:
{
uint8_t v_x_2958__boxed_2073_; uint8_t v_res_2074_; lean_object* v_r_2075_; 
v_x_2958__boxed_2073_ = lean_unbox(v_x_2071_);
v_res_2074_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__3(v_x_2958__boxed_2073_, v_x_2072_);
lean_dec(v_x_2072_);
v_r_2075_ = lean_box(v_res_2074_);
return v_r_2075_;
}
}
LEAN_EXPORT uint8_t l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1(lean_object* v_d_2076_, uint8_t v_a_2077_){
_start:
{
switch(lean_obj_tag(v_d_2076_))
{
case 0:
{
lean_object* v_val_2078_; lean_object* v_toConstantVal_2079_; lean_object* v_type_2080_; uint8_t v___x_2081_; 
v_val_2078_ = lean_ctor_get(v_d_2076_, 0);
v_toConstantVal_2079_ = lean_ctor_get(v_val_2078_, 0);
v_type_2080_ = lean_ctor_get(v_toConstantVal_2079_, 2);
v___x_2081_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1___lam__0(v_a_2077_, v_type_2080_);
return v___x_2081_;
}
case 4:
{
return v_a_2077_;
}
case 5:
{
lean_object* v_defns_2082_; uint8_t v___x_2083_; 
v_defns_2082_ = lean_ctor_get(v_d_2076_, 0);
v___x_2083_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__3(v_a_2077_, v_defns_2082_);
return v___x_2083_;
}
case 6:
{
lean_object* v_types_2084_; uint8_t v___x_2085_; 
v_types_2084_ = lean_ctor_get(v_d_2076_, 2);
v___x_2085_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__4(v_a_2077_, v_types_2084_);
return v___x_2085_;
}
default: 
{
lean_object* v_val_2086_; lean_object* v_toConstantVal_2087_; lean_object* v_value_2088_; lean_object* v_type_2089_; uint8_t v___x_2090_; uint8_t v___x_2091_; 
v_val_2086_ = lean_ctor_get(v_d_2076_, 0);
v_toConstantVal_2087_ = lean_ctor_get(v_val_2086_, 0);
v_value_2088_ = lean_ctor_get(v_val_2086_, 1);
v_type_2089_ = lean_ctor_get(v_toConstantVal_2087_, 2);
v___x_2090_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1___lam__0(v_a_2077_, v_type_2089_);
v___x_2091_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1___lam__0(v___x_2090_, v_value_2088_);
return v___x_2091_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1___boxed(lean_object* v_d_2092_, lean_object* v_a_2093_){
_start:
{
uint8_t v_a_boxed_2094_; uint8_t v_res_2095_; lean_object* v_r_2096_; 
v_a_boxed_2094_ = lean_unbox(v_a_2093_);
v_res_2095_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1(v_d_2092_, v_a_boxed_2094_);
lean_dec(v_d_2092_);
v_r_2096_ = lean_box(v_res_2095_);
return v_r_2096_;
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_getNativeComputationAxioms(lean_object* v_d_2099_){
_start:
{
uint8_t v___x_2100_; uint8_t v___x_2101_; 
v___x_2100_ = 0;
v___x_2101_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1(v_d_2099_, v___x_2100_);
if (v___x_2101_ == 0)
{
lean_object* v___x_2102_; 
lean_dec(v_d_2099_);
v___x_2102_ = ((lean_object*)(l_Lean_Declaration_getNativeComputationAxioms___closed__0));
return v___x_2102_;
}
else
{
lean_object* v___x_2103_; lean_object* v___x_2104_; 
v___x_2103_ = ((lean_object*)(l_Lean_Declaration_getNativeComputationAxioms___closed__0));
v___x_2104_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2(v_d_2099_, v___x_2103_);
return v___x_2104_;
}
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_checkTrustEvalAsAxioms_spec__2(lean_object* v_x_2105_, lean_object* v_x_2106_){
_start:
{
if (lean_obj_tag(v_x_2105_) == 0)
{
if (lean_obj_tag(v_x_2106_) == 0)
{
uint8_t v___x_2107_; 
v___x_2107_ = 1;
return v___x_2107_;
}
else
{
uint8_t v___x_2108_; 
v___x_2108_ = 0;
return v___x_2108_;
}
}
else
{
if (lean_obj_tag(v_x_2106_) == 0)
{
uint8_t v___x_2109_; 
v___x_2109_ = 0;
return v___x_2109_;
}
else
{
lean_object* v_val_2110_; lean_object* v_val_2111_; uint8_t v_decide_2112_; 
v_val_2110_ = lean_ctor_get(v_x_2105_, 0);
v_val_2111_ = lean_ctor_get(v_x_2106_, 0);
v_decide_2112_ = lean_nat_dec_eq(v_val_2110_, v_val_2111_);
return v_decide_2112_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_checkTrustEvalAsAxioms_spec__2___boxed(lean_object* v_x_2113_, lean_object* v_x_2114_){
_start:
{
uint8_t v_res_2115_; lean_object* v_r_2116_; 
v_res_2115_ = l_instBEqOption_beq___at___00Lean_checkTrustEvalAsAxioms_spec__2(v_x_2113_, v_x_2114_);
lean_dec(v_x_2114_);
lean_dec(v_x_2113_);
v_r_2116_ = lean_box(v_res_2115_);
return v_r_2116_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_checkTrustEvalAsAxioms_spec__6(lean_object* v___x_2117_, lean_object* v_a_2118_, lean_object* v_a_2119_){
_start:
{
if (lean_obj_tag(v_a_2118_) == 0)
{
lean_object* v___x_2120_; 
v___x_2120_ = l_List_reverse___redArg(v_a_2119_);
return v___x_2120_;
}
else
{
lean_object* v_head_2121_; lean_object* v_tail_2122_; lean_object* v___x_2124_; uint8_t v_isShared_2125_; uint8_t v_isSharedCheck_2136_; 
v_head_2121_ = lean_ctor_get(v_a_2118_, 0);
v_tail_2122_ = lean_ctor_get(v_a_2118_, 1);
v_isSharedCheck_2136_ = !lean_is_exclusive(v_a_2118_);
if (v_isSharedCheck_2136_ == 0)
{
v___x_2124_ = v_a_2118_;
v_isShared_2125_ = v_isSharedCheck_2136_;
goto v_resetjp_2123_;
}
else
{
lean_inc(v_tail_2122_);
lean_inc(v_head_2121_);
lean_dec(v_a_2118_);
v___x_2124_ = lean_box(0);
v_isShared_2125_ = v_isSharedCheck_2136_;
goto v_resetjp_2123_;
}
v_resetjp_2123_:
{
lean_object* v___x_2126_; uint8_t v___x_2127_; lean_object* v___x_2128_; lean_object* v___x_2129_; lean_object* v___x_2130_; lean_object* v___x_2131_; lean_object* v___x_2133_; 
v___x_2126_ = lean_unsigned_to_nat(0u);
v___x_2127_ = lean_nat_dec_eq(v___x_2117_, v___x_2126_);
v___x_2128_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__17, &l_Lean_warnIfUsesSorry___closed__17_once, _init_l_Lean_warnIfUsesSorry___closed__17);
v___x_2129_ = l_Lean_MessageData_ofConstName(v_head_2121_, v___x_2127_);
v___x_2130_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2130_, 0, v___x_2128_);
lean_ctor_set(v___x_2130_, 1, v___x_2129_);
v___x_2131_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2131_, 0, v___x_2130_);
lean_ctor_set(v___x_2131_, 1, v___x_2128_);
if (v_isShared_2125_ == 0)
{
lean_ctor_set(v___x_2124_, 1, v_a_2119_);
lean_ctor_set(v___x_2124_, 0, v___x_2131_);
v___x_2133_ = v___x_2124_;
goto v_reusejp_2132_;
}
else
{
lean_object* v_reuseFailAlloc_2135_; 
v_reuseFailAlloc_2135_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2135_, 0, v___x_2131_);
lean_ctor_set(v_reuseFailAlloc_2135_, 1, v_a_2119_);
v___x_2133_ = v_reuseFailAlloc_2135_;
goto v_reusejp_2132_;
}
v_reusejp_2132_:
{
v_a_2118_ = v_tail_2122_;
v_a_2119_ = v___x_2133_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_checkTrustEvalAsAxioms_spec__6___boxed(lean_object* v___x_2137_, lean_object* v_a_2138_, lean_object* v_a_2139_){
_start:
{
lean_object* v_res_2140_; 
v_res_2140_ = l_List_mapTR_loop___at___00Lean_checkTrustEvalAsAxioms_spec__6(v___x_2137_, v_a_2138_, v_a_2139_);
lean_dec(v___x_2137_);
return v_res_2140_;
}
}
LEAN_EXPORT lean_object* l_Lean_logErrorAt___at___00Lean_checkTrustEvalAsAxioms_spec__5(lean_object* v_ref_2141_, lean_object* v_msgData_2142_, lean_object* v___y_2143_, lean_object* v___y_2144_){
_start:
{
uint8_t v___x_2146_; uint8_t v___x_2147_; lean_object* v___x_2148_; 
v___x_2146_ = 2;
v___x_2147_ = 0;
v___x_2148_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12(v_ref_2141_, v_msgData_2142_, v___x_2146_, v___x_2147_, v___y_2143_, v___y_2144_);
return v___x_2148_;
}
}
LEAN_EXPORT lean_object* l_Lean_logErrorAt___at___00Lean_checkTrustEvalAsAxioms_spec__5___boxed(lean_object* v_ref_2149_, lean_object* v_msgData_2150_, lean_object* v___y_2151_, lean_object* v___y_2152_, lean_object* v___y_2153_){
_start:
{
lean_object* v_res_2154_; 
v_res_2154_ = l_Lean_logErrorAt___at___00Lean_checkTrustEvalAsAxioms_spec__5(v_ref_2149_, v_msgData_2150_, v___y_2151_, v___y_2152_);
lean_dec(v___y_2152_);
lean_dec_ref(v___y_2151_);
lean_dec(v_ref_2149_);
return v_res_2154_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__1(void){
_start:
{
lean_object* v___x_2156_; lean_object* v___x_2157_; 
v___x_2156_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__0));
v___x_2157_ = l_Lean_stringToMessageData(v___x_2156_);
return v___x_2157_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__3(void){
_start:
{
lean_object* v___x_2159_; lean_object* v___x_2160_; 
v___x_2159_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__2));
v___x_2160_ = l_Lean_stringToMessageData(v___x_2159_);
return v___x_2160_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__6(void){
_start:
{
lean_object* v___x_2164_; lean_object* v___x_2165_; 
v___x_2164_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__5));
v___x_2165_ = l_Lean_MessageData_ofFormat(v___x_2164_);
return v___x_2165_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__8(void){
_start:
{
lean_object* v___x_2167_; lean_object* v___x_2168_; 
v___x_2167_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__7));
v___x_2168_ = l_Lean_stringToMessageData(v___x_2167_);
return v___x_2168_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__10(void){
_start:
{
lean_object* v___x_2170_; lean_object* v___x_2171_; 
v___x_2170_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__9));
v___x_2171_ = l_Lean_stringToMessageData(v___x_2170_);
return v___x_2171_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7(lean_object* v___x_2172_, lean_object* v_as_2173_, size_t v_sz_2174_, size_t v_i_2175_, lean_object* v_b_2176_, lean_object* v___y_2177_, lean_object* v___y_2178_){
_start:
{
uint8_t v___x_2180_; 
v___x_2180_ = lean_usize_dec_lt(v_i_2175_, v_sz_2174_);
if (v___x_2180_ == 0)
{
lean_object* v___x_2181_; 
v___x_2181_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2181_, 0, v_b_2176_);
return v___x_2181_;
}
else
{
lean_object* v_a_2182_; lean_object* v_fst_2183_; lean_object* v_snd_2184_; lean_object* v___x_2186_; uint8_t v_isShared_2187_; uint8_t v_isSharedCheck_2217_; 
v_a_2182_ = lean_array_uget(v_as_2173_, v_i_2175_);
v_fst_2183_ = lean_ctor_get(v_a_2182_, 0);
v_snd_2184_ = lean_ctor_get(v_a_2182_, 1);
v_isSharedCheck_2217_ = !lean_is_exclusive(v_a_2182_);
if (v_isSharedCheck_2217_ == 0)
{
v___x_2186_ = v_a_2182_;
v_isShared_2187_ = v_isSharedCheck_2217_;
goto v_resetjp_2185_;
}
else
{
lean_inc(v_snd_2184_);
lean_inc(v_fst_2183_);
lean_dec(v_a_2182_);
v___x_2186_ = lean_box(0);
v_isShared_2187_ = v_isSharedCheck_2217_;
goto v_resetjp_2185_;
}
v_resetjp_2185_:
{
lean_object* v___x_2188_; lean_object* v___y_2190_; lean_object* v___x_2205_; lean_object* v___x_2206_; lean_object* v___x_2207_; lean_object* v___x_2208_; lean_object* v___x_2209_; lean_object* v___x_2210_; lean_object* v___x_2211_; uint8_t v___x_2212_; 
v___x_2188_ = lean_box(0);
lean_inc(v_snd_2184_);
v___x_2205_ = lean_array_to_list(v_snd_2184_);
v___x_2206_ = lean_box(0);
v___x_2207_ = l_List_mapTR_loop___at___00Lean_checkTrustEvalAsAxioms_spec__6(v___x_2172_, v___x_2205_, v___x_2206_);
v___x_2208_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__6, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__6_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__6);
v___x_2209_ = l_Lean_MessageData_joinSep(v___x_2207_, v___x_2208_);
v___x_2210_ = lean_array_get_size(v_snd_2184_);
lean_dec(v_snd_2184_);
v___x_2211_ = lean_unsigned_to_nat(1u);
v___x_2212_ = lean_nat_dec_eq(v___x_2210_, v___x_2211_);
if (v___x_2212_ == 0)
{
lean_object* v___x_2213_; lean_object* v___x_2214_; 
v___x_2213_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__8, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__8_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__8);
v___x_2214_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2214_, 0, v___x_2213_);
lean_ctor_set(v___x_2214_, 1, v___x_2209_);
v___y_2190_ = v___x_2214_;
goto v___jp_2189_;
}
else
{
lean_object* v___x_2215_; lean_object* v___x_2216_; 
v___x_2215_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__10, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__10_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__10);
v___x_2216_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2216_, 0, v___x_2215_);
lean_ctor_set(v___x_2216_, 1, v___x_2209_);
v___y_2190_ = v___x_2216_;
goto v___jp_2189_;
}
v___jp_2189_:
{
lean_object* v___x_2191_; lean_object* v___x_2192_; lean_object* v___x_2194_; 
v___x_2191_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__17, &l_Lean_warnIfUsesSorry___closed__17_once, _init_l_Lean_warnIfUsesSorry___closed__17);
lean_inc(v_fst_2183_);
v___x_2192_ = l_Lean_MessageData_ofSyntax(v_fst_2183_);
if (v_isShared_2187_ == 0)
{
lean_ctor_set_tag(v___x_2186_, 7);
lean_ctor_set(v___x_2186_, 1, v___x_2192_);
lean_ctor_set(v___x_2186_, 0, v___x_2191_);
v___x_2194_ = v___x_2186_;
goto v_reusejp_2193_;
}
else
{
lean_object* v_reuseFailAlloc_2204_; 
v_reuseFailAlloc_2204_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2204_, 0, v___x_2191_);
lean_ctor_set(v_reuseFailAlloc_2204_, 1, v___x_2192_);
v___x_2194_ = v_reuseFailAlloc_2204_;
goto v_reusejp_2193_;
}
v_reusejp_2193_:
{
lean_object* v___x_2195_; lean_object* v___x_2196_; lean_object* v___x_2197_; lean_object* v___x_2198_; lean_object* v___x_2199_; lean_object* v___x_2200_; 
v___x_2195_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__1);
v___x_2196_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2196_, 0, v___x_2194_);
lean_ctor_set(v___x_2196_, 1, v___x_2195_);
v___x_2197_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2197_, 0, v___x_2196_);
lean_ctor_set(v___x_2197_, 1, v___y_2190_);
v___x_2198_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__3);
v___x_2199_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2199_, 0, v___x_2197_);
lean_ctor_set(v___x_2199_, 1, v___x_2198_);
v___x_2200_ = l_Lean_logErrorAt___at___00Lean_checkTrustEvalAsAxioms_spec__5(v_fst_2183_, v___x_2199_, v___y_2177_, v___y_2178_);
lean_dec(v_fst_2183_);
if (lean_obj_tag(v___x_2200_) == 0)
{
size_t v___x_2201_; size_t v___x_2202_; 
lean_dec_ref_known(v___x_2200_, 1);
v___x_2201_ = ((size_t)1ULL);
v___x_2202_ = lean_usize_add(v_i_2175_, v___x_2201_);
v_i_2175_ = v___x_2202_;
v_b_2176_ = v___x_2188_;
goto _start;
}
else
{
return v___x_2200_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___boxed(lean_object* v___x_2218_, lean_object* v_as_2219_, lean_object* v_sz_2220_, lean_object* v_i_2221_, lean_object* v_b_2222_, lean_object* v___y_2223_, lean_object* v___y_2224_, lean_object* v___y_2225_){
_start:
{
size_t v_sz_boxed_2226_; size_t v_i_boxed_2227_; lean_object* v_res_2228_; 
v_sz_boxed_2226_ = lean_unbox_usize(v_sz_2220_);
lean_dec(v_sz_2220_);
v_i_boxed_2227_ = lean_unbox_usize(v_i_2221_);
lean_dec(v_i_2221_);
v_res_2228_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7(v___x_2218_, v_as_2219_, v_sz_boxed_2226_, v_i_boxed_2227_, v_b_2222_, v___y_2223_, v___y_2224_);
lean_dec(v___y_2224_);
lean_dec_ref(v___y_2223_);
lean_dec_ref(v_as_2219_);
lean_dec(v___x_2218_);
return v_res_2228_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00Lean_checkTrustEvalAsAxioms_spec__3(lean_object* v___x_2229_, lean_object* v___x_2230_, lean_object* v___x_2231_, lean_object* v_as_2232_, lean_object* v_j_2233_){
_start:
{
uint8_t v___y_2239_; lean_object* v___x_2241_; uint8_t v___x_2242_; 
v___x_2241_ = lean_array_get_size(v_as_2232_);
v___x_2242_ = lean_nat_dec_lt(v_j_2233_, v___x_2241_);
if (v___x_2242_ == 0)
{
lean_object* v___x_2243_; 
lean_dec(v_j_2233_);
v___x_2243_ = lean_box(0);
return v___x_2243_;
}
else
{
lean_object* v___x_2244_; lean_object* v_fst_2245_; lean_object* v___x_2246_; uint8_t v___x_2247_; 
v___x_2244_ = lean_array_fget_borrowed(v_as_2232_, v_j_2233_);
v_fst_2245_ = lean_ctor_get(v___x_2244_, 0);
v___x_2246_ = lean_unsigned_to_nat(0u);
v___x_2247_ = lean_nat_dec_eq(v___x_2230_, v___x_2246_);
if (lean_obj_tag(v___x_2229_) == 0)
{
v___y_2239_ = v___x_2247_;
goto v___jp_2238_;
}
else
{
lean_object* v___x_2248_; uint8_t v___x_2249_; 
v___x_2248_ = l_Lean_Syntax_getPos_x3f(v_fst_2245_, v___x_2247_);
v___x_2249_ = l_instBEqOption_beq___at___00Lean_checkTrustEvalAsAxioms_spec__2(v___x_2248_, v___x_2229_);
lean_dec(v___x_2248_);
if (v___x_2249_ == 0)
{
goto v___jp_2234_;
}
else
{
lean_object* v___x_2250_; uint8_t v___x_2251_; 
v___x_2250_ = l_Lean_Syntax_getTailPos_x3f(v_fst_2245_, v___x_2247_);
v___x_2251_ = l_instBEqOption_beq___at___00Lean_checkTrustEvalAsAxioms_spec__2(v___x_2250_, v___x_2231_);
lean_dec(v___x_2250_);
v___y_2239_ = v___x_2251_;
goto v___jp_2238_;
}
}
}
v___jp_2234_:
{
lean_object* v___x_2235_; lean_object* v___x_2236_; 
v___x_2235_ = lean_unsigned_to_nat(1u);
v___x_2236_ = lean_nat_add(v_j_2233_, v___x_2235_);
lean_dec(v_j_2233_);
v_j_2233_ = v___x_2236_;
goto _start;
}
v___jp_2238_:
{
if (v___y_2239_ == 0)
{
goto v___jp_2234_;
}
else
{
lean_object* v___x_2240_; 
v___x_2240_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2240_, 0, v_j_2233_);
return v___x_2240_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00Lean_checkTrustEvalAsAxioms_spec__3___boxed(lean_object* v___x_2252_, lean_object* v___x_2253_, lean_object* v___x_2254_, lean_object* v_as_2255_, lean_object* v_j_2256_){
_start:
{
lean_object* v_res_2257_; 
v_res_2257_ = l_Array_findIdx_x3f_loop___at___00Lean_checkTrustEvalAsAxioms_spec__3(v___x_2252_, v___x_2253_, v___x_2254_, v_as_2255_, v_j_2256_);
lean_dec_ref(v_as_2255_);
lean_dec(v___x_2254_);
lean_dec(v___x_2253_);
lean_dec(v___x_2252_);
return v_res_2257_;
}
}
LEAN_EXPORT uint8_t l_List_any___at___00Lean_checkTrustEvalAsAxioms_spec__1(lean_object* v___x_2258_, lean_object* v_x_2259_){
_start:
{
if (lean_obj_tag(v_x_2259_) == 0)
{
uint8_t v___x_2260_; 
v___x_2260_ = 0;
return v___x_2260_;
}
else
{
lean_object* v_head_2261_; lean_object* v_tail_2262_; uint8_t v___x_2263_; 
v_head_2261_ = lean_ctor_get(v_x_2259_, 0);
v_tail_2262_ = lean_ctor_get(v_x_2259_, 1);
v___x_2263_ = l_Lean_Name_isPrefixOf(v___x_2258_, v_head_2261_);
if (v___x_2263_ == 0)
{
v_x_2259_ = v_tail_2262_;
goto _start;
}
else
{
return v___x_2263_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_any___at___00Lean_checkTrustEvalAsAxioms_spec__1___boxed(lean_object* v___x_2265_, lean_object* v_x_2266_){
_start:
{
uint8_t v_res_2267_; lean_object* v_r_2268_; 
v_res_2267_ = l_List_any___at___00Lean_checkTrustEvalAsAxioms_spec__1(v___x_2265_, v_x_2266_);
lean_dec(v_x_2266_);
lean_dec(v___x_2265_);
v_r_2268_ = lean_box(v_res_2267_);
return v_r_2268_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__4___redArg(lean_object* v___x_2269_, lean_object* v___x_2270_, lean_object* v___x_2271_, lean_object* v_as_2272_, size_t v_sz_2273_, size_t v_i_2274_, lean_object* v_b_2275_){
_start:
{
lean_object* v_a_2278_; uint8_t v___x_2282_; 
v___x_2282_ = lean_usize_dec_lt(v_i_2274_, v_sz_2273_);
if (v___x_2282_ == 0)
{
lean_object* v___x_2283_; 
v___x_2283_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2283_, 0, v_b_2275_);
return v___x_2283_;
}
else
{
lean_object* v_a_2284_; lean_object* v___x_2285_; 
v_a_2284_ = lean_array_uget_borrowed(v_as_2272_, v_i_2274_);
v___x_2285_ = l_Lean_nativeComputationAxiomPrefix_x3f(v_a_2284_);
if (lean_obj_tag(v___x_2285_) == 1)
{
lean_object* v_val_2286_; lean_object* v___x_2287_; uint8_t v___x_2288_; 
v_val_2286_ = lean_ctor_get(v___x_2285_, 0);
lean_inc(v_val_2286_);
lean_dec_ref_known(v___x_2285_, 1);
v___x_2287_ = l_Lean_privateToUserName(v_val_2286_);
v___x_2288_ = l_List_any___at___00Lean_checkTrustEvalAsAxioms_spec__1(v___x_2287_, v___x_2269_);
lean_dec(v___x_2287_);
if (v___x_2288_ == 0)
{
v_a_2278_ = v_b_2275_;
goto v___jp_2277_;
}
else
{
lean_object* v___x_2289_; 
v___x_2289_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___x_2270_, v_a_2284_);
if (lean_obj_tag(v___x_2289_) == 1)
{
lean_object* v_val_2290_; lean_object* v___x_2291_; uint8_t v___x_2292_; lean_object* v___x_2293_; lean_object* v___x_2294_; lean_object* v___x_2295_; 
v_val_2290_ = lean_ctor_get(v___x_2289_, 0);
lean_inc(v_val_2290_);
lean_dec_ref_known(v___x_2289_, 1);
v___x_2291_ = lean_unsigned_to_nat(0u);
v___x_2292_ = lean_nat_dec_eq(v___x_2271_, v___x_2291_);
v___x_2293_ = l_Lean_Syntax_getPos_x3f(v_val_2290_, v___x_2292_);
v___x_2294_ = l_Lean_Syntax_getTailPos_x3f(v_val_2290_, v___x_2292_);
v___x_2295_ = l_Array_findIdx_x3f_loop___at___00Lean_checkTrustEvalAsAxioms_spec__3(v___x_2293_, v___x_2271_, v___x_2294_, v_b_2275_, v___x_2291_);
lean_dec(v___x_2294_);
lean_dec(v___x_2293_);
if (lean_obj_tag(v___x_2295_) == 1)
{
lean_object* v_val_2296_; lean_object* v___x_2297_; uint8_t v___x_2298_; 
lean_dec(v_val_2290_);
v_val_2296_ = lean_ctor_get(v___x_2295_, 0);
lean_inc(v_val_2296_);
lean_dec_ref_known(v___x_2295_, 1);
v___x_2297_ = lean_array_get_size(v_b_2275_);
v___x_2298_ = lean_nat_dec_lt(v_val_2296_, v___x_2297_);
if (v___x_2298_ == 0)
{
lean_dec(v_val_2296_);
v_a_2278_ = v_b_2275_;
goto v___jp_2277_;
}
else
{
lean_object* v_v_2299_; lean_object* v_fst_2300_; lean_object* v_snd_2301_; lean_object* v___x_2303_; uint8_t v_isShared_2304_; uint8_t v_isSharedCheck_2312_; 
v_v_2299_ = lean_array_fget(v_b_2275_, v_val_2296_);
v_fst_2300_ = lean_ctor_get(v_v_2299_, 0);
v_snd_2301_ = lean_ctor_get(v_v_2299_, 1);
v_isSharedCheck_2312_ = !lean_is_exclusive(v_v_2299_);
if (v_isSharedCheck_2312_ == 0)
{
v___x_2303_ = v_v_2299_;
v_isShared_2304_ = v_isSharedCheck_2312_;
goto v_resetjp_2302_;
}
else
{
lean_inc(v_snd_2301_);
lean_inc(v_fst_2300_);
lean_dec(v_v_2299_);
v___x_2303_ = lean_box(0);
v_isShared_2304_ = v_isSharedCheck_2312_;
goto v_resetjp_2302_;
}
v_resetjp_2302_:
{
lean_object* v___x_2305_; lean_object* v_xs_x27_2306_; lean_object* v___x_2307_; lean_object* v___x_2309_; 
v___x_2305_ = lean_box(0);
v_xs_x27_2306_ = lean_array_fset(v_b_2275_, v_val_2296_, v___x_2305_);
lean_inc(v_a_2284_);
v___x_2307_ = lean_array_push(v_snd_2301_, v_a_2284_);
if (v_isShared_2304_ == 0)
{
lean_ctor_set(v___x_2303_, 1, v___x_2307_);
v___x_2309_ = v___x_2303_;
goto v_reusejp_2308_;
}
else
{
lean_object* v_reuseFailAlloc_2311_; 
v_reuseFailAlloc_2311_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2311_, 0, v_fst_2300_);
lean_ctor_set(v_reuseFailAlloc_2311_, 1, v___x_2307_);
v___x_2309_ = v_reuseFailAlloc_2311_;
goto v_reusejp_2308_;
}
v_reusejp_2308_:
{
lean_object* v___x_2310_; 
v___x_2310_ = lean_array_fset(v_xs_x27_2306_, v_val_2296_, v___x_2309_);
lean_dec(v_val_2296_);
v_a_2278_ = v___x_2310_;
goto v___jp_2277_;
}
}
}
}
else
{
lean_object* v___x_2313_; lean_object* v___x_2314_; lean_object* v___x_2315_; lean_object* v___x_2316_; lean_object* v___x_2317_; 
lean_dec(v___x_2295_);
v___x_2313_ = lean_unsigned_to_nat(1u);
v___x_2314_ = lean_mk_empty_array_with_capacity(v___x_2313_);
lean_inc(v_a_2284_);
v___x_2315_ = lean_array_push(v___x_2314_, v_a_2284_);
v___x_2316_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2316_, 0, v_val_2290_);
lean_ctor_set(v___x_2316_, 1, v___x_2315_);
v___x_2317_ = lean_array_push(v_b_2275_, v___x_2316_);
v_a_2278_ = v___x_2317_;
goto v___jp_2277_;
}
}
else
{
lean_dec(v___x_2289_);
v_a_2278_ = v_b_2275_;
goto v___jp_2277_;
}
}
}
else
{
lean_dec(v___x_2285_);
v_a_2278_ = v_b_2275_;
goto v___jp_2277_;
}
}
v___jp_2277_:
{
size_t v___x_2279_; size_t v___x_2280_; 
v___x_2279_ = ((size_t)1ULL);
v___x_2280_ = lean_usize_add(v_i_2274_, v___x_2279_);
v_i_2274_ = v___x_2280_;
v_b_2275_ = v_a_2278_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__4___redArg___boxed(lean_object* v___x_2318_, lean_object* v___x_2319_, lean_object* v___x_2320_, lean_object* v_as_2321_, lean_object* v_sz_2322_, lean_object* v_i_2323_, lean_object* v_b_2324_, lean_object* v___y_2325_){
_start:
{
size_t v_sz_boxed_2326_; size_t v_i_boxed_2327_; lean_object* v_res_2328_; 
v_sz_boxed_2326_ = lean_unbox_usize(v_sz_2322_);
lean_dec(v_sz_2322_);
v_i_boxed_2327_ = lean_unbox_usize(v_i_2323_);
lean_dec(v_i_2323_);
v_res_2328_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__4___redArg(v___x_2318_, v___x_2319_, v___x_2320_, v_as_2321_, v_sz_boxed_2326_, v_i_boxed_2327_, v_b_2324_);
lean_dec_ref(v_as_2321_);
lean_dec(v___x_2320_);
lean_dec(v___x_2319_);
lean_dec(v___x_2318_);
return v_res_2328_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_checkTrustEvalAsAxioms_spec__0(lean_object* v_a_2329_, lean_object* v_a_2330_){
_start:
{
if (lean_obj_tag(v_a_2329_) == 0)
{
lean_object* v___x_2331_; 
v___x_2331_ = l_List_reverse___redArg(v_a_2330_);
return v___x_2331_;
}
else
{
lean_object* v_head_2332_; lean_object* v_tail_2333_; lean_object* v___x_2335_; uint8_t v_isShared_2336_; uint8_t v_isSharedCheck_2343_; 
v_head_2332_ = lean_ctor_get(v_a_2329_, 0);
v_tail_2333_ = lean_ctor_get(v_a_2329_, 1);
v_isSharedCheck_2343_ = !lean_is_exclusive(v_a_2329_);
if (v_isSharedCheck_2343_ == 0)
{
v___x_2335_ = v_a_2329_;
v_isShared_2336_ = v_isSharedCheck_2343_;
goto v_resetjp_2334_;
}
else
{
lean_inc(v_tail_2333_);
lean_inc(v_head_2332_);
lean_dec(v_a_2329_);
v___x_2335_ = lean_box(0);
v_isShared_2336_ = v_isSharedCheck_2343_;
goto v_resetjp_2334_;
}
v_resetjp_2334_:
{
lean_object* v___x_2337_; lean_object* v___x_2338_; lean_object* v___x_2340_; 
v___x_2337_ = l_Lean_Name_eraseMacroScopes(v_head_2332_);
lean_dec(v_head_2332_);
v___x_2338_ = l_Lean_privateToUserName(v___x_2337_);
if (v_isShared_2336_ == 0)
{
lean_ctor_set(v___x_2335_, 1, v_a_2330_);
lean_ctor_set(v___x_2335_, 0, v___x_2338_);
v___x_2340_ = v___x_2335_;
goto v_reusejp_2339_;
}
else
{
lean_object* v_reuseFailAlloc_2342_; 
v_reuseFailAlloc_2342_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2342_, 0, v___x_2338_);
lean_ctor_set(v_reuseFailAlloc_2342_, 1, v_a_2330_);
v___x_2340_ = v_reuseFailAlloc_2342_;
goto v_reusejp_2339_;
}
v_reusejp_2339_:
{
v_a_2329_ = v_tail_2333_;
v_a_2330_ = v___x_2340_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_checkTrustEvalAsAxioms(lean_object* v_decl_2346_, lean_object* v_a_2347_, lean_object* v_a_2348_){
_start:
{
lean_object* v___x_2350_; lean_object* v___x_2351_; uint8_t v___x_2352_; 
v___x_2350_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_2347_);
v___x_2351_ = l_Lean_trustEvalAsAxioms;
v___x_2352_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v___x_2350_, v___x_2351_);
lean_dec_ref(v___x_2350_);
if (v___x_2352_ == 0)
{
lean_object* v___x_2353_; lean_object* v___x_2354_; lean_object* v___x_2355_; uint8_t v___x_2356_; 
lean_inc(v_decl_2346_);
v___x_2353_ = l_Lean_Declaration_getNativeComputationAxioms(v_decl_2346_);
v___x_2354_ = lean_array_get_size(v___x_2353_);
v___x_2355_ = lean_unsigned_to_nat(0u);
v___x_2356_ = lean_nat_dec_eq(v___x_2354_, v___x_2355_);
if (v___x_2356_ == 0)
{
lean_object* v___x_2357_; lean_object* v___x_2358_; lean_object* v_env_2359_; lean_object* v___x_2360_; lean_object* v_asyncMode_2361_; lean_object* v___x_2362_; lean_object* v___x_2363_; lean_object* v___x_2364_; lean_object* v___x_2365_; lean_object* v___x_2366_; lean_object* v___x_2367_; size_t v_sz_2368_; size_t v___x_2369_; lean_object* v___x_2370_; 
v___x_2357_ = lean_box(1);
v___x_2358_ = lean_st_ref_get(v_a_2348_);
v_env_2359_ = lean_ctor_get(v___x_2358_, 0);
lean_inc_ref(v_env_2359_);
lean_dec(v___x_2358_);
v___x_2360_ = l_Lean_nativeComputationRefExt;
v_asyncMode_2361_ = lean_ctor_get(v___x_2360_, 2);
v___x_2362_ = lean_box(0);
v___x_2363_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_2357_, v___x_2360_, v_env_2359_, v_asyncMode_2361_, v___x_2362_, v___x_2356_);
lean_dec_ref(v_env_2359_);
v___x_2364_ = l_Lean_Declaration_getNames(v_decl_2346_);
v___x_2365_ = lean_box(0);
v___x_2366_ = l_List_mapTR_loop___at___00Lean_checkTrustEvalAsAxioms_spec__0(v___x_2364_, v___x_2365_);
v___x_2367_ = ((lean_object*)(l_Lean_checkTrustEvalAsAxioms___closed__0));
v_sz_2368_ = lean_array_size(v___x_2353_);
v___x_2369_ = ((size_t)0ULL);
v___x_2370_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__4___redArg(v___x_2366_, v___x_2363_, v___x_2354_, v___x_2353_, v_sz_2368_, v___x_2369_, v___x_2367_);
lean_dec_ref(v___x_2353_);
lean_dec(v___x_2363_);
lean_dec(v___x_2366_);
if (lean_obj_tag(v___x_2370_) == 0)
{
lean_object* v_a_2371_; lean_object* v___x_2372_; size_t v_sz_2373_; lean_object* v___x_2374_; 
v_a_2371_ = lean_ctor_get(v___x_2370_, 0);
lean_inc(v_a_2371_);
lean_dec_ref_known(v___x_2370_, 1);
v___x_2372_ = lean_box(0);
v_sz_2373_ = lean_array_size(v_a_2371_);
v___x_2374_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7(v___x_2354_, v_a_2371_, v_sz_2373_, v___x_2369_, v___x_2372_, v_a_2347_, v_a_2348_);
lean_dec(v_a_2371_);
if (lean_obj_tag(v___x_2374_) == 0)
{
lean_object* v___x_2376_; uint8_t v_isShared_2377_; uint8_t v_isSharedCheck_2381_; 
v_isSharedCheck_2381_ = !lean_is_exclusive(v___x_2374_);
if (v_isSharedCheck_2381_ == 0)
{
lean_object* v_unused_2382_; 
v_unused_2382_ = lean_ctor_get(v___x_2374_, 0);
lean_dec(v_unused_2382_);
v___x_2376_ = v___x_2374_;
v_isShared_2377_ = v_isSharedCheck_2381_;
goto v_resetjp_2375_;
}
else
{
lean_dec(v___x_2374_);
v___x_2376_ = lean_box(0);
v_isShared_2377_ = v_isSharedCheck_2381_;
goto v_resetjp_2375_;
}
v_resetjp_2375_:
{
lean_object* v___x_2379_; 
if (v_isShared_2377_ == 0)
{
lean_ctor_set(v___x_2376_, 0, v___x_2372_);
v___x_2379_ = v___x_2376_;
goto v_reusejp_2378_;
}
else
{
lean_object* v_reuseFailAlloc_2380_; 
v_reuseFailAlloc_2380_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2380_, 0, v___x_2372_);
v___x_2379_ = v_reuseFailAlloc_2380_;
goto v_reusejp_2378_;
}
v_reusejp_2378_:
{
return v___x_2379_;
}
}
}
else
{
return v___x_2374_;
}
}
else
{
lean_object* v_a_2383_; lean_object* v___x_2385_; uint8_t v_isShared_2386_; uint8_t v_isSharedCheck_2390_; 
v_a_2383_ = lean_ctor_get(v___x_2370_, 0);
v_isSharedCheck_2390_ = !lean_is_exclusive(v___x_2370_);
if (v_isSharedCheck_2390_ == 0)
{
v___x_2385_ = v___x_2370_;
v_isShared_2386_ = v_isSharedCheck_2390_;
goto v_resetjp_2384_;
}
else
{
lean_inc(v_a_2383_);
lean_dec(v___x_2370_);
v___x_2385_ = lean_box(0);
v_isShared_2386_ = v_isSharedCheck_2390_;
goto v_resetjp_2384_;
}
v_resetjp_2384_:
{
lean_object* v___x_2388_; 
if (v_isShared_2386_ == 0)
{
v___x_2388_ = v___x_2385_;
goto v_reusejp_2387_;
}
else
{
lean_object* v_reuseFailAlloc_2389_; 
v_reuseFailAlloc_2389_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2389_, 0, v_a_2383_);
v___x_2388_ = v_reuseFailAlloc_2389_;
goto v_reusejp_2387_;
}
v_reusejp_2387_:
{
return v___x_2388_;
}
}
}
}
else
{
lean_object* v___x_2391_; lean_object* v___x_2392_; 
lean_dec_ref(v___x_2353_);
lean_dec(v_decl_2346_);
v___x_2391_ = lean_box(0);
v___x_2392_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2392_, 0, v___x_2391_);
return v___x_2392_;
}
}
else
{
lean_object* v___x_2393_; lean_object* v___x_2394_; 
lean_dec(v_decl_2346_);
v___x_2393_ = lean_box(0);
v___x_2394_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2394_, 0, v___x_2393_);
return v___x_2394_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_checkTrustEvalAsAxioms___boxed(lean_object* v_decl_2395_, lean_object* v_a_2396_, lean_object* v_a_2397_, lean_object* v_a_2398_){
_start:
{
lean_object* v_res_2399_; 
v_res_2399_ = l_Lean_checkTrustEvalAsAxioms(v_decl_2395_, v_a_2396_, v_a_2397_);
lean_dec(v_a_2397_);
lean_dec_ref(v_a_2396_);
return v_res_2399_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__4(lean_object* v___x_2400_, lean_object* v___x_2401_, lean_object* v___x_2402_, lean_object* v_as_2403_, size_t v_sz_2404_, size_t v_i_2405_, lean_object* v_b_2406_, lean_object* v___y_2407_, lean_object* v___y_2408_){
_start:
{
lean_object* v___x_2410_; 
v___x_2410_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__4___redArg(v___x_2400_, v___x_2401_, v___x_2402_, v_as_2403_, v_sz_2404_, v_i_2405_, v_b_2406_);
return v___x_2410_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__4___boxed(lean_object* v___x_2411_, lean_object* v___x_2412_, lean_object* v___x_2413_, lean_object* v_as_2414_, lean_object* v_sz_2415_, lean_object* v_i_2416_, lean_object* v_b_2417_, lean_object* v___y_2418_, lean_object* v___y_2419_, lean_object* v___y_2420_){
_start:
{
size_t v_sz_boxed_2421_; size_t v_i_boxed_2422_; lean_object* v_res_2423_; 
v_sz_boxed_2421_ = lean_unbox_usize(v_sz_2415_);
lean_dec(v_sz_2415_);
v_i_boxed_2422_ = lean_unbox_usize(v_i_2416_);
lean_dec(v_i_2416_);
v_res_2423_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__4(v___x_2411_, v___x_2412_, v___x_2413_, v_as_2414_, v_sz_boxed_2421_, v_i_boxed_2422_, v_b_2417_, v___y_2418_, v___y_2419_);
lean_dec(v___y_2419_);
lean_dec_ref(v___y_2418_);
lean_dec_ref(v_as_2414_);
lean_dec(v___x_2413_);
lean_dec(v___x_2412_);
lean_dec(v___x_2411_);
return v_res_2423_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_2473_; uint8_t v___x_2474_; lean_object* v___x_2475_; lean_object* v___x_2476_; 
v___x_2473_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_initFn___closed__1_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2_));
v___x_2474_ = 0;
v___x_2475_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_initFn___closed__20_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2_));
v___x_2476_ = l_Lean_registerTraceClass(v___x_2473_, v___x_2474_, v___x_2475_);
return v___x_2476_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2____boxed(lean_object* v_a_2477_){
_start:
{
lean_object* v_res_2478_; 
v_res_2478_ = l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2_();
return v_res_2478_;
}
}
LEAN_EXPORT lean_object* l_Lean_recordOriginalConstKind(lean_object* v_env_2479_, lean_object* v_declName_2480_, uint8_t v_kind_2481_){
_start:
{
lean_object* v___x_2482_; uint8_t v___x_2483_; lean_object* v___x_2484_; lean_object* v___x_2485_; 
v___x_2482_ = l___private_Lean_OriginalConstKind_0__Lean_privateConstKindsExt;
v___x_2483_ = 0;
v___x_2484_ = lean_box(v_kind_2481_);
v___x_2485_ = l_Lean_MapDeclarationExtension_insert___redArg(v___x_2482_, v_env_2479_, v_declName_2480_, v___x_2484_, v___x_2483_);
return v___x_2485_;
}
}
LEAN_EXPORT lean_object* l_Lean_recordOriginalConstKind___boxed(lean_object* v_env_2486_, lean_object* v_declName_2487_, lean_object* v_kind_2488_){
_start:
{
uint8_t v_kind_boxed_2489_; lean_object* v_res_2490_; 
v_kind_boxed_2489_ = lean_unbox(v_kind_2488_);
v_res_2490_ = l_Lean_recordOriginalConstKind(v_env_2486_, v_declName_2487_, v_kind_boxed_2489_);
return v_res_2490_;
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(lean_object* v_env_2491_, lean_object* v___y_2492_){
_start:
{
lean_object* v___x_2494_; lean_object* v_nextMacroScope_2495_; lean_object* v_ngen_2496_; lean_object* v_auxDeclNGen_2497_; lean_object* v_traceState_2498_; lean_object* v_recordedDeps_2499_; lean_object* v_messages_2500_; lean_object* v_infoState_2501_; lean_object* v_snapshotTasks_2502_; lean_object* v___x_2504_; uint8_t v_isShared_2505_; uint8_t v_isSharedCheck_2513_; 
v___x_2494_ = lean_st_ref_take(v___y_2492_);
v_nextMacroScope_2495_ = lean_ctor_get(v___x_2494_, 1);
v_ngen_2496_ = lean_ctor_get(v___x_2494_, 2);
v_auxDeclNGen_2497_ = lean_ctor_get(v___x_2494_, 3);
v_traceState_2498_ = lean_ctor_get(v___x_2494_, 4);
v_recordedDeps_2499_ = lean_ctor_get(v___x_2494_, 6);
v_messages_2500_ = lean_ctor_get(v___x_2494_, 7);
v_infoState_2501_ = lean_ctor_get(v___x_2494_, 8);
v_snapshotTasks_2502_ = lean_ctor_get(v___x_2494_, 9);
v_isSharedCheck_2513_ = !lean_is_exclusive(v___x_2494_);
if (v_isSharedCheck_2513_ == 0)
{
lean_object* v_unused_2514_; lean_object* v_unused_2515_; 
v_unused_2514_ = lean_ctor_get(v___x_2494_, 5);
lean_dec(v_unused_2514_);
v_unused_2515_ = lean_ctor_get(v___x_2494_, 0);
lean_dec(v_unused_2515_);
v___x_2504_ = v___x_2494_;
v_isShared_2505_ = v_isSharedCheck_2513_;
goto v_resetjp_2503_;
}
else
{
lean_inc(v_snapshotTasks_2502_);
lean_inc(v_infoState_2501_);
lean_inc(v_messages_2500_);
lean_inc(v_recordedDeps_2499_);
lean_inc(v_traceState_2498_);
lean_inc(v_auxDeclNGen_2497_);
lean_inc(v_ngen_2496_);
lean_inc(v_nextMacroScope_2495_);
lean_dec(v___x_2494_);
v___x_2504_ = lean_box(0);
v_isShared_2505_ = v_isSharedCheck_2513_;
goto v_resetjp_2503_;
}
v_resetjp_2503_:
{
lean_object* v___x_2506_; lean_object* v___x_2507_; lean_object* v___x_2509_; 
v___x_2506_ = lean_box(0);
v___x_2507_ = lean_obj_once(&l_Lean_snapshotEnvLinterOptions___closed__2, &l_Lean_snapshotEnvLinterOptions___closed__2_once, _init_l_Lean_snapshotEnvLinterOptions___closed__2);
if (v_isShared_2505_ == 0)
{
lean_ctor_set(v___x_2504_, 5, v___x_2507_);
lean_ctor_set(v___x_2504_, 0, v_env_2491_);
v___x_2509_ = v___x_2504_;
goto v_reusejp_2508_;
}
else
{
lean_object* v_reuseFailAlloc_2512_; 
v_reuseFailAlloc_2512_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2512_, 0, v_env_2491_);
lean_ctor_set(v_reuseFailAlloc_2512_, 1, v_nextMacroScope_2495_);
lean_ctor_set(v_reuseFailAlloc_2512_, 2, v_ngen_2496_);
lean_ctor_set(v_reuseFailAlloc_2512_, 3, v_auxDeclNGen_2497_);
lean_ctor_set(v_reuseFailAlloc_2512_, 4, v_traceState_2498_);
lean_ctor_set(v_reuseFailAlloc_2512_, 5, v___x_2507_);
lean_ctor_set(v_reuseFailAlloc_2512_, 6, v_recordedDeps_2499_);
lean_ctor_set(v_reuseFailAlloc_2512_, 7, v_messages_2500_);
lean_ctor_set(v_reuseFailAlloc_2512_, 8, v_infoState_2501_);
lean_ctor_set(v_reuseFailAlloc_2512_, 9, v_snapshotTasks_2502_);
v___x_2509_ = v_reuseFailAlloc_2512_;
goto v_reusejp_2508_;
}
v_reusejp_2508_:
{
lean_object* v___x_2510_; lean_object* v___x_2511_; 
v___x_2510_ = lean_st_ref_put(v___y_2492_, v___x_2509_);
v___x_2511_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2511_, 0, v___x_2506_);
return v___x_2511_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg___boxed(lean_object* v_env_2516_, lean_object* v___y_2517_, lean_object* v___y_2518_){
_start:
{
lean_object* v_res_2519_; 
v_res_2519_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v_env_2516_, v___y_2517_);
lean_dec(v___y_2517_);
return v_res_2519_;
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1(lean_object* v_env_2520_, lean_object* v___y_2521_, lean_object* v___y_2522_){
_start:
{
lean_object* v___x_2524_; 
v___x_2524_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v_env_2520_, v___y_2522_);
return v___x_2524_;
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___boxed(lean_object* v_env_2525_, lean_object* v___y_2526_, lean_object* v___y_2527_, lean_object* v___y_2528_){
_start:
{
lean_object* v_res_2529_; 
v_res_2529_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1(v_env_2525_, v___y_2526_, v___y_2527_);
lean_dec(v___y_2527_);
lean_dec_ref(v___y_2526_);
return v_res_2529_;
}
}
static lean_object* _init_l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_2530_; lean_object* v___x_2531_; lean_object* v___x_2532_; 
v___x_2530_ = lean_box(0);
v___x_2531_ = l_Lean_interruptExceptionId;
v___x_2532_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2532_, 0, v___x_2531_);
lean_ctor_set(v___x_2532_, 1, v___x_2530_);
return v___x_2532_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3___redArg(){
_start:
{
lean_object* v___x_2534_; lean_object* v___x_2535_; 
v___x_2534_ = lean_obj_once(&l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3___redArg___closed__0, &l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3___redArg___closed__0_once, _init_l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3___redArg___closed__0);
v___x_2535_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2535_, 0, v___x_2534_);
return v___x_2535_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3___redArg___boxed(lean_object* v___y_2536_){
_start:
{
lean_object* v_res_2537_; 
v_res_2537_ = l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3___redArg();
return v_res_2537_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__2___redArg(lean_object* v_msg_2538_, lean_object* v___y_2539_, lean_object* v___y_2540_){
_start:
{
lean_object* v_ref_2542_; lean_object* v___x_2543_; lean_object* v_a_2544_; lean_object* v___x_2546_; uint8_t v_isShared_2547_; uint8_t v_isSharedCheck_2552_; 
v_ref_2542_ = lean_ctor_get(v___y_2539_, 2);
v___x_2543_ = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15(v_msg_2538_, v___y_2539_, v___y_2540_);
v_a_2544_ = lean_ctor_get(v___x_2543_, 0);
v_isSharedCheck_2552_ = !lean_is_exclusive(v___x_2543_);
if (v_isSharedCheck_2552_ == 0)
{
v___x_2546_ = v___x_2543_;
v_isShared_2547_ = v_isSharedCheck_2552_;
goto v_resetjp_2545_;
}
else
{
lean_inc(v_a_2544_);
lean_dec(v___x_2543_);
v___x_2546_ = lean_box(0);
v_isShared_2547_ = v_isSharedCheck_2552_;
goto v_resetjp_2545_;
}
v_resetjp_2545_:
{
lean_object* v___x_2548_; lean_object* v___x_2550_; 
lean_inc(v_ref_2542_);
v___x_2548_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2548_, 0, v_ref_2542_);
lean_ctor_set(v___x_2548_, 1, v_a_2544_);
if (v_isShared_2547_ == 0)
{
lean_ctor_set_tag(v___x_2546_, 1);
lean_ctor_set(v___x_2546_, 0, v___x_2548_);
v___x_2550_ = v___x_2546_;
goto v_reusejp_2549_;
}
else
{
lean_object* v_reuseFailAlloc_2551_; 
v_reuseFailAlloc_2551_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2551_, 0, v___x_2548_);
v___x_2550_ = v_reuseFailAlloc_2551_;
goto v_reusejp_2549_;
}
v_reusejp_2549_:
{
return v___x_2550_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_msg_2553_, lean_object* v___y_2554_, lean_object* v___y_2555_, lean_object* v___y_2556_){
_start:
{
lean_object* v_res_2557_; 
v_res_2557_ = l_Lean_throwError___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__2___redArg(v_msg_2553_, v___y_2554_, v___y_2555_);
lean_dec(v___y_2555_);
lean_dec_ref(v___y_2554_);
return v_res_2557_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0___redArg(lean_object* v_ex_2558_, lean_object* v___y_2559_, lean_object* v___y_2560_){
_start:
{
lean_object* v___y_2563_; lean_object* v___y_2564_; 
if (lean_obj_tag(v_ex_2558_) == 16)
{
lean_object* v___x_2568_; lean_object* v_a_2569_; lean_object* v___x_2571_; uint8_t v_isShared_2572_; uint8_t v_isSharedCheck_2576_; 
v___x_2568_ = l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3___redArg();
v_a_2569_ = lean_ctor_get(v___x_2568_, 0);
v_isSharedCheck_2576_ = !lean_is_exclusive(v___x_2568_);
if (v_isSharedCheck_2576_ == 0)
{
v___x_2571_ = v___x_2568_;
v_isShared_2572_ = v_isSharedCheck_2576_;
goto v_resetjp_2570_;
}
else
{
lean_inc(v_a_2569_);
lean_dec(v___x_2568_);
v___x_2571_ = lean_box(0);
v_isShared_2572_ = v_isSharedCheck_2576_;
goto v_resetjp_2570_;
}
v_resetjp_2570_:
{
lean_object* v___x_2574_; 
if (v_isShared_2572_ == 0)
{
v___x_2574_ = v___x_2571_;
goto v_reusejp_2573_;
}
else
{
lean_object* v_reuseFailAlloc_2575_; 
v_reuseFailAlloc_2575_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2575_, 0, v_a_2569_);
v___x_2574_ = v_reuseFailAlloc_2575_;
goto v_reusejp_2573_;
}
v_reusejp_2573_:
{
return v___x_2574_;
}
}
}
else
{
v___y_2563_ = v___y_2559_;
v___y_2564_ = v___y_2560_;
goto v___jp_2562_;
}
v___jp_2562_:
{
lean_object* v___x_2565_; lean_object* v___x_2566_; lean_object* v___x_2567_; 
v___x_2565_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_2563_);
v___x_2566_ = l_Lean_Kernel_Exception_toMessageData(v_ex_2558_, v___x_2565_);
v___x_2567_ = l_Lean_throwError___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__2___redArg(v___x_2566_, v___y_2563_, v___y_2564_);
return v___x_2567_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0___redArg___boxed(lean_object* v_ex_2577_, lean_object* v___y_2578_, lean_object* v___y_2579_, lean_object* v___y_2580_){
_start:
{
lean_object* v_res_2581_; 
v_res_2581_ = l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0___redArg(v_ex_2577_, v___y_2578_, v___y_2579_);
lean_dec(v___y_2579_);
lean_dec_ref(v___y_2578_);
return v_res_2581_;
}
}
LEAN_EXPORT lean_object* l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___redArg(lean_object* v_x_2582_, lean_object* v___y_2583_, lean_object* v___y_2584_){
_start:
{
if (lean_obj_tag(v_x_2582_) == 0)
{
lean_object* v_a_2586_; lean_object* v___x_2587_; 
v_a_2586_ = lean_ctor_get(v_x_2582_, 0);
lean_inc(v_a_2586_);
lean_dec_ref_known(v_x_2582_, 1);
v___x_2587_ = l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0___redArg(v_a_2586_, v___y_2583_, v___y_2584_);
return v___x_2587_;
}
else
{
lean_object* v_a_2588_; lean_object* v___x_2590_; uint8_t v_isShared_2591_; uint8_t v_isSharedCheck_2595_; 
v_a_2588_ = lean_ctor_get(v_x_2582_, 0);
v_isSharedCheck_2595_ = !lean_is_exclusive(v_x_2582_);
if (v_isSharedCheck_2595_ == 0)
{
v___x_2590_ = v_x_2582_;
v_isShared_2591_ = v_isSharedCheck_2595_;
goto v_resetjp_2589_;
}
else
{
lean_inc(v_a_2588_);
lean_dec(v_x_2582_);
v___x_2590_ = lean_box(0);
v_isShared_2591_ = v_isSharedCheck_2595_;
goto v_resetjp_2589_;
}
v_resetjp_2589_:
{
lean_object* v___x_2593_; 
if (v_isShared_2591_ == 0)
{
lean_ctor_set_tag(v___x_2590_, 0);
v___x_2593_ = v___x_2590_;
goto v_reusejp_2592_;
}
else
{
lean_object* v_reuseFailAlloc_2594_; 
v_reuseFailAlloc_2594_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2594_, 0, v_a_2588_);
v___x_2593_ = v_reuseFailAlloc_2594_;
goto v_reusejp_2592_;
}
v_reusejp_2592_:
{
return v___x_2593_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___redArg___boxed(lean_object* v_x_2596_, lean_object* v___y_2597_, lean_object* v___y_2598_, lean_object* v___y_2599_){
_start:
{
lean_object* v_res_2600_; 
v_res_2600_ = l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___redArg(v_x_2596_, v___y_2597_, v___y_2598_);
lean_dec(v___y_2598_);
lean_dec_ref(v___y_2597_);
return v_res_2600_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__3(void){
_start:
{
lean_object* v___x_2607_; lean_object* v___x_2608_; 
v___x_2607_ = lean_unsigned_to_nat(1u);
v___x_2608_ = l_Lean_Level_ofNat(v___x_2607_);
return v___x_2608_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__4(void){
_start:
{
lean_object* v___x_2609_; lean_object* v___x_2610_; lean_object* v___x_2611_; 
v___x_2609_ = lean_box(0);
v___x_2610_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__3, &l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__3_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__3);
v___x_2611_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2611_, 0, v___x_2610_);
lean_ctor_set(v___x_2611_, 1, v___x_2609_);
return v___x_2611_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__5(void){
_start:
{
lean_object* v___x_2612_; lean_object* v___x_2613_; lean_object* v___x_2614_; 
v___x_2612_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__4, &l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__4_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__4);
v___x_2613_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__2));
v___x_2614_ = l_Lean_mkConst(v___x_2613_, v___x_2612_);
return v___x_2614_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__6(void){
_start:
{
lean_object* v___x_2615_; lean_object* v___x_2616_; 
v___x_2615_ = lean_unsigned_to_nat(0u);
v___x_2616_ = l_Lean_Level_ofNat(v___x_2615_);
return v___x_2616_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__7(void){
_start:
{
lean_object* v___x_2617_; lean_object* v___x_2618_; 
v___x_2617_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__6, &l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__6_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__6);
v___x_2618_ = l_Lean_mkSort(v___x_2617_);
return v___x_2618_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__11(void){
_start:
{
lean_object* v___x_2624_; lean_object* v___x_2625_; lean_object* v___x_2626_; 
v___x_2624_ = lean_box(0);
v___x_2625_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__10));
v___x_2626_ = l_Lean_mkConst(v___x_2625_, v___x_2624_);
return v___x_2626_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__12(void){
_start:
{
lean_object* v___x_2627_; lean_object* v___x_2628_; lean_object* v___x_2629_; lean_object* v___x_2630_; 
v___x_2627_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__11, &l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__11_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__11);
v___x_2628_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__7, &l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__7_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__7);
v___x_2629_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__5, &l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__5_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__5);
v___x_2630_ = l_Lean_mkAppB(v___x_2629_, v___x_2628_, v___x_2627_);
return v___x_2630_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg(lean_object* v_as_x27_2636_, lean_object* v_b_2637_, lean_object* v___y_2638_, lean_object* v___y_2639_){
_start:
{
if (lean_obj_tag(v_as_x27_2636_) == 0)
{
lean_object* v___x_2641_; 
v___x_2641_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2641_, 0, v_b_2637_);
return v___x_2641_;
}
else
{
lean_object* v_head_2642_; lean_object* v_tail_2643_; lean_object* v___x_2644_; lean_object* v_a_2646_; lean_object* v___x_2652_; lean_object* v___x_2653_; lean_object* v___x_2654_; uint8_t v___x_2655_; lean_object* v___x_2656_; lean_object* v___x_2657_; lean_object* v___x_2658_; lean_object* v_toCold_2659_; lean_object* v_env_2660_; lean_object* v_cancelTk_x3f_2661_; lean_object* v___x_2662_; lean_object* v___x_2663_; lean_object* v___x_2664_; 
lean_dec_ref(v_b_2637_);
v_head_2642_ = lean_ctor_get(v_as_x27_2636_, 0);
v_tail_2643_ = lean_ctor_get(v_as_x27_2636_, 1);
v___x_2644_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__0));
v___x_2652_ = lean_box(0);
v___x_2653_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__12, &l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__12_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__12);
lean_inc(v_head_2642_);
v___x_2654_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2654_, 0, v_head_2642_);
lean_ctor_set(v___x_2654_, 1, v___x_2652_);
lean_ctor_set(v___x_2654_, 2, v___x_2653_);
v___x_2655_ = 0;
v___x_2656_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2656_, 0, v___x_2654_);
lean_ctor_set_uint8(v___x_2656_, sizeof(void*)*1, v___x_2655_);
v___x_2657_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2657_, 0, v___x_2656_);
v___x_2658_ = lean_st_ref_get(v___y_2639_);
v_toCold_2659_ = lean_ctor_get(v___y_2638_, 0);
v_env_2660_ = lean_ctor_get(v___x_2658_, 0);
lean_inc_ref(v_env_2660_);
lean_dec(v___x_2658_);
v_cancelTk_x3f_2661_ = lean_ctor_get(v_toCold_2659_, 10);
v___x_2662_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_2638_);
v___x_2663_ = l___private_Lean_AddDecl_0__Lean_Environment_addDeclAux(v_env_2660_, v___x_2662_, v___x_2657_, v_cancelTk_x3f_2661_);
lean_dec_ref_known(v___x_2657_, 1);
lean_dec_ref(v___x_2662_);
v___x_2664_ = l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___redArg(v___x_2663_, v___y_2638_, v___y_2639_);
if (lean_obj_tag(v___x_2664_) == 0)
{
lean_object* v_a_2665_; lean_object* v___x_2666_; lean_object* v___x_2668_; uint8_t v_isShared_2669_; uint8_t v_isSharedCheck_2674_; 
v_a_2665_ = lean_ctor_get(v___x_2664_, 0);
lean_inc(v_a_2665_);
lean_dec_ref_known(v___x_2664_, 1);
v___x_2666_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v_a_2665_, v___y_2639_);
v_isSharedCheck_2674_ = !lean_is_exclusive(v___x_2666_);
if (v_isSharedCheck_2674_ == 0)
{
lean_object* v_unused_2675_; 
v_unused_2675_ = lean_ctor_get(v___x_2666_, 0);
lean_dec(v_unused_2675_);
v___x_2668_ = v___x_2666_;
v_isShared_2669_ = v_isSharedCheck_2674_;
goto v_resetjp_2667_;
}
else
{
lean_dec(v___x_2666_);
v___x_2668_ = lean_box(0);
v_isShared_2669_ = v_isSharedCheck_2674_;
goto v_resetjp_2667_;
}
v_resetjp_2667_:
{
lean_object* v___x_2670_; lean_object* v___x_2672_; 
v___x_2670_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__14));
if (v_isShared_2669_ == 0)
{
lean_ctor_set(v___x_2668_, 0, v___x_2670_);
v___x_2672_ = v___x_2668_;
goto v_reusejp_2671_;
}
else
{
lean_object* v_reuseFailAlloc_2673_; 
v_reuseFailAlloc_2673_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2673_, 0, v___x_2670_);
v___x_2672_ = v_reuseFailAlloc_2673_;
goto v_reusejp_2671_;
}
v_reusejp_2671_:
{
return v___x_2672_;
}
}
}
else
{
lean_object* v_a_2676_; 
v_a_2676_ = lean_ctor_get(v___x_2664_, 0);
lean_inc(v_a_2676_);
lean_dec_ref_known(v___x_2664_, 1);
v_a_2646_ = v_a_2676_;
goto v___jp_2645_;
}
v___jp_2645_:
{
uint8_t v___x_2647_; 
v___x_2647_ = l_Lean_Exception_isInterrupt(v_a_2646_);
if (v___x_2647_ == 0)
{
uint8_t v___x_2648_; 
lean_inc_ref(v_a_2646_);
v___x_2648_ = l_Lean_Exception_isRuntime(v_a_2646_);
if (v___x_2648_ == 0)
{
lean_dec_ref(v_a_2646_);
v_as_x27_2636_ = v_tail_2643_;
v_b_2637_ = v___x_2644_;
goto _start;
}
else
{
lean_object* v___x_2650_; 
v___x_2650_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2650_, 0, v_a_2646_);
return v___x_2650_;
}
}
else
{
lean_object* v___x_2651_; 
v___x_2651_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2651_, 0, v_a_2646_);
return v___x_2651_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___boxed(lean_object* v_as_x27_2677_, lean_object* v_b_2678_, lean_object* v___y_2679_, lean_object* v___y_2680_, lean_object* v___y_2681_){
_start:
{
lean_object* v_res_2682_; 
v_res_2682_ = l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg(v_as_x27_2677_, v_b_2678_, v___y_2679_, v___y_2680_);
lean_dec(v___y_2680_);
lean_dec_ref(v___y_2679_);
lean_dec(v_as_x27_2677_);
return v_res_2682_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom(lean_object* v_decl_2683_, lean_object* v_a_2684_, lean_object* v_a_2685_){
_start:
{
lean_object* v___y_2688_; lean_object* v___y_2689_; lean_object* v_a_2716_; lean_object* v_a_2722_; 
switch(lean_obj_tag(v_decl_2683_))
{
case 1:
{
lean_object* v_val_2727_; lean_object* v_toConstantVal_2728_; uint8_t v___x_2729_; lean_object* v___x_2730_; lean_object* v_fallbackDecl_2731_; lean_object* v___x_2732_; lean_object* v_toCold_2733_; lean_object* v_env_2734_; lean_object* v_cancelTk_x3f_2735_; lean_object* v___x_2736_; lean_object* v___x_2737_; lean_object* v___x_2738_; 
v_val_2727_ = lean_ctor_get(v_decl_2683_, 0);
v_toConstantVal_2728_ = lean_ctor_get(v_val_2727_, 0);
v___x_2729_ = 0;
lean_inc_ref(v_toConstantVal_2728_);
v___x_2730_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2730_, 0, v_toConstantVal_2728_);
lean_ctor_set_uint8(v___x_2730_, sizeof(void*)*1, v___x_2729_);
v_fallbackDecl_2731_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_fallbackDecl_2731_, 0, v___x_2730_);
v___x_2732_ = lean_st_ref_get(v_a_2685_);
v_toCold_2733_ = lean_ctor_get(v_a_2684_, 0);
v_env_2734_ = lean_ctor_get(v___x_2732_, 0);
lean_inc_ref(v_env_2734_);
lean_dec(v___x_2732_);
v_cancelTk_x3f_2735_ = lean_ctor_get(v_toCold_2733_, 10);
v___x_2736_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_2684_);
v___x_2737_ = l___private_Lean_AddDecl_0__Lean_Environment_addDeclAux(v_env_2734_, v___x_2736_, v_fallbackDecl_2731_, v_cancelTk_x3f_2735_);
lean_dec_ref_known(v_fallbackDecl_2731_, 1);
lean_dec_ref(v___x_2736_);
v___x_2738_ = l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___redArg(v___x_2737_, v_a_2684_, v_a_2685_);
if (lean_obj_tag(v___x_2738_) == 0)
{
lean_object* v_a_2739_; lean_object* v___x_2740_; lean_object* v___x_2742_; uint8_t v_isShared_2743_; uint8_t v_isSharedCheck_2748_; 
lean_dec_ref_known(v_decl_2683_, 1);
v_a_2739_ = lean_ctor_get(v___x_2738_, 0);
lean_inc(v_a_2739_);
lean_dec_ref_known(v___x_2738_, 1);
v___x_2740_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v_a_2739_, v_a_2685_);
v_isSharedCheck_2748_ = !lean_is_exclusive(v___x_2740_);
if (v_isSharedCheck_2748_ == 0)
{
lean_object* v_unused_2749_; 
v_unused_2749_ = lean_ctor_get(v___x_2740_, 0);
lean_dec(v_unused_2749_);
v___x_2742_ = v___x_2740_;
v_isShared_2743_ = v_isSharedCheck_2748_;
goto v_resetjp_2741_;
}
else
{
lean_dec(v___x_2740_);
v___x_2742_ = lean_box(0);
v_isShared_2743_ = v_isSharedCheck_2748_;
goto v_resetjp_2741_;
}
v_resetjp_2741_:
{
lean_object* v___x_2744_; lean_object* v___x_2746_; 
v___x_2744_ = lean_box(0);
if (v_isShared_2743_ == 0)
{
lean_ctor_set(v___x_2742_, 0, v___x_2744_);
v___x_2746_ = v___x_2742_;
goto v_reusejp_2745_;
}
else
{
lean_object* v_reuseFailAlloc_2747_; 
v_reuseFailAlloc_2747_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2747_, 0, v___x_2744_);
v___x_2746_ = v_reuseFailAlloc_2747_;
goto v_reusejp_2745_;
}
v_reusejp_2745_:
{
return v___x_2746_;
}
}
}
else
{
lean_object* v_a_2750_; 
v_a_2750_ = lean_ctor_get(v___x_2738_, 0);
lean_inc(v_a_2750_);
lean_dec_ref_known(v___x_2738_, 1);
v_a_2716_ = v_a_2750_;
goto v___jp_2715_;
}
}
case 2:
{
lean_object* v_val_2751_; lean_object* v_toConstantVal_2752_; uint8_t v___x_2753_; lean_object* v___x_2754_; lean_object* v_fallbackDecl_2755_; lean_object* v___x_2756_; lean_object* v_toCold_2757_; lean_object* v_env_2758_; lean_object* v_cancelTk_x3f_2759_; lean_object* v___x_2760_; lean_object* v___x_2761_; lean_object* v___x_2762_; 
v_val_2751_ = lean_ctor_get(v_decl_2683_, 0);
v_toConstantVal_2752_ = lean_ctor_get(v_val_2751_, 0);
v___x_2753_ = 0;
lean_inc_ref(v_toConstantVal_2752_);
v___x_2754_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2754_, 0, v_toConstantVal_2752_);
lean_ctor_set_uint8(v___x_2754_, sizeof(void*)*1, v___x_2753_);
v_fallbackDecl_2755_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_fallbackDecl_2755_, 0, v___x_2754_);
v___x_2756_ = lean_st_ref_get(v_a_2685_);
v_toCold_2757_ = lean_ctor_get(v_a_2684_, 0);
v_env_2758_ = lean_ctor_get(v___x_2756_, 0);
lean_inc_ref(v_env_2758_);
lean_dec(v___x_2756_);
v_cancelTk_x3f_2759_ = lean_ctor_get(v_toCold_2757_, 10);
v___x_2760_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_2684_);
v___x_2761_ = l___private_Lean_AddDecl_0__Lean_Environment_addDeclAux(v_env_2758_, v___x_2760_, v_fallbackDecl_2755_, v_cancelTk_x3f_2759_);
lean_dec_ref_known(v_fallbackDecl_2755_, 1);
lean_dec_ref(v___x_2760_);
v___x_2762_ = l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___redArg(v___x_2761_, v_a_2684_, v_a_2685_);
if (lean_obj_tag(v___x_2762_) == 0)
{
lean_object* v_a_2763_; lean_object* v___x_2764_; lean_object* v___x_2766_; uint8_t v_isShared_2767_; uint8_t v_isSharedCheck_2772_; 
lean_dec_ref_known(v_decl_2683_, 1);
v_a_2763_ = lean_ctor_get(v___x_2762_, 0);
lean_inc(v_a_2763_);
lean_dec_ref_known(v___x_2762_, 1);
v___x_2764_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v_a_2763_, v_a_2685_);
v_isSharedCheck_2772_ = !lean_is_exclusive(v___x_2764_);
if (v_isSharedCheck_2772_ == 0)
{
lean_object* v_unused_2773_; 
v_unused_2773_ = lean_ctor_get(v___x_2764_, 0);
lean_dec(v_unused_2773_);
v___x_2766_ = v___x_2764_;
v_isShared_2767_ = v_isSharedCheck_2772_;
goto v_resetjp_2765_;
}
else
{
lean_dec(v___x_2764_);
v___x_2766_ = lean_box(0);
v_isShared_2767_ = v_isSharedCheck_2772_;
goto v_resetjp_2765_;
}
v_resetjp_2765_:
{
lean_object* v___x_2768_; lean_object* v___x_2770_; 
v___x_2768_ = lean_box(0);
if (v_isShared_2767_ == 0)
{
lean_ctor_set(v___x_2766_, 0, v___x_2768_);
v___x_2770_ = v___x_2766_;
goto v_reusejp_2769_;
}
else
{
lean_object* v_reuseFailAlloc_2771_; 
v_reuseFailAlloc_2771_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2771_, 0, v___x_2768_);
v___x_2770_ = v_reuseFailAlloc_2771_;
goto v_reusejp_2769_;
}
v_reusejp_2769_:
{
return v___x_2770_;
}
}
}
else
{
lean_object* v_a_2774_; 
v_a_2774_ = lean_ctor_get(v___x_2762_, 0);
lean_inc(v_a_2774_);
lean_dec_ref_known(v___x_2762_, 1);
v_a_2722_ = v_a_2774_;
goto v___jp_2721_;
}
}
default: 
{
v___y_2688_ = v_a_2684_;
v___y_2689_ = v_a_2685_;
goto v___jp_2687_;
}
}
v___jp_2687_:
{
lean_object* v___x_2690_; lean_object* v___x_2691_; lean_object* v___x_2692_; lean_object* v___x_2693_; 
v___x_2690_ = l_Lean_Declaration_getNames(v_decl_2683_);
v___x_2691_ = lean_box(0);
v___x_2692_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__0));
v___x_2693_ = l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg(v___x_2690_, v___x_2692_, v___y_2688_, v___y_2689_);
lean_dec(v___x_2690_);
if (lean_obj_tag(v___x_2693_) == 0)
{
lean_object* v_a_2694_; lean_object* v___x_2696_; uint8_t v_isShared_2697_; uint8_t v_isSharedCheck_2706_; 
v_a_2694_ = lean_ctor_get(v___x_2693_, 0);
v_isSharedCheck_2706_ = !lean_is_exclusive(v___x_2693_);
if (v_isSharedCheck_2706_ == 0)
{
v___x_2696_ = v___x_2693_;
v_isShared_2697_ = v_isSharedCheck_2706_;
goto v_resetjp_2695_;
}
else
{
lean_inc(v_a_2694_);
lean_dec(v___x_2693_);
v___x_2696_ = lean_box(0);
v_isShared_2697_ = v_isSharedCheck_2706_;
goto v_resetjp_2695_;
}
v_resetjp_2695_:
{
lean_object* v_fst_2698_; 
v_fst_2698_ = lean_ctor_get(v_a_2694_, 0);
lean_inc(v_fst_2698_);
lean_dec(v_a_2694_);
if (lean_obj_tag(v_fst_2698_) == 0)
{
lean_object* v___x_2700_; 
if (v_isShared_2697_ == 0)
{
lean_ctor_set(v___x_2696_, 0, v___x_2691_);
v___x_2700_ = v___x_2696_;
goto v_reusejp_2699_;
}
else
{
lean_object* v_reuseFailAlloc_2701_; 
v_reuseFailAlloc_2701_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2701_, 0, v___x_2691_);
v___x_2700_ = v_reuseFailAlloc_2701_;
goto v_reusejp_2699_;
}
v_reusejp_2699_:
{
return v___x_2700_;
}
}
else
{
lean_object* v_val_2702_; lean_object* v___x_2704_; 
v_val_2702_ = lean_ctor_get(v_fst_2698_, 0);
lean_inc(v_val_2702_);
lean_dec_ref_known(v_fst_2698_, 1);
if (v_isShared_2697_ == 0)
{
lean_ctor_set(v___x_2696_, 0, v_val_2702_);
v___x_2704_ = v___x_2696_;
goto v_reusejp_2703_;
}
else
{
lean_object* v_reuseFailAlloc_2705_; 
v_reuseFailAlloc_2705_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2705_, 0, v_val_2702_);
v___x_2704_ = v_reuseFailAlloc_2705_;
goto v_reusejp_2703_;
}
v_reusejp_2703_:
{
return v___x_2704_;
}
}
}
}
else
{
lean_object* v_a_2707_; lean_object* v___x_2709_; uint8_t v_isShared_2710_; uint8_t v_isSharedCheck_2714_; 
v_a_2707_ = lean_ctor_get(v___x_2693_, 0);
v_isSharedCheck_2714_ = !lean_is_exclusive(v___x_2693_);
if (v_isSharedCheck_2714_ == 0)
{
v___x_2709_ = v___x_2693_;
v_isShared_2710_ = v_isSharedCheck_2714_;
goto v_resetjp_2708_;
}
else
{
lean_inc(v_a_2707_);
lean_dec(v___x_2693_);
v___x_2709_ = lean_box(0);
v_isShared_2710_ = v_isSharedCheck_2714_;
goto v_resetjp_2708_;
}
v_resetjp_2708_:
{
lean_object* v___x_2712_; 
if (v_isShared_2710_ == 0)
{
v___x_2712_ = v___x_2709_;
goto v_reusejp_2711_;
}
else
{
lean_object* v_reuseFailAlloc_2713_; 
v_reuseFailAlloc_2713_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2713_, 0, v_a_2707_);
v___x_2712_ = v_reuseFailAlloc_2713_;
goto v_reusejp_2711_;
}
v_reusejp_2711_:
{
return v___x_2712_;
}
}
}
}
v___jp_2715_:
{
uint8_t v___x_2717_; 
v___x_2717_ = l_Lean_Exception_isInterrupt(v_a_2716_);
if (v___x_2717_ == 0)
{
uint8_t v___x_2718_; 
lean_inc_ref(v_a_2716_);
v___x_2718_ = l_Lean_Exception_isRuntime(v_a_2716_);
if (v___x_2718_ == 0)
{
lean_dec_ref(v_a_2716_);
v___y_2688_ = v_a_2684_;
v___y_2689_ = v_a_2685_;
goto v___jp_2687_;
}
else
{
lean_object* v___x_2719_; 
lean_dec(v_decl_2683_);
v___x_2719_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2719_, 0, v_a_2716_);
return v___x_2719_;
}
}
else
{
lean_object* v___x_2720_; 
lean_dec(v_decl_2683_);
v___x_2720_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2720_, 0, v_a_2716_);
return v___x_2720_;
}
}
v___jp_2721_:
{
uint8_t v___x_2723_; 
v___x_2723_ = l_Lean_Exception_isInterrupt(v_a_2722_);
if (v___x_2723_ == 0)
{
uint8_t v___x_2724_; 
lean_inc_ref(v_a_2722_);
v___x_2724_ = l_Lean_Exception_isRuntime(v_a_2722_);
if (v___x_2724_ == 0)
{
lean_dec_ref(v_a_2722_);
v___y_2688_ = v_a_2684_;
v___y_2689_ = v_a_2685_;
goto v___jp_2687_;
}
else
{
lean_object* v___x_2725_; 
lean_dec(v_decl_2683_);
v___x_2725_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2725_, 0, v_a_2722_);
return v___x_2725_;
}
}
else
{
lean_object* v___x_2726_; 
lean_dec(v_decl_2683_);
v___x_2726_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2726_, 0, v_a_2722_);
return v___x_2726_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom___boxed(lean_object* v_decl_2775_, lean_object* v_a_2776_, lean_object* v_a_2777_, lean_object* v_a_2778_){
_start:
{
lean_object* v_res_2779_; 
v_res_2779_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom(v_decl_2775_, v_a_2776_, v_a_2777_);
lean_dec(v_a_2777_);
lean_dec_ref(v_a_2776_);
return v_res_2779_;
}
}
LEAN_EXPORT lean_object* l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0(lean_object* v_00_u03b1_2780_, lean_object* v_x_2781_, lean_object* v___y_2782_, lean_object* v___y_2783_){
_start:
{
lean_object* v___x_2785_; 
v___x_2785_ = l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___redArg(v_x_2781_, v___y_2782_, v___y_2783_);
return v___x_2785_;
}
}
LEAN_EXPORT lean_object* l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___boxed(lean_object* v_00_u03b1_2786_, lean_object* v_x_2787_, lean_object* v___y_2788_, lean_object* v___y_2789_, lean_object* v___y_2790_){
_start:
{
lean_object* v_res_2791_; 
v_res_2791_ = l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0(v_00_u03b1_2786_, v_x_2787_, v___y_2788_, v___y_2789_);
lean_dec(v___y_2789_);
lean_dec_ref(v___y_2788_);
return v_res_2791_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2(lean_object* v_as_2792_, lean_object* v_as_x27_2793_, lean_object* v_b_2794_, lean_object* v_a_2795_, lean_object* v___y_2796_, lean_object* v___y_2797_){
_start:
{
lean_object* v___x_2799_; 
v___x_2799_ = l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg(v_as_x27_2793_, v_b_2794_, v___y_2796_, v___y_2797_);
return v___x_2799_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___boxed(lean_object* v_as_2800_, lean_object* v_as_x27_2801_, lean_object* v_b_2802_, lean_object* v_a_2803_, lean_object* v___y_2804_, lean_object* v___y_2805_, lean_object* v___y_2806_){
_start:
{
lean_object* v_res_2807_; 
v_res_2807_ = l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2(v_as_2800_, v_as_x27_2801_, v_b_2802_, v_a_2803_, v___y_2804_, v___y_2805_);
lean_dec(v___y_2805_);
lean_dec_ref(v___y_2804_);
lean_dec(v_as_x27_2801_);
lean_dec(v_as_2800_);
return v_res_2807_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3(lean_object* v_00_u03b1_2808_, lean_object* v___y_2809_, lean_object* v___y_2810_){
_start:
{
lean_object* v___x_2812_; 
v___x_2812_ = l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3___redArg();
return v___x_2812_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3___boxed(lean_object* v_00_u03b1_2813_, lean_object* v___y_2814_, lean_object* v___y_2815_, lean_object* v___y_2816_){
_start:
{
lean_object* v_res_2817_; 
v_res_2817_ = l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3(v_00_u03b1_2813_, v___y_2814_, v___y_2815_);
lean_dec(v___y_2815_);
lean_dec_ref(v___y_2814_);
return v_res_2817_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0(lean_object* v_00_u03b1_2818_, lean_object* v_ex_2819_, lean_object* v___y_2820_, lean_object* v___y_2821_){
_start:
{
lean_object* v___x_2823_; 
v___x_2823_ = l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0___redArg(v_ex_2819_, v___y_2820_, v___y_2821_);
return v___x_2823_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0___boxed(lean_object* v_00_u03b1_2824_, lean_object* v_ex_2825_, lean_object* v___y_2826_, lean_object* v___y_2827_, lean_object* v___y_2828_){
_start:
{
lean_object* v_res_2829_; 
v_res_2829_ = l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0(v_00_u03b1_2824_, v_ex_2825_, v___y_2826_, v___y_2827_);
lean_dec(v___y_2827_);
lean_dec_ref(v___y_2826_);
return v_res_2829_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__2(lean_object* v_00_u03b1_2830_, lean_object* v_msg_2831_, lean_object* v___y_2832_, lean_object* v___y_2833_){
_start:
{
lean_object* v___x_2835_; 
v___x_2835_ = l_Lean_throwError___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__2___redArg(v_msg_2831_, v___y_2832_, v___y_2833_);
return v___x_2835_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b1_2836_, lean_object* v_msg_2837_, lean_object* v___y_2838_, lean_object* v___y_2839_, lean_object* v___y_2840_){
_start:
{
lean_object* v_res_2841_; 
v_res_2841_ = l_Lean_throwError___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__2(v_00_u03b1_2836_, v_msg_2837_, v___y_2838_, v___y_2839_);
lean_dec(v___y_2839_);
lean_dec_ref(v___y_2838_);
return v_res_2841_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_2842_; lean_object* v___x_2843_; lean_object* v___x_2844_; 
v___x_2842_ = lean_unsigned_to_nat(32u);
v___x_2843_ = lean_mk_empty_array_with_capacity(v___x_2842_);
v___x_2844_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2844_, 0, v___x_2843_);
return v___x_2844_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg___closed__1(void){
_start:
{
size_t v___x_2845_; lean_object* v___x_2846_; lean_object* v___x_2847_; lean_object* v___x_2848_; lean_object* v___x_2849_; lean_object* v___x_2850_; 
v___x_2845_ = ((size_t)5ULL);
v___x_2846_ = lean_unsigned_to_nat(0u);
v___x_2847_ = lean_unsigned_to_nat(32u);
v___x_2848_ = lean_mk_empty_array_with_capacity(v___x_2847_);
v___x_2849_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg___closed__0);
v___x_2850_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2850_, 0, v___x_2849_);
lean_ctor_set(v___x_2850_, 1, v___x_2848_);
lean_ctor_set(v___x_2850_, 2, v___x_2846_);
lean_ctor_set(v___x_2850_, 3, v___x_2846_);
lean_ctor_set_usize(v___x_2850_, 4, v___x_2845_);
return v___x_2850_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg(lean_object* v___y_2851_){
_start:
{
lean_object* v___x_2853_; lean_object* v_traceState_2854_; lean_object* v_traces_2855_; lean_object* v___x_2856_; lean_object* v_traceState_2857_; lean_object* v_env_2858_; lean_object* v_nextMacroScope_2859_; lean_object* v_ngen_2860_; lean_object* v_auxDeclNGen_2861_; lean_object* v_cache_2862_; lean_object* v_recordedDeps_2863_; lean_object* v_messages_2864_; lean_object* v_infoState_2865_; lean_object* v_snapshotTasks_2866_; lean_object* v___x_2868_; uint8_t v_isShared_2869_; uint8_t v_isSharedCheck_2885_; 
v___x_2853_ = lean_st_ref_get(v___y_2851_);
v_traceState_2854_ = lean_ctor_get(v___x_2853_, 4);
lean_inc_ref(v_traceState_2854_);
lean_dec(v___x_2853_);
v_traces_2855_ = lean_ctor_get(v_traceState_2854_, 0);
lean_inc_ref(v_traces_2855_);
lean_dec_ref(v_traceState_2854_);
v___x_2856_ = lean_st_ref_take(v___y_2851_);
v_traceState_2857_ = lean_ctor_get(v___x_2856_, 4);
v_env_2858_ = lean_ctor_get(v___x_2856_, 0);
v_nextMacroScope_2859_ = lean_ctor_get(v___x_2856_, 1);
v_ngen_2860_ = lean_ctor_get(v___x_2856_, 2);
v_auxDeclNGen_2861_ = lean_ctor_get(v___x_2856_, 3);
v_cache_2862_ = lean_ctor_get(v___x_2856_, 5);
v_recordedDeps_2863_ = lean_ctor_get(v___x_2856_, 6);
v_messages_2864_ = lean_ctor_get(v___x_2856_, 7);
v_infoState_2865_ = lean_ctor_get(v___x_2856_, 8);
v_snapshotTasks_2866_ = lean_ctor_get(v___x_2856_, 9);
v_isSharedCheck_2885_ = !lean_is_exclusive(v___x_2856_);
if (v_isSharedCheck_2885_ == 0)
{
v___x_2868_ = v___x_2856_;
v_isShared_2869_ = v_isSharedCheck_2885_;
goto v_resetjp_2867_;
}
else
{
lean_inc(v_snapshotTasks_2866_);
lean_inc(v_infoState_2865_);
lean_inc(v_messages_2864_);
lean_inc(v_recordedDeps_2863_);
lean_inc(v_cache_2862_);
lean_inc(v_traceState_2857_);
lean_inc(v_auxDeclNGen_2861_);
lean_inc(v_ngen_2860_);
lean_inc(v_nextMacroScope_2859_);
lean_inc(v_env_2858_);
lean_dec(v___x_2856_);
v___x_2868_ = lean_box(0);
v_isShared_2869_ = v_isSharedCheck_2885_;
goto v_resetjp_2867_;
}
v_resetjp_2867_:
{
uint64_t v_tid_2870_; lean_object* v___x_2872_; uint8_t v_isShared_2873_; uint8_t v_isSharedCheck_2883_; 
v_tid_2870_ = lean_ctor_get_uint64(v_traceState_2857_, sizeof(void*)*1);
v_isSharedCheck_2883_ = !lean_is_exclusive(v_traceState_2857_);
if (v_isSharedCheck_2883_ == 0)
{
lean_object* v_unused_2884_; 
v_unused_2884_ = lean_ctor_get(v_traceState_2857_, 0);
lean_dec(v_unused_2884_);
v___x_2872_ = v_traceState_2857_;
v_isShared_2873_ = v_isSharedCheck_2883_;
goto v_resetjp_2871_;
}
else
{
lean_dec(v_traceState_2857_);
v___x_2872_ = lean_box(0);
v_isShared_2873_ = v_isSharedCheck_2883_;
goto v_resetjp_2871_;
}
v_resetjp_2871_:
{
lean_object* v___x_2874_; lean_object* v___x_2876_; 
v___x_2874_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg___closed__1);
if (v_isShared_2873_ == 0)
{
lean_ctor_set(v___x_2872_, 0, v___x_2874_);
v___x_2876_ = v___x_2872_;
goto v_reusejp_2875_;
}
else
{
lean_object* v_reuseFailAlloc_2882_; 
v_reuseFailAlloc_2882_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2882_, 0, v___x_2874_);
lean_ctor_set_uint64(v_reuseFailAlloc_2882_, sizeof(void*)*1, v_tid_2870_);
v___x_2876_ = v_reuseFailAlloc_2882_;
goto v_reusejp_2875_;
}
v_reusejp_2875_:
{
lean_object* v___x_2878_; 
if (v_isShared_2869_ == 0)
{
lean_ctor_set(v___x_2868_, 4, v___x_2876_);
v___x_2878_ = v___x_2868_;
goto v_reusejp_2877_;
}
else
{
lean_object* v_reuseFailAlloc_2881_; 
v_reuseFailAlloc_2881_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2881_, 0, v_env_2858_);
lean_ctor_set(v_reuseFailAlloc_2881_, 1, v_nextMacroScope_2859_);
lean_ctor_set(v_reuseFailAlloc_2881_, 2, v_ngen_2860_);
lean_ctor_set(v_reuseFailAlloc_2881_, 3, v_auxDeclNGen_2861_);
lean_ctor_set(v_reuseFailAlloc_2881_, 4, v___x_2876_);
lean_ctor_set(v_reuseFailAlloc_2881_, 5, v_cache_2862_);
lean_ctor_set(v_reuseFailAlloc_2881_, 6, v_recordedDeps_2863_);
lean_ctor_set(v_reuseFailAlloc_2881_, 7, v_messages_2864_);
lean_ctor_set(v_reuseFailAlloc_2881_, 8, v_infoState_2865_);
lean_ctor_set(v_reuseFailAlloc_2881_, 9, v_snapshotTasks_2866_);
v___x_2878_ = v_reuseFailAlloc_2881_;
goto v_reusejp_2877_;
}
v_reusejp_2877_:
{
lean_object* v___x_2879_; lean_object* v___x_2880_; 
v___x_2879_ = lean_st_ref_put(v___y_2851_, v___x_2878_);
v___x_2880_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2880_, 0, v_traces_2855_);
return v___x_2880_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg___boxed(lean_object* v___y_2886_, lean_object* v___y_2887_){
_start:
{
lean_object* v_res_2888_; 
v_res_2888_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg(v___y_2886_);
lean_dec(v___y_2886_);
return v_res_2888_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1(lean_object* v___y_2889_, lean_object* v___y_2890_){
_start:
{
lean_object* v___x_2892_; 
v___x_2892_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg(v___y_2890_);
return v___x_2892_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___boxed(lean_object* v___y_2893_, lean_object* v___y_2894_, lean_object* v___y_2895_){
_start:
{
lean_object* v_res_2896_; 
v_res_2896_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1(v___y_2893_, v___y_2894_);
lean_dec(v___y_2894_);
lean_dec_ref(v___y_2893_);
return v_res_2896_;
}
}
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__3___redArg(lean_object* v_category_2897_, lean_object* v_opts_2898_, lean_object* v_act_2899_, lean_object* v_decl_2900_, lean_object* v___y_2901_, lean_object* v___y_2902_){
_start:
{
lean_object* v___x_2904_; lean_object* v___x_2905_; 
lean_inc(v___y_2902_);
lean_inc_ref(v___y_2901_);
v___x_2904_ = lean_apply_2(v_act_2899_, v___y_2901_, v___y_2902_);
v___x_2905_ = l_Lean_profileitIOUnsafe___redArg(v_category_2897_, v_opts_2898_, v___x_2904_, v_decl_2900_);
return v___x_2905_;
}
}
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__3___redArg___boxed(lean_object* v_category_2906_, lean_object* v_opts_2907_, lean_object* v_act_2908_, lean_object* v_decl_2909_, lean_object* v___y_2910_, lean_object* v___y_2911_, lean_object* v___y_2912_){
_start:
{
lean_object* v_res_2913_; 
v_res_2913_ = l_Lean_profileitM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__3___redArg(v_category_2906_, v_opts_2907_, v_act_2908_, v_decl_2909_, v___y_2910_, v___y_2911_);
lean_dec(v___y_2911_);
lean_dec_ref(v___y_2910_);
lean_dec_ref(v_opts_2907_);
lean_dec_ref(v_category_2906_);
return v_res_2913_;
}
}
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__3(lean_object* v_00_u03b1_2914_, lean_object* v_category_2915_, lean_object* v_opts_2916_, lean_object* v_act_2917_, lean_object* v_decl_2918_, lean_object* v___y_2919_, lean_object* v___y_2920_){
_start:
{
lean_object* v___x_2922_; 
v___x_2922_ = l_Lean_profileitM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__3___redArg(v_category_2915_, v_opts_2916_, v_act_2917_, v_decl_2918_, v___y_2919_, v___y_2920_);
return v___x_2922_;
}
}
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__3___boxed(lean_object* v_00_u03b1_2923_, lean_object* v_category_2924_, lean_object* v_opts_2925_, lean_object* v_act_2926_, lean_object* v_decl_2927_, lean_object* v___y_2928_, lean_object* v___y_2929_, lean_object* v___y_2930_){
_start:
{
lean_object* v_res_2931_; 
v_res_2931_ = l_Lean_profileitM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__3(v_00_u03b1_2923_, v_category_2924_, v_opts_2925_, v_act_2926_, v_decl_2927_, v___y_2928_, v___y_2929_);
lean_dec(v___y_2929_);
lean_dec_ref(v___y_2928_);
lean_dec_ref(v_opts_2925_);
lean_dec_ref(v_category_2924_);
return v_res_2931_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__0(lean_object* v_a_2932_, lean_object* v_a_2933_){
_start:
{
if (lean_obj_tag(v_a_2932_) == 0)
{
lean_object* v___x_2934_; 
v___x_2934_ = l_List_reverse___redArg(v_a_2933_);
return v___x_2934_;
}
else
{
lean_object* v_head_2935_; lean_object* v_tail_2936_; lean_object* v___x_2938_; uint8_t v_isShared_2939_; uint8_t v_isSharedCheck_2945_; 
v_head_2935_ = lean_ctor_get(v_a_2932_, 0);
v_tail_2936_ = lean_ctor_get(v_a_2932_, 1);
v_isSharedCheck_2945_ = !lean_is_exclusive(v_a_2932_);
if (v_isSharedCheck_2945_ == 0)
{
v___x_2938_ = v_a_2932_;
v_isShared_2939_ = v_isSharedCheck_2945_;
goto v_resetjp_2937_;
}
else
{
lean_inc(v_tail_2936_);
lean_inc(v_head_2935_);
lean_dec(v_a_2932_);
v___x_2938_ = lean_box(0);
v_isShared_2939_ = v_isSharedCheck_2945_;
goto v_resetjp_2937_;
}
v_resetjp_2937_:
{
lean_object* v___x_2940_; lean_object* v___x_2942_; 
v___x_2940_ = l_Lean_MessageData_ofName(v_head_2935_);
if (v_isShared_2939_ == 0)
{
lean_ctor_set(v___x_2938_, 1, v_a_2933_);
lean_ctor_set(v___x_2938_, 0, v___x_2940_);
v___x_2942_ = v___x_2938_;
goto v_reusejp_2941_;
}
else
{
lean_object* v_reuseFailAlloc_2944_; 
v_reuseFailAlloc_2944_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2944_, 0, v___x_2940_);
lean_ctor_set(v_reuseFailAlloc_2944_, 1, v_a_2933_);
v___x_2942_ = v_reuseFailAlloc_2944_;
goto v_reusejp_2941_;
}
v_reusejp_2941_:
{
v_a_2932_ = v_tail_2936_;
v_a_2933_ = v___x_2942_;
goto _start;
}
}
}
}
}
static lean_object* _init_l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__0___closed__1(void){
_start:
{
lean_object* v___x_2947_; lean_object* v___x_2948_; 
v___x_2947_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__0___closed__0));
v___x_2948_ = l_Lean_stringToMessageData(v___x_2947_);
return v___x_2948_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__0(lean_object* v_decl_2949_, lean_object* v_x_2950_, lean_object* v___y_2951_, lean_object* v___y_2952_){
_start:
{
lean_object* v___x_2954_; lean_object* v___x_2955_; lean_object* v___x_2956_; lean_object* v___x_2957_; lean_object* v___x_2958_; lean_object* v___x_2959_; lean_object* v___x_2960_; 
v___x_2954_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__0___closed__1, &l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__0___closed__1_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__0___closed__1);
v___x_2955_ = l_Lean_Declaration_getTopLevelNames(v_decl_2949_);
v___x_2956_ = lean_box(0);
v___x_2957_ = l_List_mapTR_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__0(v___x_2955_, v___x_2956_);
v___x_2958_ = l_Lean_MessageData_ofList(v___x_2957_);
v___x_2959_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2959_, 0, v___x_2954_);
lean_ctor_set(v___x_2959_, 1, v___x_2958_);
v___x_2960_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2960_, 0, v___x_2959_);
return v___x_2960_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__0___boxed(lean_object* v_decl_2961_, lean_object* v_x_2962_, lean_object* v___y_2963_, lean_object* v___y_2964_, lean_object* v___y_2965_){
_start:
{
lean_object* v_res_2966_; 
v_res_2966_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__0(v_decl_2961_, v_x_2962_, v___y_2963_, v___y_2964_);
lean_dec(v___y_2964_);
lean_dec_ref(v___y_2963_);
lean_dec_ref(v_x_2962_);
return v_res_2966_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__2_spec__4(size_t v_sz_2967_, size_t v_i_2968_, lean_object* v_bs_2969_){
_start:
{
uint8_t v___x_2970_; 
v___x_2970_ = lean_usize_dec_lt(v_i_2968_, v_sz_2967_);
if (v___x_2970_ == 0)
{
return v_bs_2969_;
}
else
{
lean_object* v_v_2971_; lean_object* v_msg_2972_; lean_object* v___x_2973_; lean_object* v_bs_x27_2974_; size_t v___x_2975_; size_t v___x_2976_; lean_object* v___x_2977_; 
v_v_2971_ = lean_array_uget_borrowed(v_bs_2969_, v_i_2968_);
v_msg_2972_ = lean_ctor_get(v_v_2971_, 1);
lean_inc_ref(v_msg_2972_);
v___x_2973_ = lean_unsigned_to_nat(0u);
v_bs_x27_2974_ = lean_array_uset(v_bs_2969_, v_i_2968_, v___x_2973_);
v___x_2975_ = ((size_t)1ULL);
v___x_2976_ = lean_usize_add(v_i_2968_, v___x_2975_);
v___x_2977_ = lean_array_uset(v_bs_x27_2974_, v_i_2968_, v_msg_2972_);
v_i_2968_ = v___x_2976_;
v_bs_2969_ = v___x_2977_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__2_spec__4___boxed(lean_object* v_sz_2979_, lean_object* v_i_2980_, lean_object* v_bs_2981_){
_start:
{
size_t v_sz_boxed_2982_; size_t v_i_boxed_2983_; lean_object* v_res_2984_; 
v_sz_boxed_2982_ = lean_unbox_usize(v_sz_2979_);
lean_dec(v_sz_2979_);
v_i_boxed_2983_ = lean_unbox_usize(v_i_2980_);
lean_dec(v_i_2980_);
v_res_2984_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__2_spec__4(v_sz_boxed_2982_, v_i_boxed_2983_, v_bs_2981_);
return v_res_2984_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__2(lean_object* v_oldTraces_2985_, lean_object* v_data_2986_, lean_object* v_ref_2987_, lean_object* v_msg_2988_, lean_object* v___y_2989_, lean_object* v___y_2990_){
_start:
{
lean_object* v_toCold_2992_; lean_object* v_currRecDepth_2993_; lean_object* v_ref_2994_; uint16_t v_optionFlags_2995_; uint8_t v_suppressElabErrors_2996_; uint8_t v_checkDeprecated_2997_; uint8_t v_isRecordingDeps_2998_; lean_object* v_ref_2999_; lean_object* v___x_3000_; lean_object* v___x_3001_; lean_object* v_traceState_3002_; lean_object* v_traces_3003_; lean_object* v___x_3004_; size_t v_sz_3005_; size_t v___x_3006_; lean_object* v___x_3007_; lean_object* v_msg_3008_; lean_object* v___x_3009_; lean_object* v_a_3010_; lean_object* v___x_3012_; uint8_t v_isShared_3013_; uint8_t v_isSharedCheck_3048_; 
v_toCold_2992_ = lean_ctor_get(v___y_2989_, 0);
v_currRecDepth_2993_ = lean_ctor_get(v___y_2989_, 1);
v_ref_2994_ = lean_ctor_get(v___y_2989_, 2);
v_optionFlags_2995_ = lean_ctor_get_uint16(v___y_2989_, sizeof(void*)*3);
v_suppressElabErrors_2996_ = lean_ctor_get_uint8(v___y_2989_, sizeof(void*)*3 + 2);
v_checkDeprecated_2997_ = lean_ctor_get_uint8(v___y_2989_, sizeof(void*)*3 + 3);
v_isRecordingDeps_2998_ = lean_ctor_get_uint8(v___y_2989_, sizeof(void*)*3 + 4);
v_ref_2999_ = l_Lean_replaceRef(v_ref_2987_, v_ref_2994_);
lean_inc(v_currRecDepth_2993_);
lean_inc_ref(v_toCold_2992_);
v___x_3000_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_3000_, 0, v_toCold_2992_);
lean_ctor_set(v___x_3000_, 1, v_currRecDepth_2993_);
lean_ctor_set(v___x_3000_, 2, v_ref_2999_);
lean_ctor_set_uint16(v___x_3000_, sizeof(void*)*3, v_optionFlags_2995_);
lean_ctor_set_uint8(v___x_3000_, sizeof(void*)*3 + 2, v_suppressElabErrors_2996_);
lean_ctor_set_uint8(v___x_3000_, sizeof(void*)*3 + 3, v_checkDeprecated_2997_);
lean_ctor_set_uint8(v___x_3000_, sizeof(void*)*3 + 4, v_isRecordingDeps_2998_);
v___x_3001_ = lean_st_ref_get(v___y_2990_);
v_traceState_3002_ = lean_ctor_get(v___x_3001_, 4);
lean_inc_ref(v_traceState_3002_);
lean_dec(v___x_3001_);
v_traces_3003_ = lean_ctor_get(v_traceState_3002_, 0);
lean_inc_ref(v_traces_3003_);
lean_dec_ref(v_traceState_3002_);
v___x_3004_ = l_Lean_PersistentArray_toArray___redArg(v_traces_3003_);
lean_dec_ref(v_traces_3003_);
v_sz_3005_ = lean_array_size(v___x_3004_);
v___x_3006_ = ((size_t)0ULL);
v___x_3007_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__2_spec__4(v_sz_3005_, v___x_3006_, v___x_3004_);
v_msg_3008_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v_msg_3008_, 0, v_data_2986_);
lean_ctor_set(v_msg_3008_, 1, v_msg_2988_);
lean_ctor_set(v_msg_3008_, 2, v___x_3007_);
v___x_3009_ = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15(v_msg_3008_, v___x_3000_, v___y_2990_);
lean_dec_ref_known(v___x_3000_, 3);
v_a_3010_ = lean_ctor_get(v___x_3009_, 0);
v_isSharedCheck_3048_ = !lean_is_exclusive(v___x_3009_);
if (v_isSharedCheck_3048_ == 0)
{
v___x_3012_ = v___x_3009_;
v_isShared_3013_ = v_isSharedCheck_3048_;
goto v_resetjp_3011_;
}
else
{
lean_inc(v_a_3010_);
lean_dec(v___x_3009_);
v___x_3012_ = lean_box(0);
v_isShared_3013_ = v_isSharedCheck_3048_;
goto v_resetjp_3011_;
}
v_resetjp_3011_:
{
lean_object* v___x_3014_; lean_object* v_traceState_3015_; lean_object* v_env_3016_; lean_object* v_nextMacroScope_3017_; lean_object* v_ngen_3018_; lean_object* v_auxDeclNGen_3019_; lean_object* v_cache_3020_; lean_object* v_recordedDeps_3021_; lean_object* v_messages_3022_; lean_object* v_infoState_3023_; lean_object* v_snapshotTasks_3024_; lean_object* v___x_3026_; uint8_t v_isShared_3027_; uint8_t v_isSharedCheck_3047_; 
v___x_3014_ = lean_st_ref_take(v___y_2990_);
v_traceState_3015_ = lean_ctor_get(v___x_3014_, 4);
v_env_3016_ = lean_ctor_get(v___x_3014_, 0);
v_nextMacroScope_3017_ = lean_ctor_get(v___x_3014_, 1);
v_ngen_3018_ = lean_ctor_get(v___x_3014_, 2);
v_auxDeclNGen_3019_ = lean_ctor_get(v___x_3014_, 3);
v_cache_3020_ = lean_ctor_get(v___x_3014_, 5);
v_recordedDeps_3021_ = lean_ctor_get(v___x_3014_, 6);
v_messages_3022_ = lean_ctor_get(v___x_3014_, 7);
v_infoState_3023_ = lean_ctor_get(v___x_3014_, 8);
v_snapshotTasks_3024_ = lean_ctor_get(v___x_3014_, 9);
v_isSharedCheck_3047_ = !lean_is_exclusive(v___x_3014_);
if (v_isSharedCheck_3047_ == 0)
{
v___x_3026_ = v___x_3014_;
v_isShared_3027_ = v_isSharedCheck_3047_;
goto v_resetjp_3025_;
}
else
{
lean_inc(v_snapshotTasks_3024_);
lean_inc(v_infoState_3023_);
lean_inc(v_messages_3022_);
lean_inc(v_recordedDeps_3021_);
lean_inc(v_cache_3020_);
lean_inc(v_traceState_3015_);
lean_inc(v_auxDeclNGen_3019_);
lean_inc(v_ngen_3018_);
lean_inc(v_nextMacroScope_3017_);
lean_inc(v_env_3016_);
lean_dec(v___x_3014_);
v___x_3026_ = lean_box(0);
v_isShared_3027_ = v_isSharedCheck_3047_;
goto v_resetjp_3025_;
}
v_resetjp_3025_:
{
uint64_t v_tid_3028_; lean_object* v___x_3030_; uint8_t v_isShared_3031_; uint8_t v_isSharedCheck_3045_; 
v_tid_3028_ = lean_ctor_get_uint64(v_traceState_3015_, sizeof(void*)*1);
v_isSharedCheck_3045_ = !lean_is_exclusive(v_traceState_3015_);
if (v_isSharedCheck_3045_ == 0)
{
lean_object* v_unused_3046_; 
v_unused_3046_ = lean_ctor_get(v_traceState_3015_, 0);
lean_dec(v_unused_3046_);
v___x_3030_ = v_traceState_3015_;
v_isShared_3031_ = v_isSharedCheck_3045_;
goto v_resetjp_3029_;
}
else
{
lean_dec(v_traceState_3015_);
v___x_3030_ = lean_box(0);
v_isShared_3031_ = v_isSharedCheck_3045_;
goto v_resetjp_3029_;
}
v_resetjp_3029_:
{
lean_object* v___x_3032_; lean_object* v___x_3033_; lean_object* v___x_3034_; lean_object* v___x_3036_; 
v___x_3032_ = lean_box(0);
v___x_3033_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3033_, 0, v_ref_2987_);
lean_ctor_set(v___x_3033_, 1, v_a_3010_);
v___x_3034_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_2985_, v___x_3033_);
if (v_isShared_3031_ == 0)
{
lean_ctor_set(v___x_3030_, 0, v___x_3034_);
v___x_3036_ = v___x_3030_;
goto v_reusejp_3035_;
}
else
{
lean_object* v_reuseFailAlloc_3044_; 
v_reuseFailAlloc_3044_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_3044_, 0, v___x_3034_);
lean_ctor_set_uint64(v_reuseFailAlloc_3044_, sizeof(void*)*1, v_tid_3028_);
v___x_3036_ = v_reuseFailAlloc_3044_;
goto v_reusejp_3035_;
}
v_reusejp_3035_:
{
lean_object* v___x_3038_; 
if (v_isShared_3027_ == 0)
{
lean_ctor_set(v___x_3026_, 4, v___x_3036_);
v___x_3038_ = v___x_3026_;
goto v_reusejp_3037_;
}
else
{
lean_object* v_reuseFailAlloc_3043_; 
v_reuseFailAlloc_3043_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3043_, 0, v_env_3016_);
lean_ctor_set(v_reuseFailAlloc_3043_, 1, v_nextMacroScope_3017_);
lean_ctor_set(v_reuseFailAlloc_3043_, 2, v_ngen_3018_);
lean_ctor_set(v_reuseFailAlloc_3043_, 3, v_auxDeclNGen_3019_);
lean_ctor_set(v_reuseFailAlloc_3043_, 4, v___x_3036_);
lean_ctor_set(v_reuseFailAlloc_3043_, 5, v_cache_3020_);
lean_ctor_set(v_reuseFailAlloc_3043_, 6, v_recordedDeps_3021_);
lean_ctor_set(v_reuseFailAlloc_3043_, 7, v_messages_3022_);
lean_ctor_set(v_reuseFailAlloc_3043_, 8, v_infoState_3023_);
lean_ctor_set(v_reuseFailAlloc_3043_, 9, v_snapshotTasks_3024_);
v___x_3038_ = v_reuseFailAlloc_3043_;
goto v_reusejp_3037_;
}
v_reusejp_3037_:
{
lean_object* v___x_3039_; lean_object* v___x_3041_; 
v___x_3039_ = lean_st_ref_put(v___y_2990_, v___x_3038_);
if (v_isShared_3013_ == 0)
{
lean_ctor_set(v___x_3012_, 0, v___x_3032_);
v___x_3041_ = v___x_3012_;
goto v_reusejp_3040_;
}
else
{
lean_object* v_reuseFailAlloc_3042_; 
v_reuseFailAlloc_3042_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3042_, 0, v___x_3032_);
v___x_3041_ = v_reuseFailAlloc_3042_;
goto v_reusejp_3040_;
}
v_reusejp_3040_:
{
return v___x_3041_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__2___boxed(lean_object* v_oldTraces_3049_, lean_object* v_data_3050_, lean_object* v_ref_3051_, lean_object* v_msg_3052_, lean_object* v___y_3053_, lean_object* v___y_3054_, lean_object* v___y_3055_){
_start:
{
lean_object* v_res_3056_; 
v_res_3056_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__2(v_oldTraces_3049_, v_data_3050_, v_ref_3051_, v_msg_3052_, v___y_3053_, v___y_3054_);
lean_dec(v___y_3054_);
lean_dec_ref(v___y_3053_);
return v_res_3056_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__3___redArg(lean_object* v_x_3057_){
_start:
{
if (lean_obj_tag(v_x_3057_) == 0)
{
lean_object* v_a_3059_; lean_object* v___x_3061_; uint8_t v_isShared_3062_; uint8_t v_isSharedCheck_3066_; 
v_a_3059_ = lean_ctor_get(v_x_3057_, 0);
v_isSharedCheck_3066_ = !lean_is_exclusive(v_x_3057_);
if (v_isSharedCheck_3066_ == 0)
{
v___x_3061_ = v_x_3057_;
v_isShared_3062_ = v_isSharedCheck_3066_;
goto v_resetjp_3060_;
}
else
{
lean_inc(v_a_3059_);
lean_dec(v_x_3057_);
v___x_3061_ = lean_box(0);
v_isShared_3062_ = v_isSharedCheck_3066_;
goto v_resetjp_3060_;
}
v_resetjp_3060_:
{
lean_object* v___x_3064_; 
if (v_isShared_3062_ == 0)
{
lean_ctor_set_tag(v___x_3061_, 1);
v___x_3064_ = v___x_3061_;
goto v_reusejp_3063_;
}
else
{
lean_object* v_reuseFailAlloc_3065_; 
v_reuseFailAlloc_3065_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3065_, 0, v_a_3059_);
v___x_3064_ = v_reuseFailAlloc_3065_;
goto v_reusejp_3063_;
}
v_reusejp_3063_:
{
return v___x_3064_;
}
}
}
else
{
lean_object* v_a_3067_; lean_object* v___x_3069_; uint8_t v_isShared_3070_; uint8_t v_isSharedCheck_3074_; 
v_a_3067_ = lean_ctor_get(v_x_3057_, 0);
v_isSharedCheck_3074_ = !lean_is_exclusive(v_x_3057_);
if (v_isSharedCheck_3074_ == 0)
{
v___x_3069_ = v_x_3057_;
v_isShared_3070_ = v_isSharedCheck_3074_;
goto v_resetjp_3068_;
}
else
{
lean_inc(v_a_3067_);
lean_dec(v_x_3057_);
v___x_3069_ = lean_box(0);
v_isShared_3070_ = v_isSharedCheck_3074_;
goto v_resetjp_3068_;
}
v_resetjp_3068_:
{
lean_object* v___x_3072_; 
if (v_isShared_3070_ == 0)
{
lean_ctor_set_tag(v___x_3069_, 0);
v___x_3072_ = v___x_3069_;
goto v_reusejp_3071_;
}
else
{
lean_object* v_reuseFailAlloc_3073_; 
v_reuseFailAlloc_3073_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3073_, 0, v_a_3067_);
v___x_3072_ = v_reuseFailAlloc_3073_;
goto v_reusejp_3071_;
}
v_reusejp_3071_:
{
return v___x_3072_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__3___redArg___boxed(lean_object* v_x_3075_, lean_object* v___y_3076_){
_start:
{
lean_object* v_res_3077_; 
v_res_3077_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__3___redArg(v_x_3075_);
return v_res_3077_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__4(lean_object* v_e_3078_){
_start:
{
if (lean_obj_tag(v_e_3078_) == 0)
{
uint8_t v___x_3079_; 
v___x_3079_ = 2;
return v___x_3079_;
}
else
{
uint8_t v___x_3080_; 
v___x_3080_ = 0;
return v___x_3080_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__4___boxed(lean_object* v_e_3081_){
_start:
{
uint8_t v_res_3082_; lean_object* v_r_3083_; 
v_res_3082_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__4(v_e_3081_);
lean_dec_ref(v_e_3081_);
v_r_3083_ = lean_box(v_res_3082_);
return v_r_3083_;
}
}
static double _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__0(void){
_start:
{
lean_object* v___x_3084_; double v___x_3085_; 
v___x_3084_ = lean_unsigned_to_nat(0u);
v___x_3085_ = lean_float_of_nat(v___x_3084_);
return v___x_3085_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__2(void){
_start:
{
lean_object* v___x_3087_; lean_object* v___x_3088_; 
v___x_3087_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__1));
v___x_3088_ = l_Lean_stringToMessageData(v___x_3087_);
return v___x_3088_;
}
}
static double _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__3(void){
_start:
{
lean_object* v___x_3089_; double v___x_3090_; 
v___x_3089_ = lean_unsigned_to_nat(1000u);
v___x_3090_ = lean_float_of_nat(v___x_3089_);
return v___x_3090_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2(lean_object* v_cls_3091_, uint8_t v_collapsed_3092_, lean_object* v_tag_3093_, lean_object* v_opts_3094_, uint8_t v_clsEnabled_3095_, lean_object* v_oldTraces_3096_, lean_object* v_msg_3097_, lean_object* v_resStartStop_3098_, lean_object* v___y_3099_, lean_object* v___y_3100_){
_start:
{
lean_object* v_fst_3102_; lean_object* v_snd_3103_; lean_object* v___y_3105_; lean_object* v___y_3106_; lean_object* v_data_3107_; lean_object* v_fst_3110_; lean_object* v_snd_3111_; lean_object* v___x_3112_; uint8_t v___x_3113_; lean_object* v___y_3115_; lean_object* v_a_3116_; uint8_t v___y_3131_; double v___y_3163_; 
v_fst_3102_ = lean_ctor_get(v_resStartStop_3098_, 0);
lean_inc(v_fst_3102_);
v_snd_3103_ = lean_ctor_get(v_resStartStop_3098_, 1);
lean_inc(v_snd_3103_);
lean_dec_ref(v_resStartStop_3098_);
v_fst_3110_ = lean_ctor_get(v_snd_3103_, 0);
lean_inc(v_fst_3110_);
v_snd_3111_ = lean_ctor_get(v_snd_3103_, 1);
lean_inc(v_snd_3111_);
lean_dec(v_snd_3103_);
v___x_3112_ = l_Lean_trace_profiler;
v___x_3113_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v_opts_3094_, v___x_3112_);
if (v___x_3113_ == 0)
{
v___y_3131_ = v___x_3113_;
goto v___jp_3130_;
}
else
{
lean_object* v___x_3168_; uint8_t v___x_3169_; 
v___x_3168_ = l_Lean_trace_profiler_useHeartbeats;
v___x_3169_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v_opts_3094_, v___x_3168_);
if (v___x_3169_ == 0)
{
lean_object* v___x_3170_; lean_object* v___x_3171_; double v___x_3172_; double v___x_3173_; double v___x_3174_; 
v___x_3170_ = l_Lean_trace_profiler_threshold;
v___x_3171_ = l_Lean_Option_get___at___00__private_Lean_AddDecl_0__Lean_kernelMaxRecDepth_spec__0(v_opts_3094_, v___x_3170_);
v___x_3172_ = lean_float_of_nat(v___x_3171_);
lean_dec(v___x_3171_);
v___x_3173_ = lean_float_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__3, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__3_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__3);
v___x_3174_ = lean_float_div(v___x_3172_, v___x_3173_);
v___y_3163_ = v___x_3174_;
goto v___jp_3162_;
}
else
{
lean_object* v___x_3175_; lean_object* v___x_3176_; double v___x_3177_; 
v___x_3175_ = l_Lean_trace_profiler_threshold;
v___x_3176_ = l_Lean_Option_get___at___00__private_Lean_AddDecl_0__Lean_kernelMaxRecDepth_spec__0(v_opts_3094_, v___x_3175_);
v___x_3177_ = lean_float_of_nat(v___x_3176_);
lean_dec(v___x_3176_);
v___y_3163_ = v___x_3177_;
goto v___jp_3162_;
}
}
v___jp_3104_:
{
lean_object* v___x_3108_; 
lean_inc(v___y_3106_);
v___x_3108_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__2(v_oldTraces_3096_, v_data_3107_, v___y_3106_, v___y_3105_, v___y_3099_, v___y_3100_);
if (lean_obj_tag(v___x_3108_) == 0)
{
lean_object* v___x_3109_; 
lean_dec_ref_known(v___x_3108_, 1);
v___x_3109_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__3___redArg(v_fst_3102_);
return v___x_3109_;
}
else
{
lean_dec(v_fst_3102_);
return v___x_3108_;
}
}
v___jp_3114_:
{
uint8_t v_result_3117_; lean_object* v___x_3118_; lean_object* v___x_3119_; double v___x_3120_; lean_object* v_data_3121_; 
v_result_3117_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__4(v_fst_3102_);
v___x_3118_ = lean_box(v_result_3117_);
v___x_3119_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3119_, 0, v___x_3118_);
v___x_3120_ = lean_float_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__0, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__0);
lean_inc_ref(v_tag_3093_);
lean_inc_ref(v___x_3119_);
lean_inc(v_cls_3091_);
v_data_3121_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_3121_, 0, v_cls_3091_);
lean_ctor_set(v_data_3121_, 1, v___x_3119_);
lean_ctor_set(v_data_3121_, 2, v_tag_3093_);
lean_ctor_set_float(v_data_3121_, sizeof(void*)*3, v___x_3120_);
lean_ctor_set_float(v_data_3121_, sizeof(void*)*3 + 8, v___x_3120_);
lean_ctor_set_uint8(v_data_3121_, sizeof(void*)*3 + 16, v_collapsed_3092_);
if (v___x_3113_ == 0)
{
lean_dec_ref_known(v___x_3119_, 1);
lean_dec(v_snd_3111_);
lean_dec(v_fst_3110_);
lean_dec_ref(v_tag_3093_);
lean_dec(v_cls_3091_);
v___y_3105_ = v_a_3116_;
v___y_3106_ = v___y_3115_;
v_data_3107_ = v_data_3121_;
goto v___jp_3104_;
}
else
{
lean_object* v_data_3122_; double v___x_3123_; double v___x_3124_; 
lean_dec_ref_known(v_data_3121_, 3);
v_data_3122_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_3122_, 0, v_cls_3091_);
lean_ctor_set(v_data_3122_, 1, v___x_3119_);
lean_ctor_set(v_data_3122_, 2, v_tag_3093_);
v___x_3123_ = lean_unbox_float(v_fst_3110_);
lean_dec(v_fst_3110_);
lean_ctor_set_float(v_data_3122_, sizeof(void*)*3, v___x_3123_);
v___x_3124_ = lean_unbox_float(v_snd_3111_);
lean_dec(v_snd_3111_);
lean_ctor_set_float(v_data_3122_, sizeof(void*)*3 + 8, v___x_3124_);
lean_ctor_set_uint8(v_data_3122_, sizeof(void*)*3 + 16, v_collapsed_3092_);
v___y_3105_ = v_a_3116_;
v___y_3106_ = v___y_3115_;
v_data_3107_ = v_data_3122_;
goto v___jp_3104_;
}
}
v___jp_3125_:
{
lean_object* v_ref_3126_; lean_object* v___x_3127_; 
v_ref_3126_ = lean_ctor_get(v___y_3099_, 2);
lean_inc(v___y_3100_);
lean_inc_ref(v___y_3099_);
lean_inc(v_fst_3102_);
v___x_3127_ = lean_apply_4(v_msg_3097_, v_fst_3102_, v___y_3099_, v___y_3100_, lean_box(0));
if (lean_obj_tag(v___x_3127_) == 0)
{
lean_object* v_a_3128_; 
v_a_3128_ = lean_ctor_get(v___x_3127_, 0);
lean_inc(v_a_3128_);
lean_dec_ref_known(v___x_3127_, 1);
v___y_3115_ = v_ref_3126_;
v_a_3116_ = v_a_3128_;
goto v___jp_3114_;
}
else
{
lean_object* v___x_3129_; 
lean_dec_ref_known(v___x_3127_, 1);
v___x_3129_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__2, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__2_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__2);
v___y_3115_ = v_ref_3126_;
v_a_3116_ = v___x_3129_;
goto v___jp_3114_;
}
}
v___jp_3130_:
{
if (v_clsEnabled_3095_ == 0)
{
if (v___y_3131_ == 0)
{
lean_object* v___x_3132_; lean_object* v_traceState_3133_; lean_object* v_env_3134_; lean_object* v_nextMacroScope_3135_; lean_object* v_ngen_3136_; lean_object* v_auxDeclNGen_3137_; lean_object* v_cache_3138_; lean_object* v_recordedDeps_3139_; lean_object* v_messages_3140_; lean_object* v_infoState_3141_; lean_object* v_snapshotTasks_3142_; lean_object* v___x_3144_; uint8_t v_isShared_3145_; uint8_t v_isSharedCheck_3161_; 
lean_dec(v_snd_3111_);
lean_dec(v_fst_3110_);
lean_dec_ref(v_msg_3097_);
lean_dec_ref(v_tag_3093_);
lean_dec(v_cls_3091_);
v___x_3132_ = lean_st_ref_take(v___y_3100_);
v_traceState_3133_ = lean_ctor_get(v___x_3132_, 4);
v_env_3134_ = lean_ctor_get(v___x_3132_, 0);
v_nextMacroScope_3135_ = lean_ctor_get(v___x_3132_, 1);
v_ngen_3136_ = lean_ctor_get(v___x_3132_, 2);
v_auxDeclNGen_3137_ = lean_ctor_get(v___x_3132_, 3);
v_cache_3138_ = lean_ctor_get(v___x_3132_, 5);
v_recordedDeps_3139_ = lean_ctor_get(v___x_3132_, 6);
v_messages_3140_ = lean_ctor_get(v___x_3132_, 7);
v_infoState_3141_ = lean_ctor_get(v___x_3132_, 8);
v_snapshotTasks_3142_ = lean_ctor_get(v___x_3132_, 9);
v_isSharedCheck_3161_ = !lean_is_exclusive(v___x_3132_);
if (v_isSharedCheck_3161_ == 0)
{
v___x_3144_ = v___x_3132_;
v_isShared_3145_ = v_isSharedCheck_3161_;
goto v_resetjp_3143_;
}
else
{
lean_inc(v_snapshotTasks_3142_);
lean_inc(v_infoState_3141_);
lean_inc(v_messages_3140_);
lean_inc(v_recordedDeps_3139_);
lean_inc(v_cache_3138_);
lean_inc(v_traceState_3133_);
lean_inc(v_auxDeclNGen_3137_);
lean_inc(v_ngen_3136_);
lean_inc(v_nextMacroScope_3135_);
lean_inc(v_env_3134_);
lean_dec(v___x_3132_);
v___x_3144_ = lean_box(0);
v_isShared_3145_ = v_isSharedCheck_3161_;
goto v_resetjp_3143_;
}
v_resetjp_3143_:
{
uint64_t v_tid_3146_; lean_object* v_traces_3147_; lean_object* v___x_3149_; uint8_t v_isShared_3150_; uint8_t v_isSharedCheck_3160_; 
v_tid_3146_ = lean_ctor_get_uint64(v_traceState_3133_, sizeof(void*)*1);
v_traces_3147_ = lean_ctor_get(v_traceState_3133_, 0);
v_isSharedCheck_3160_ = !lean_is_exclusive(v_traceState_3133_);
if (v_isSharedCheck_3160_ == 0)
{
v___x_3149_ = v_traceState_3133_;
v_isShared_3150_ = v_isSharedCheck_3160_;
goto v_resetjp_3148_;
}
else
{
lean_inc(v_traces_3147_);
lean_dec(v_traceState_3133_);
v___x_3149_ = lean_box(0);
v_isShared_3150_ = v_isSharedCheck_3160_;
goto v_resetjp_3148_;
}
v_resetjp_3148_:
{
lean_object* v___x_3151_; lean_object* v___x_3153_; 
v___x_3151_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_3096_, v_traces_3147_);
lean_dec_ref(v_traces_3147_);
if (v_isShared_3150_ == 0)
{
lean_ctor_set(v___x_3149_, 0, v___x_3151_);
v___x_3153_ = v___x_3149_;
goto v_reusejp_3152_;
}
else
{
lean_object* v_reuseFailAlloc_3159_; 
v_reuseFailAlloc_3159_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_3159_, 0, v___x_3151_);
lean_ctor_set_uint64(v_reuseFailAlloc_3159_, sizeof(void*)*1, v_tid_3146_);
v___x_3153_ = v_reuseFailAlloc_3159_;
goto v_reusejp_3152_;
}
v_reusejp_3152_:
{
lean_object* v___x_3155_; 
if (v_isShared_3145_ == 0)
{
lean_ctor_set(v___x_3144_, 4, v___x_3153_);
v___x_3155_ = v___x_3144_;
goto v_reusejp_3154_;
}
else
{
lean_object* v_reuseFailAlloc_3158_; 
v_reuseFailAlloc_3158_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3158_, 0, v_env_3134_);
lean_ctor_set(v_reuseFailAlloc_3158_, 1, v_nextMacroScope_3135_);
lean_ctor_set(v_reuseFailAlloc_3158_, 2, v_ngen_3136_);
lean_ctor_set(v_reuseFailAlloc_3158_, 3, v_auxDeclNGen_3137_);
lean_ctor_set(v_reuseFailAlloc_3158_, 4, v___x_3153_);
lean_ctor_set(v_reuseFailAlloc_3158_, 5, v_cache_3138_);
lean_ctor_set(v_reuseFailAlloc_3158_, 6, v_recordedDeps_3139_);
lean_ctor_set(v_reuseFailAlloc_3158_, 7, v_messages_3140_);
lean_ctor_set(v_reuseFailAlloc_3158_, 8, v_infoState_3141_);
lean_ctor_set(v_reuseFailAlloc_3158_, 9, v_snapshotTasks_3142_);
v___x_3155_ = v_reuseFailAlloc_3158_;
goto v_reusejp_3154_;
}
v_reusejp_3154_:
{
lean_object* v___x_3156_; lean_object* v___x_3157_; 
v___x_3156_ = lean_st_ref_put(v___y_3100_, v___x_3155_);
v___x_3157_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__3___redArg(v_fst_3102_);
return v___x_3157_;
}
}
}
}
}
else
{
goto v___jp_3125_;
}
}
else
{
goto v___jp_3125_;
}
}
v___jp_3162_:
{
double v___x_3164_; double v___x_3165_; double v___x_3166_; uint8_t v___x_3167_; 
v___x_3164_ = lean_unbox_float(v_snd_3111_);
v___x_3165_ = lean_unbox_float(v_fst_3110_);
v___x_3166_ = lean_float_sub(v___x_3164_, v___x_3165_);
v___x_3167_ = lean_float_decLt(v___y_3163_, v___x_3166_);
v___y_3131_ = v___x_3167_;
goto v___jp_3130_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___boxed(lean_object* v_cls_3178_, lean_object* v_collapsed_3179_, lean_object* v_tag_3180_, lean_object* v_opts_3181_, lean_object* v_clsEnabled_3182_, lean_object* v_oldTraces_3183_, lean_object* v_msg_3184_, lean_object* v_resStartStop_3185_, lean_object* v___y_3186_, lean_object* v___y_3187_, lean_object* v___y_3188_){
_start:
{
uint8_t v_collapsed_boxed_3189_; uint8_t v_clsEnabled_boxed_3190_; lean_object* v_res_3191_; 
v_collapsed_boxed_3189_ = lean_unbox(v_collapsed_3179_);
v_clsEnabled_boxed_3190_ = lean_unbox(v_clsEnabled_3182_);
v_res_3191_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2(v_cls_3178_, v_collapsed_boxed_3189_, v_tag_3180_, v_opts_3181_, v_clsEnabled_boxed_3190_, v_oldTraces_3183_, v_msg_3184_, v_resStartStop_3185_, v___y_3186_, v___y_3187_);
lean_dec(v___y_3187_);
lean_dec_ref(v___y_3186_);
lean_dec_ref(v_opts_3181_);
return v_res_3191_;
}
}
static double _init_l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__1(void){
_start:
{
lean_object* v___x_3194_; double v___x_3195_; 
v___x_3194_ = lean_unsigned_to_nat(1000000000u);
v___x_3195_ = lean_float_of_nat(v___x_3194_);
return v___x_3195_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1(lean_object* v_decl_3196_, lean_object* v___x_3197_, uint8_t v___x_3198_, lean_object* v___x_3199_, lean_object* v___f_3200_, lean_object* v___y_3201_, lean_object* v___y_3202_){
_start:
{
lean_object* v___y_3205_; lean_object* v_a_3206_; lean_object* v___y_3219_; lean_object* v_a_3220_; lean_object* v_toCold_3232_; lean_object* v_options_3233_; uint8_t v_hasTrace_3234_; 
v_toCold_3232_ = lean_ctor_get(v___y_3201_, 0);
v_options_3233_ = lean_ctor_get(v_toCold_3232_, 2);
v_hasTrace_3234_ = lean_ctor_get_uint8(v_options_3233_, sizeof(void*)*1);
if (v_hasTrace_3234_ == 0)
{
lean_object* v_cancelTk_x3f_3235_; lean_object* v___x_3236_; 
lean_dec_ref(v___f_3200_);
lean_dec_ref(v___x_3199_);
lean_dec(v___x_3197_);
v_cancelTk_x3f_3235_ = lean_ctor_get(v_toCold_3232_, 10);
lean_inc(v_decl_3196_);
v___x_3236_ = l_Lean_warnIfUsesSorry(v_decl_3196_, v___y_3201_, v___y_3202_);
if (lean_obj_tag(v___x_3236_) == 0)
{
lean_object* v___x_3237_; 
lean_dec_ref_known(v___x_3236_, 1);
lean_inc(v_decl_3196_);
v___x_3237_ = l_Lean_checkTrustEvalAsAxioms(v_decl_3196_, v___y_3201_, v___y_3202_);
if (lean_obj_tag(v___x_3237_) == 0)
{
lean_object* v___x_3238_; lean_object* v_env_3239_; lean_object* v___x_3240_; lean_object* v___x_3241_; lean_object* v___x_3242_; 
lean_dec_ref_known(v___x_3237_, 1);
v___x_3238_ = lean_st_ref_get(v___y_3202_);
v_env_3239_ = lean_ctor_get(v___x_3238_, 0);
lean_inc_ref(v_env_3239_);
lean_dec(v___x_3238_);
v___x_3240_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_3201_);
v___x_3241_ = l___private_Lean_AddDecl_0__Lean_Environment_addDeclAux(v_env_3239_, v___x_3240_, v_decl_3196_, v_cancelTk_x3f_3235_);
lean_dec_ref(v___x_3240_);
v___x_3242_ = l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___redArg(v___x_3241_, v___y_3201_, v___y_3202_);
if (lean_obj_tag(v___x_3242_) == 0)
{
lean_object* v_a_3243_; lean_object* v___x_3244_; 
lean_dec(v_decl_3196_);
v_a_3243_ = lean_ctor_get(v___x_3242_, 0);
lean_inc(v_a_3243_);
lean_dec_ref_known(v___x_3242_, 1);
v___x_3244_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v_a_3243_, v___y_3202_);
return v___x_3244_;
}
else
{
lean_object* v_a_3245_; lean_object* v___x_3247_; uint8_t v_isShared_3248_; uint8_t v_isSharedCheck_3252_; 
v_a_3245_ = lean_ctor_get(v___x_3242_, 0);
v_isSharedCheck_3252_ = !lean_is_exclusive(v___x_3242_);
if (v_isSharedCheck_3252_ == 0)
{
v___x_3247_ = v___x_3242_;
v_isShared_3248_ = v_isSharedCheck_3252_;
goto v_resetjp_3246_;
}
else
{
lean_inc(v_a_3245_);
lean_dec(v___x_3242_);
v___x_3247_ = lean_box(0);
v_isShared_3248_ = v_isSharedCheck_3252_;
goto v_resetjp_3246_;
}
v_resetjp_3246_:
{
lean_object* v___x_3250_; 
lean_inc(v_a_3245_);
if (v_isShared_3248_ == 0)
{
v___x_3250_ = v___x_3247_;
goto v_reusejp_3249_;
}
else
{
lean_object* v_reuseFailAlloc_3251_; 
v_reuseFailAlloc_3251_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3251_, 0, v_a_3245_);
v___x_3250_ = v_reuseFailAlloc_3251_;
goto v_reusejp_3249_;
}
v_reusejp_3249_:
{
v___y_3219_ = v___x_3250_;
v_a_3220_ = v_a_3245_;
goto v___jp_3218_;
}
}
}
}
else
{
lean_dec(v_decl_3196_);
return v___x_3237_;
}
}
else
{
lean_dec(v_decl_3196_);
return v___x_3236_;
}
}
else
{
lean_object* v_cancelTk_x3f_3253_; lean_object* v_inheritedTraceOptions_3254_; lean_object* v___x_3255_; lean_object* v___x_3256_; uint8_t v___x_3257_; lean_object* v___y_3259_; lean_object* v___y_3260_; lean_object* v_a_3261_; lean_object* v___y_3274_; lean_object* v___y_3275_; lean_object* v_a_3276_; lean_object* v___y_3279_; lean_object* v___y_3280_; lean_object* v_a_3281_; lean_object* v___y_3287_; lean_object* v___y_3288_; lean_object* v_a_3289_; lean_object* v___y_3299_; lean_object* v___y_3300_; lean_object* v_a_3301_; lean_object* v___y_3304_; lean_object* v___y_3305_; lean_object* v_a_3306_; 
v_cancelTk_x3f_3253_ = lean_ctor_get(v_toCold_3232_, 10);
v_inheritedTraceOptions_3254_ = lean_ctor_get(v_toCold_3232_, 11);
v___x_3255_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0));
lean_inc(v___x_3197_);
v___x_3256_ = l_Lean_Name_append(v___x_3255_, v___x_3197_);
v___x_3257_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3254_, v_options_3233_, v___x_3256_);
lean_dec(v___x_3256_);
if (v___x_3257_ == 0)
{
lean_object* v___x_3358_; uint8_t v___x_3359_; 
v___x_3358_ = l_Lean_trace_profiler;
v___x_3359_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v_options_3233_, v___x_3358_);
if (v___x_3359_ == 0)
{
lean_object* v___x_3360_; 
lean_dec_ref(v___f_3200_);
lean_dec_ref(v___x_3199_);
lean_dec(v___x_3197_);
lean_inc(v_decl_3196_);
v___x_3360_ = l_Lean_warnIfUsesSorry(v_decl_3196_, v___y_3201_, v___y_3202_);
if (lean_obj_tag(v___x_3360_) == 0)
{
lean_object* v___x_3361_; 
lean_dec_ref_known(v___x_3360_, 1);
lean_inc(v_decl_3196_);
v___x_3361_ = l_Lean_checkTrustEvalAsAxioms(v_decl_3196_, v___y_3201_, v___y_3202_);
if (lean_obj_tag(v___x_3361_) == 0)
{
lean_object* v___x_3362_; lean_object* v_env_3363_; lean_object* v___x_3364_; lean_object* v___x_3365_; lean_object* v___x_3366_; 
lean_dec_ref_known(v___x_3361_, 1);
v___x_3362_ = lean_st_ref_get(v___y_3202_);
v_env_3363_ = lean_ctor_get(v___x_3362_, 0);
lean_inc_ref(v_env_3363_);
lean_dec(v___x_3362_);
v___x_3364_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_3201_);
v___x_3365_ = l___private_Lean_AddDecl_0__Lean_Environment_addDeclAux(v_env_3363_, v___x_3364_, v_decl_3196_, v_cancelTk_x3f_3253_);
lean_dec_ref(v___x_3364_);
v___x_3366_ = l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___redArg(v___x_3365_, v___y_3201_, v___y_3202_);
if (lean_obj_tag(v___x_3366_) == 0)
{
lean_object* v_a_3367_; lean_object* v___x_3368_; 
lean_dec(v_decl_3196_);
v_a_3367_ = lean_ctor_get(v___x_3366_, 0);
lean_inc(v_a_3367_);
lean_dec_ref_known(v___x_3366_, 1);
v___x_3368_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v_a_3367_, v___y_3202_);
return v___x_3368_;
}
else
{
lean_object* v_a_3369_; lean_object* v___x_3371_; uint8_t v_isShared_3372_; uint8_t v_isSharedCheck_3376_; 
v_a_3369_ = lean_ctor_get(v___x_3366_, 0);
v_isSharedCheck_3376_ = !lean_is_exclusive(v___x_3366_);
if (v_isSharedCheck_3376_ == 0)
{
v___x_3371_ = v___x_3366_;
v_isShared_3372_ = v_isSharedCheck_3376_;
goto v_resetjp_3370_;
}
else
{
lean_inc(v_a_3369_);
lean_dec(v___x_3366_);
v___x_3371_ = lean_box(0);
v_isShared_3372_ = v_isSharedCheck_3376_;
goto v_resetjp_3370_;
}
v_resetjp_3370_:
{
lean_object* v___x_3374_; 
lean_inc(v_a_3369_);
if (v_isShared_3372_ == 0)
{
v___x_3374_ = v___x_3371_;
goto v_reusejp_3373_;
}
else
{
lean_object* v_reuseFailAlloc_3375_; 
v_reuseFailAlloc_3375_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3375_, 0, v_a_3369_);
v___x_3374_ = v_reuseFailAlloc_3375_;
goto v_reusejp_3373_;
}
v_reusejp_3373_:
{
v___y_3205_ = v___x_3374_;
v_a_3206_ = v_a_3369_;
goto v___jp_3204_;
}
}
}
}
else
{
lean_dec(v_decl_3196_);
return v___x_3361_;
}
}
else
{
lean_dec(v_decl_3196_);
return v___x_3360_;
}
}
else
{
goto v___jp_3311_;
}
}
else
{
goto v___jp_3311_;
}
v___jp_3258_:
{
lean_object* v___x_3262_; double v___x_3263_; double v___x_3264_; double v___x_3265_; double v___x_3266_; double v___x_3267_; lean_object* v___x_3268_; lean_object* v___x_3269_; lean_object* v___x_3270_; lean_object* v___x_3271_; lean_object* v___x_3272_; 
v___x_3262_ = lean_io_mono_nanos_now();
v___x_3263_ = lean_float_of_nat(v___y_3260_);
lean_dec(v___y_3260_);
v___x_3264_ = lean_float_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__1, &l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__1_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__1);
v___x_3265_ = lean_float_div(v___x_3263_, v___x_3264_);
v___x_3266_ = lean_float_of_nat(v___x_3262_);
lean_dec(v___x_3262_);
v___x_3267_ = lean_float_div(v___x_3266_, v___x_3264_);
v___x_3268_ = lean_box_float(v___x_3265_);
v___x_3269_ = lean_box_float(v___x_3267_);
v___x_3270_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3270_, 0, v___x_3268_);
lean_ctor_set(v___x_3270_, 1, v___x_3269_);
v___x_3271_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3271_, 0, v_a_3261_);
lean_ctor_set(v___x_3271_, 1, v___x_3270_);
v___x_3272_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2(v___x_3197_, v___x_3198_, v___x_3199_, v_options_3233_, v___x_3257_, v___y_3259_, v___f_3200_, v___x_3271_, v___y_3201_, v___y_3202_);
return v___x_3272_;
}
v___jp_3273_:
{
lean_object* v___x_3277_; 
v___x_3277_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3277_, 0, v_a_3276_);
v___y_3259_ = v___y_3275_;
v___y_3260_ = v___y_3274_;
v_a_3261_ = v___x_3277_;
goto v___jp_3258_;
}
v___jp_3278_:
{
uint8_t v___x_3282_; 
v___x_3282_ = l_Lean_Exception_isInterrupt(v_a_3281_);
if (v___x_3282_ == 0)
{
uint8_t v___x_3283_; 
lean_inc_ref(v_a_3281_);
v___x_3283_ = l_Lean_Exception_isRuntime(v_a_3281_);
if (v___x_3283_ == 0)
{
lean_object* v___x_3284_; 
v___x_3284_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom(v_decl_3196_, v___y_3201_, v___y_3202_);
if (lean_obj_tag(v___x_3284_) == 0)
{
lean_dec_ref_known(v___x_3284_, 1);
v___y_3274_ = v___y_3280_;
v___y_3275_ = v___y_3279_;
v_a_3276_ = v_a_3281_;
goto v___jp_3273_;
}
else
{
lean_object* v_a_3285_; 
lean_dec_ref(v_a_3281_);
v_a_3285_ = lean_ctor_get(v___x_3284_, 0);
lean_inc(v_a_3285_);
lean_dec_ref_known(v___x_3284_, 1);
v___y_3274_ = v___y_3280_;
v___y_3275_ = v___y_3279_;
v_a_3276_ = v_a_3285_;
goto v___jp_3273_;
}
}
else
{
lean_dec(v_decl_3196_);
v___y_3274_ = v___y_3280_;
v___y_3275_ = v___y_3279_;
v_a_3276_ = v_a_3281_;
goto v___jp_3273_;
}
}
else
{
lean_dec(v_decl_3196_);
v___y_3274_ = v___y_3280_;
v___y_3275_ = v___y_3279_;
v_a_3276_ = v_a_3281_;
goto v___jp_3273_;
}
}
v___jp_3286_:
{
lean_object* v___x_3290_; double v___x_3291_; double v___x_3292_; lean_object* v___x_3293_; lean_object* v___x_3294_; lean_object* v___x_3295_; lean_object* v___x_3296_; lean_object* v___x_3297_; 
v___x_3290_ = lean_io_get_num_heartbeats();
v___x_3291_ = lean_float_of_nat(v___y_3288_);
lean_dec(v___y_3288_);
v___x_3292_ = lean_float_of_nat(v___x_3290_);
lean_dec(v___x_3290_);
v___x_3293_ = lean_box_float(v___x_3291_);
v___x_3294_ = lean_box_float(v___x_3292_);
v___x_3295_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3295_, 0, v___x_3293_);
lean_ctor_set(v___x_3295_, 1, v___x_3294_);
v___x_3296_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3296_, 0, v_a_3289_);
lean_ctor_set(v___x_3296_, 1, v___x_3295_);
v___x_3297_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2(v___x_3197_, v___x_3198_, v___x_3199_, v_options_3233_, v___x_3257_, v___y_3287_, v___f_3200_, v___x_3296_, v___y_3201_, v___y_3202_);
return v___x_3297_;
}
v___jp_3298_:
{
lean_object* v___x_3302_; 
v___x_3302_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3302_, 0, v_a_3301_);
v___y_3287_ = v___y_3299_;
v___y_3288_ = v___y_3300_;
v_a_3289_ = v___x_3302_;
goto v___jp_3286_;
}
v___jp_3303_:
{
uint8_t v___x_3307_; 
v___x_3307_ = l_Lean_Exception_isInterrupt(v_a_3306_);
if (v___x_3307_ == 0)
{
uint8_t v___x_3308_; 
lean_inc_ref(v_a_3306_);
v___x_3308_ = l_Lean_Exception_isRuntime(v_a_3306_);
if (v___x_3308_ == 0)
{
lean_object* v___x_3309_; 
v___x_3309_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom(v_decl_3196_, v___y_3201_, v___y_3202_);
if (lean_obj_tag(v___x_3309_) == 0)
{
lean_dec_ref_known(v___x_3309_, 1);
v___y_3299_ = v___y_3304_;
v___y_3300_ = v___y_3305_;
v_a_3301_ = v_a_3306_;
goto v___jp_3298_;
}
else
{
lean_object* v_a_3310_; 
lean_dec_ref(v_a_3306_);
v_a_3310_ = lean_ctor_get(v___x_3309_, 0);
lean_inc(v_a_3310_);
lean_dec_ref_known(v___x_3309_, 1);
v___y_3299_ = v___y_3304_;
v___y_3300_ = v___y_3305_;
v_a_3301_ = v_a_3310_;
goto v___jp_3298_;
}
}
else
{
lean_dec(v_decl_3196_);
v___y_3299_ = v___y_3304_;
v___y_3300_ = v___y_3305_;
v_a_3301_ = v_a_3306_;
goto v___jp_3298_;
}
}
else
{
lean_dec(v_decl_3196_);
v___y_3299_ = v___y_3304_;
v___y_3300_ = v___y_3305_;
v_a_3301_ = v_a_3306_;
goto v___jp_3298_;
}
}
v___jp_3311_:
{
lean_object* v___x_3312_; lean_object* v_a_3313_; lean_object* v___x_3314_; uint8_t v___x_3315_; 
v___x_3312_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg(v___y_3202_);
v_a_3313_ = lean_ctor_get(v___x_3312_, 0);
lean_inc(v_a_3313_);
lean_dec_ref(v___x_3312_);
v___x_3314_ = l_Lean_trace_profiler_useHeartbeats;
v___x_3315_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v_options_3233_, v___x_3314_);
if (v___x_3315_ == 0)
{
lean_object* v___x_3316_; lean_object* v___x_3317_; 
v___x_3316_ = lean_io_mono_nanos_now();
lean_inc(v_decl_3196_);
v___x_3317_ = l_Lean_warnIfUsesSorry(v_decl_3196_, v___y_3201_, v___y_3202_);
if (lean_obj_tag(v___x_3317_) == 0)
{
lean_object* v___x_3318_; 
lean_dec_ref_known(v___x_3317_, 1);
lean_inc(v_decl_3196_);
v___x_3318_ = l_Lean_checkTrustEvalAsAxioms(v_decl_3196_, v___y_3201_, v___y_3202_);
if (lean_obj_tag(v___x_3318_) == 0)
{
lean_object* v___x_3319_; lean_object* v_env_3320_; lean_object* v___x_3321_; lean_object* v___x_3322_; lean_object* v___x_3323_; 
lean_dec_ref_known(v___x_3318_, 1);
v___x_3319_ = lean_st_ref_get(v___y_3202_);
v_env_3320_ = lean_ctor_get(v___x_3319_, 0);
lean_inc_ref(v_env_3320_);
lean_dec(v___x_3319_);
v___x_3321_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_3201_);
v___x_3322_ = l___private_Lean_AddDecl_0__Lean_Environment_addDeclAux(v_env_3320_, v___x_3321_, v_decl_3196_, v_cancelTk_x3f_3253_);
lean_dec_ref(v___x_3321_);
v___x_3323_ = l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___redArg(v___x_3322_, v___y_3201_, v___y_3202_);
if (lean_obj_tag(v___x_3323_) == 0)
{
lean_object* v_a_3324_; lean_object* v___x_3325_; lean_object* v_a_3326_; lean_object* v___x_3328_; uint8_t v_isShared_3329_; uint8_t v_isSharedCheck_3333_; 
lean_dec(v_decl_3196_);
v_a_3324_ = lean_ctor_get(v___x_3323_, 0);
lean_inc(v_a_3324_);
lean_dec_ref_known(v___x_3323_, 1);
v___x_3325_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v_a_3324_, v___y_3202_);
v_a_3326_ = lean_ctor_get(v___x_3325_, 0);
v_isSharedCheck_3333_ = !lean_is_exclusive(v___x_3325_);
if (v_isSharedCheck_3333_ == 0)
{
v___x_3328_ = v___x_3325_;
v_isShared_3329_ = v_isSharedCheck_3333_;
goto v_resetjp_3327_;
}
else
{
lean_inc(v_a_3326_);
lean_dec(v___x_3325_);
v___x_3328_ = lean_box(0);
v_isShared_3329_ = v_isSharedCheck_3333_;
goto v_resetjp_3327_;
}
v_resetjp_3327_:
{
lean_object* v___x_3331_; 
if (v_isShared_3329_ == 0)
{
lean_ctor_set_tag(v___x_3328_, 1);
v___x_3331_ = v___x_3328_;
goto v_reusejp_3330_;
}
else
{
lean_object* v_reuseFailAlloc_3332_; 
v_reuseFailAlloc_3332_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3332_, 0, v_a_3326_);
v___x_3331_ = v_reuseFailAlloc_3332_;
goto v_reusejp_3330_;
}
v_reusejp_3330_:
{
v___y_3259_ = v_a_3313_;
v___y_3260_ = v___x_3316_;
v_a_3261_ = v___x_3331_;
goto v___jp_3258_;
}
}
}
else
{
lean_object* v_a_3334_; 
v_a_3334_ = lean_ctor_get(v___x_3323_, 0);
lean_inc(v_a_3334_);
lean_dec_ref_known(v___x_3323_, 1);
v___y_3279_ = v_a_3313_;
v___y_3280_ = v___x_3316_;
v_a_3281_ = v_a_3334_;
goto v___jp_3278_;
}
}
else
{
lean_object* v_a_3335_; 
lean_dec(v_decl_3196_);
v_a_3335_ = lean_ctor_get(v___x_3318_, 0);
lean_inc(v_a_3335_);
lean_dec_ref_known(v___x_3318_, 1);
v___y_3274_ = v___x_3316_;
v___y_3275_ = v_a_3313_;
v_a_3276_ = v_a_3335_;
goto v___jp_3273_;
}
}
else
{
lean_object* v_a_3336_; 
lean_dec(v_decl_3196_);
v_a_3336_ = lean_ctor_get(v___x_3317_, 0);
lean_inc(v_a_3336_);
lean_dec_ref_known(v___x_3317_, 1);
v___y_3274_ = v___x_3316_;
v___y_3275_ = v_a_3313_;
v_a_3276_ = v_a_3336_;
goto v___jp_3273_;
}
}
else
{
lean_object* v___x_3337_; lean_object* v___x_3338_; 
v___x_3337_ = lean_io_get_num_heartbeats();
lean_inc(v_decl_3196_);
v___x_3338_ = l_Lean_warnIfUsesSorry(v_decl_3196_, v___y_3201_, v___y_3202_);
if (lean_obj_tag(v___x_3338_) == 0)
{
lean_object* v___x_3339_; 
lean_dec_ref_known(v___x_3338_, 1);
lean_inc(v_decl_3196_);
v___x_3339_ = l_Lean_checkTrustEvalAsAxioms(v_decl_3196_, v___y_3201_, v___y_3202_);
if (lean_obj_tag(v___x_3339_) == 0)
{
lean_object* v___x_3340_; lean_object* v_env_3341_; lean_object* v___x_3342_; lean_object* v___x_3343_; lean_object* v___x_3344_; 
lean_dec_ref_known(v___x_3339_, 1);
v___x_3340_ = lean_st_ref_get(v___y_3202_);
v_env_3341_ = lean_ctor_get(v___x_3340_, 0);
lean_inc_ref(v_env_3341_);
lean_dec(v___x_3340_);
v___x_3342_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_3201_);
v___x_3343_ = l___private_Lean_AddDecl_0__Lean_Environment_addDeclAux(v_env_3341_, v___x_3342_, v_decl_3196_, v_cancelTk_x3f_3253_);
lean_dec_ref(v___x_3342_);
v___x_3344_ = l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___redArg(v___x_3343_, v___y_3201_, v___y_3202_);
if (lean_obj_tag(v___x_3344_) == 0)
{
lean_object* v_a_3345_; lean_object* v___x_3346_; lean_object* v_a_3347_; lean_object* v___x_3349_; uint8_t v_isShared_3350_; uint8_t v_isSharedCheck_3354_; 
lean_dec(v_decl_3196_);
v_a_3345_ = lean_ctor_get(v___x_3344_, 0);
lean_inc(v_a_3345_);
lean_dec_ref_known(v___x_3344_, 1);
v___x_3346_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v_a_3345_, v___y_3202_);
v_a_3347_ = lean_ctor_get(v___x_3346_, 0);
v_isSharedCheck_3354_ = !lean_is_exclusive(v___x_3346_);
if (v_isSharedCheck_3354_ == 0)
{
v___x_3349_ = v___x_3346_;
v_isShared_3350_ = v_isSharedCheck_3354_;
goto v_resetjp_3348_;
}
else
{
lean_inc(v_a_3347_);
lean_dec(v___x_3346_);
v___x_3349_ = lean_box(0);
v_isShared_3350_ = v_isSharedCheck_3354_;
goto v_resetjp_3348_;
}
v_resetjp_3348_:
{
lean_object* v___x_3352_; 
if (v_isShared_3350_ == 0)
{
lean_ctor_set_tag(v___x_3349_, 1);
v___x_3352_ = v___x_3349_;
goto v_reusejp_3351_;
}
else
{
lean_object* v_reuseFailAlloc_3353_; 
v_reuseFailAlloc_3353_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3353_, 0, v_a_3347_);
v___x_3352_ = v_reuseFailAlloc_3353_;
goto v_reusejp_3351_;
}
v_reusejp_3351_:
{
v___y_3287_ = v_a_3313_;
v___y_3288_ = v___x_3337_;
v_a_3289_ = v___x_3352_;
goto v___jp_3286_;
}
}
}
else
{
lean_object* v_a_3355_; 
v_a_3355_ = lean_ctor_get(v___x_3344_, 0);
lean_inc(v_a_3355_);
lean_dec_ref_known(v___x_3344_, 1);
v___y_3304_ = v_a_3313_;
v___y_3305_ = v___x_3337_;
v_a_3306_ = v_a_3355_;
goto v___jp_3303_;
}
}
else
{
lean_object* v_a_3356_; 
lean_dec(v_decl_3196_);
v_a_3356_ = lean_ctor_get(v___x_3339_, 0);
lean_inc(v_a_3356_);
lean_dec_ref_known(v___x_3339_, 1);
v___y_3299_ = v_a_3313_;
v___y_3300_ = v___x_3337_;
v_a_3301_ = v_a_3356_;
goto v___jp_3298_;
}
}
else
{
lean_object* v_a_3357_; 
lean_dec(v_decl_3196_);
v_a_3357_ = lean_ctor_get(v___x_3338_, 0);
lean_inc(v_a_3357_);
lean_dec_ref_known(v___x_3338_, 1);
v___y_3299_ = v_a_3313_;
v___y_3300_ = v___x_3337_;
v_a_3301_ = v_a_3357_;
goto v___jp_3298_;
}
}
}
}
v___jp_3204_:
{
uint8_t v___x_3207_; 
v___x_3207_ = l_Lean_Exception_isInterrupt(v_a_3206_);
if (v___x_3207_ == 0)
{
uint8_t v___x_3208_; 
lean_inc_ref(v_a_3206_);
v___x_3208_ = l_Lean_Exception_isRuntime(v_a_3206_);
if (v___x_3208_ == 0)
{
lean_object* v___x_3209_; 
lean_dec_ref(v___y_3205_);
v___x_3209_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom(v_decl_3196_, v___y_3201_, v___y_3202_);
if (lean_obj_tag(v___x_3209_) == 0)
{
lean_object* v___x_3211_; uint8_t v_isShared_3212_; uint8_t v_isSharedCheck_3216_; 
v_isSharedCheck_3216_ = !lean_is_exclusive(v___x_3209_);
if (v_isSharedCheck_3216_ == 0)
{
lean_object* v_unused_3217_; 
v_unused_3217_ = lean_ctor_get(v___x_3209_, 0);
lean_dec(v_unused_3217_);
v___x_3211_ = v___x_3209_;
v_isShared_3212_ = v_isSharedCheck_3216_;
goto v_resetjp_3210_;
}
else
{
lean_dec(v___x_3209_);
v___x_3211_ = lean_box(0);
v_isShared_3212_ = v_isSharedCheck_3216_;
goto v_resetjp_3210_;
}
v_resetjp_3210_:
{
lean_object* v___x_3214_; 
if (v_isShared_3212_ == 0)
{
lean_ctor_set_tag(v___x_3211_, 1);
lean_ctor_set(v___x_3211_, 0, v_a_3206_);
v___x_3214_ = v___x_3211_;
goto v_reusejp_3213_;
}
else
{
lean_object* v_reuseFailAlloc_3215_; 
v_reuseFailAlloc_3215_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3215_, 0, v_a_3206_);
v___x_3214_ = v_reuseFailAlloc_3215_;
goto v_reusejp_3213_;
}
v_reusejp_3213_:
{
return v___x_3214_;
}
}
}
else
{
lean_dec_ref(v_a_3206_);
return v___x_3209_;
}
}
else
{
lean_dec_ref(v_a_3206_);
lean_dec(v_decl_3196_);
return v___y_3205_;
}
}
else
{
lean_dec_ref(v_a_3206_);
lean_dec(v_decl_3196_);
return v___y_3205_;
}
}
v___jp_3218_:
{
uint8_t v___x_3221_; 
v___x_3221_ = l_Lean_Exception_isInterrupt(v_a_3220_);
if (v___x_3221_ == 0)
{
uint8_t v___x_3222_; 
lean_inc_ref(v_a_3220_);
v___x_3222_ = l_Lean_Exception_isRuntime(v_a_3220_);
if (v___x_3222_ == 0)
{
lean_object* v___x_3223_; 
lean_dec_ref(v___y_3219_);
v___x_3223_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom(v_decl_3196_, v___y_3201_, v___y_3202_);
if (lean_obj_tag(v___x_3223_) == 0)
{
lean_object* v___x_3225_; uint8_t v_isShared_3226_; uint8_t v_isSharedCheck_3230_; 
v_isSharedCheck_3230_ = !lean_is_exclusive(v___x_3223_);
if (v_isSharedCheck_3230_ == 0)
{
lean_object* v_unused_3231_; 
v_unused_3231_ = lean_ctor_get(v___x_3223_, 0);
lean_dec(v_unused_3231_);
v___x_3225_ = v___x_3223_;
v_isShared_3226_ = v_isSharedCheck_3230_;
goto v_resetjp_3224_;
}
else
{
lean_dec(v___x_3223_);
v___x_3225_ = lean_box(0);
v_isShared_3226_ = v_isSharedCheck_3230_;
goto v_resetjp_3224_;
}
v_resetjp_3224_:
{
lean_object* v___x_3228_; 
if (v_isShared_3226_ == 0)
{
lean_ctor_set_tag(v___x_3225_, 1);
lean_ctor_set(v___x_3225_, 0, v_a_3220_);
v___x_3228_ = v___x_3225_;
goto v_reusejp_3227_;
}
else
{
lean_object* v_reuseFailAlloc_3229_; 
v_reuseFailAlloc_3229_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3229_, 0, v_a_3220_);
v___x_3228_ = v_reuseFailAlloc_3229_;
goto v_reusejp_3227_;
}
v_reusejp_3227_:
{
return v___x_3228_;
}
}
}
else
{
lean_dec_ref(v_a_3220_);
return v___x_3223_;
}
}
else
{
lean_dec_ref(v_a_3220_);
lean_dec(v_decl_3196_);
return v___y_3219_;
}
}
else
{
lean_dec_ref(v_a_3220_);
lean_dec(v_decl_3196_);
return v___y_3219_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___boxed(lean_object* v_decl_3377_, lean_object* v___x_3378_, lean_object* v___x_3379_, lean_object* v___x_3380_, lean_object* v___f_3381_, lean_object* v___y_3382_, lean_object* v___y_3383_, lean_object* v___y_3384_){
_start:
{
uint8_t v___x_8092__boxed_3385_; lean_object* v_res_3386_; 
v___x_8092__boxed_3385_ = lean_unbox(v___x_3379_);
v_res_3386_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1(v_decl_3377_, v___x_3378_, v___x_8092__boxed_3385_, v___x_3380_, v___f_3381_, v___y_3382_, v___y_3383_);
lean_dec(v___y_3383_);
lean_dec_ref(v___y_3382_);
return v_res_3386_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(lean_object* v_decl_3391_, lean_object* v_a_3392_, lean_object* v_a_3393_){
_start:
{
lean_object* v___f_3395_; lean_object* v___x_3396_; lean_object* v___x_3397_; lean_object* v___x_3398_; uint8_t v___x_3399_; lean_object* v___x_3400_; lean_object* v___x_3401_; lean_object* v___f_3402_; lean_object* v___x_3403_; lean_object* v___x_3404_; 
lean_inc(v_decl_3391_);
v___f_3395_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__0___boxed), 5, 1);
lean_closure_set(v___f_3395_, 0, v_decl_3391_);
v___x_3396_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_3392_);
v___x_3397_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___closed__0));
v___x_3398_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___closed__2));
v___x_3399_ = 1;
v___x_3400_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___closed__0));
v___x_3401_ = lean_box(v___x_3399_);
v___f_3402_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___boxed), 8, 5);
lean_closure_set(v___f_3402_, 0, v_decl_3391_);
lean_closure_set(v___f_3402_, 1, v___x_3398_);
lean_closure_set(v___f_3402_, 2, v___x_3401_);
lean_closure_set(v___f_3402_, 3, v___x_3400_);
lean_closure_set(v___f_3402_, 4, v___f_3395_);
v___x_3403_ = lean_box(0);
v___x_3404_ = l_Lean_profileitM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__3___redArg(v___x_3397_, v___x_3396_, v___f_3402_, v___x_3403_, v_a_3392_, v_a_3393_);
lean_dec_ref(v___x_3396_);
return v___x_3404_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___boxed(lean_object* v_decl_3405_, lean_object* v_a_3406_, lean_object* v_a_3407_, lean_object* v_a_3408_){
_start:
{
lean_object* v_res_3409_; 
v_res_3409_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_3405_, v_a_3406_, v_a_3407_);
lean_dec(v_a_3407_);
lean_dec_ref(v_a_3406_);
return v_res_3409_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__3(lean_object* v_00_u03b1_3410_, lean_object* v_x_3411_, lean_object* v___y_3412_, lean_object* v___y_3413_){
_start:
{
lean_object* v___x_3415_; 
v___x_3415_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__3___redArg(v_x_3411_);
return v___x_3415_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__3___boxed(lean_object* v_00_u03b1_3416_, lean_object* v_x_3417_, lean_object* v___y_3418_, lean_object* v___y_3419_, lean_object* v___y_3420_){
_start:
{
lean_object* v_res_3421_; 
v_res_3421_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__3(v_00_u03b1_3416_, v_x_3417_, v___y_3418_, v___y_3419_);
lean_dec(v___y_3419_);
lean_dec_ref(v___y_3418_);
return v_res_3421_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__0(lean_object* v___y_3422_, lean_object* v_a_3423_, lean_object* v_ref_3424_, lean_object* v_a_x3f_3425_){
_start:
{
lean_object* v___x_3427_; lean_object* v_env_3428_; lean_object* v___x_3429_; 
v___x_3427_ = lean_st_ref_get(v___y_3422_);
v_env_3428_ = lean_ctor_get(v___x_3427_, 0);
lean_inc_ref(v_env_3428_);
lean_dec(v___x_3427_);
v___x_3429_ = l_Lean_Environment_AddConstAsyncResult_commitCheckEnv(v_a_3423_, v_env_3428_);
if (lean_obj_tag(v___x_3429_) == 0)
{
lean_object* v_a_3430_; lean_object* v___x_3432_; uint8_t v_isShared_3433_; uint8_t v_isSharedCheck_3437_; 
lean_dec(v_ref_3424_);
v_a_3430_ = lean_ctor_get(v___x_3429_, 0);
v_isSharedCheck_3437_ = !lean_is_exclusive(v___x_3429_);
if (v_isSharedCheck_3437_ == 0)
{
v___x_3432_ = v___x_3429_;
v_isShared_3433_ = v_isSharedCheck_3437_;
goto v_resetjp_3431_;
}
else
{
lean_inc(v_a_3430_);
lean_dec(v___x_3429_);
v___x_3432_ = lean_box(0);
v_isShared_3433_ = v_isSharedCheck_3437_;
goto v_resetjp_3431_;
}
v_resetjp_3431_:
{
lean_object* v___x_3435_; 
if (v_isShared_3433_ == 0)
{
v___x_3435_ = v___x_3432_;
goto v_reusejp_3434_;
}
else
{
lean_object* v_reuseFailAlloc_3436_; 
v_reuseFailAlloc_3436_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3436_, 0, v_a_3430_);
v___x_3435_ = v_reuseFailAlloc_3436_;
goto v_reusejp_3434_;
}
v_reusejp_3434_:
{
return v___x_3435_;
}
}
}
else
{
lean_object* v_a_3438_; lean_object* v___x_3440_; uint8_t v_isShared_3441_; uint8_t v_isSharedCheck_3449_; 
v_a_3438_ = lean_ctor_get(v___x_3429_, 0);
v_isSharedCheck_3449_ = !lean_is_exclusive(v___x_3429_);
if (v_isSharedCheck_3449_ == 0)
{
v___x_3440_ = v___x_3429_;
v_isShared_3441_ = v_isSharedCheck_3449_;
goto v_resetjp_3439_;
}
else
{
lean_inc(v_a_3438_);
lean_dec(v___x_3429_);
v___x_3440_ = lean_box(0);
v_isShared_3441_ = v_isSharedCheck_3449_;
goto v_resetjp_3439_;
}
v_resetjp_3439_:
{
lean_object* v___x_3442_; lean_object* v___x_3443_; lean_object* v___x_3444_; lean_object* v___x_3445_; lean_object* v___x_3447_; 
v___x_3442_ = lean_io_error_to_string(v_a_3438_);
v___x_3443_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3443_, 0, v___x_3442_);
v___x_3444_ = l_Lean_MessageData_ofFormat(v___x_3443_);
v___x_3445_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3445_, 0, v_ref_3424_);
lean_ctor_set(v___x_3445_, 1, v___x_3444_);
if (v_isShared_3441_ == 0)
{
lean_ctor_set(v___x_3440_, 0, v___x_3445_);
v___x_3447_ = v___x_3440_;
goto v_reusejp_3446_;
}
else
{
lean_object* v_reuseFailAlloc_3448_; 
v_reuseFailAlloc_3448_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3448_, 0, v___x_3445_);
v___x_3447_ = v_reuseFailAlloc_3448_;
goto v_reusejp_3446_;
}
v_reusejp_3446_:
{
return v___x_3447_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__0___boxed(lean_object* v___y_3450_, lean_object* v_a_3451_, lean_object* v_ref_3452_, lean_object* v_a_x3f_3453_, lean_object* v___y_3454_){
_start:
{
lean_object* v_res_3455_; 
v_res_3455_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__0(v___y_3450_, v_a_3451_, v_ref_3452_, v_a_x3f_3453_);
lean_dec(v_a_x3f_3453_);
lean_dec(v___y_3450_);
return v_res_3455_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__1(lean_object* v___y_3456_, lean_object* v___y_3457_, lean_object* v_a_3458_, lean_object* v_a_x3f_3459_){
_start:
{
lean_object* v___x_3461_; lean_object* v_env_3462_; lean_object* v_ref_3463_; lean_object* v___x_3464_; 
v___x_3461_ = lean_st_ref_get(v___y_3456_);
v_env_3462_ = lean_ctor_get(v___x_3461_, 0);
lean_inc_ref(v_env_3462_);
lean_dec(v___x_3461_);
v_ref_3463_ = lean_ctor_get(v___y_3457_, 2);
v___x_3464_ = l_Lean_Environment_AddConstAsyncResult_commitCheckEnv(v_a_3458_, v_env_3462_);
if (lean_obj_tag(v___x_3464_) == 0)
{
lean_object* v_a_3465_; lean_object* v___x_3467_; uint8_t v_isShared_3468_; uint8_t v_isSharedCheck_3472_; 
v_a_3465_ = lean_ctor_get(v___x_3464_, 0);
v_isSharedCheck_3472_ = !lean_is_exclusive(v___x_3464_);
if (v_isSharedCheck_3472_ == 0)
{
v___x_3467_ = v___x_3464_;
v_isShared_3468_ = v_isSharedCheck_3472_;
goto v_resetjp_3466_;
}
else
{
lean_inc(v_a_3465_);
lean_dec(v___x_3464_);
v___x_3467_ = lean_box(0);
v_isShared_3468_ = v_isSharedCheck_3472_;
goto v_resetjp_3466_;
}
v_resetjp_3466_:
{
lean_object* v___x_3470_; 
if (v_isShared_3468_ == 0)
{
v___x_3470_ = v___x_3467_;
goto v_reusejp_3469_;
}
else
{
lean_object* v_reuseFailAlloc_3471_; 
v_reuseFailAlloc_3471_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3471_, 0, v_a_3465_);
v___x_3470_ = v_reuseFailAlloc_3471_;
goto v_reusejp_3469_;
}
v_reusejp_3469_:
{
return v___x_3470_;
}
}
}
else
{
lean_object* v_a_3473_; lean_object* v___x_3475_; uint8_t v_isShared_3476_; uint8_t v_isSharedCheck_3484_; 
v_a_3473_ = lean_ctor_get(v___x_3464_, 0);
v_isSharedCheck_3484_ = !lean_is_exclusive(v___x_3464_);
if (v_isSharedCheck_3484_ == 0)
{
v___x_3475_ = v___x_3464_;
v_isShared_3476_ = v_isSharedCheck_3484_;
goto v_resetjp_3474_;
}
else
{
lean_inc(v_a_3473_);
lean_dec(v___x_3464_);
v___x_3475_ = lean_box(0);
v_isShared_3476_ = v_isSharedCheck_3484_;
goto v_resetjp_3474_;
}
v_resetjp_3474_:
{
lean_object* v___x_3477_; lean_object* v___x_3478_; lean_object* v___x_3479_; lean_object* v___x_3480_; lean_object* v___x_3482_; 
v___x_3477_ = lean_io_error_to_string(v_a_3473_);
v___x_3478_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3478_, 0, v___x_3477_);
v___x_3479_ = l_Lean_MessageData_ofFormat(v___x_3478_);
lean_inc(v_ref_3463_);
v___x_3480_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3480_, 0, v_ref_3463_);
lean_ctor_set(v___x_3480_, 1, v___x_3479_);
if (v_isShared_3476_ == 0)
{
lean_ctor_set(v___x_3475_, 0, v___x_3480_);
v___x_3482_ = v___x_3475_;
goto v_reusejp_3481_;
}
else
{
lean_object* v_reuseFailAlloc_3483_; 
v_reuseFailAlloc_3483_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3483_, 0, v___x_3480_);
v___x_3482_ = v_reuseFailAlloc_3483_;
goto v_reusejp_3481_;
}
v_reusejp_3481_:
{
return v___x_3482_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__1___boxed(lean_object* v___y_3485_, lean_object* v___y_3486_, lean_object* v_a_3487_, lean_object* v_a_x3f_3488_, lean_object* v___y_3489_){
_start:
{
lean_object* v_res_3490_; 
v_res_3490_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__1(v___y_3485_, v___y_3486_, v_a_3487_, v_a_x3f_3488_);
lean_dec(v_a_x3f_3488_);
lean_dec_ref(v___y_3486_);
lean_dec(v___y_3485_);
return v_res_3490_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__2(lean_object* v_a_3491_, lean_object* v_asyncEnv_3492_, lean_object* v_decl_3493_, lean_object* v_x_3494_, lean_object* v___y_3495_, lean_object* v___y_3496_){
_start:
{
lean_object* v___x_3498_; lean_object* v_r_3499_; 
v___x_3498_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v_asyncEnv_3492_, v___y_3496_);
lean_dec_ref(v___x_3498_);
v_r_3499_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_3493_, v___y_3495_, v___y_3496_);
if (lean_obj_tag(v_r_3499_) == 0)
{
lean_object* v_a_3500_; lean_object* v___x_3502_; uint8_t v_isShared_3503_; uint8_t v_isSharedCheck_3516_; 
v_a_3500_ = lean_ctor_get(v_r_3499_, 0);
v_isSharedCheck_3516_ = !lean_is_exclusive(v_r_3499_);
if (v_isSharedCheck_3516_ == 0)
{
v___x_3502_ = v_r_3499_;
v_isShared_3503_ = v_isSharedCheck_3516_;
goto v_resetjp_3501_;
}
else
{
lean_inc(v_a_3500_);
lean_dec(v_r_3499_);
v___x_3502_ = lean_box(0);
v_isShared_3503_ = v_isSharedCheck_3516_;
goto v_resetjp_3501_;
}
v_resetjp_3501_:
{
lean_object* v___x_3505_; 
lean_inc(v_a_3500_);
if (v_isShared_3503_ == 0)
{
lean_ctor_set_tag(v___x_3502_, 1);
v___x_3505_ = v___x_3502_;
goto v_reusejp_3504_;
}
else
{
lean_object* v_reuseFailAlloc_3515_; 
v_reuseFailAlloc_3515_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3515_, 0, v_a_3500_);
v___x_3505_ = v_reuseFailAlloc_3515_;
goto v_reusejp_3504_;
}
v_reusejp_3504_:
{
lean_object* v___x_3506_; 
v___x_3506_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__1(v___y_3496_, v___y_3495_, v_a_3491_, v___x_3505_);
lean_dec_ref(v___x_3505_);
if (lean_obj_tag(v___x_3506_) == 0)
{
lean_object* v___x_3508_; uint8_t v_isShared_3509_; uint8_t v_isSharedCheck_3513_; 
v_isSharedCheck_3513_ = !lean_is_exclusive(v___x_3506_);
if (v_isSharedCheck_3513_ == 0)
{
lean_object* v_unused_3514_; 
v_unused_3514_ = lean_ctor_get(v___x_3506_, 0);
lean_dec(v_unused_3514_);
v___x_3508_ = v___x_3506_;
v_isShared_3509_ = v_isSharedCheck_3513_;
goto v_resetjp_3507_;
}
else
{
lean_dec(v___x_3506_);
v___x_3508_ = lean_box(0);
v_isShared_3509_ = v_isSharedCheck_3513_;
goto v_resetjp_3507_;
}
v_resetjp_3507_:
{
lean_object* v___x_3511_; 
if (v_isShared_3509_ == 0)
{
lean_ctor_set(v___x_3508_, 0, v_a_3500_);
v___x_3511_ = v___x_3508_;
goto v_reusejp_3510_;
}
else
{
lean_object* v_reuseFailAlloc_3512_; 
v_reuseFailAlloc_3512_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3512_, 0, v_a_3500_);
v___x_3511_ = v_reuseFailAlloc_3512_;
goto v_reusejp_3510_;
}
v_reusejp_3510_:
{
return v___x_3511_;
}
}
}
else
{
lean_dec(v_a_3500_);
return v___x_3506_;
}
}
}
}
else
{
lean_object* v_a_3517_; lean_object* v___x_3518_; lean_object* v___x_3519_; 
v_a_3517_ = lean_ctor_get(v_r_3499_, 0);
lean_inc(v_a_3517_);
lean_dec_ref_known(v_r_3499_, 1);
v___x_3518_ = lean_box(0);
v___x_3519_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__1(v___y_3496_, v___y_3495_, v_a_3491_, v___x_3518_);
if (lean_obj_tag(v___x_3519_) == 0)
{
lean_object* v___x_3521_; uint8_t v_isShared_3522_; uint8_t v_isSharedCheck_3526_; 
v_isSharedCheck_3526_ = !lean_is_exclusive(v___x_3519_);
if (v_isSharedCheck_3526_ == 0)
{
lean_object* v_unused_3527_; 
v_unused_3527_ = lean_ctor_get(v___x_3519_, 0);
lean_dec(v_unused_3527_);
v___x_3521_ = v___x_3519_;
v_isShared_3522_ = v_isSharedCheck_3526_;
goto v_resetjp_3520_;
}
else
{
lean_dec(v___x_3519_);
v___x_3521_ = lean_box(0);
v_isShared_3522_ = v_isSharedCheck_3526_;
goto v_resetjp_3520_;
}
v_resetjp_3520_:
{
lean_object* v___x_3524_; 
if (v_isShared_3522_ == 0)
{
lean_ctor_set_tag(v___x_3521_, 1);
lean_ctor_set(v___x_3521_, 0, v_a_3517_);
v___x_3524_ = v___x_3521_;
goto v_reusejp_3523_;
}
else
{
lean_object* v_reuseFailAlloc_3525_; 
v_reuseFailAlloc_3525_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3525_, 0, v_a_3517_);
v___x_3524_ = v_reuseFailAlloc_3525_;
goto v_reusejp_3523_;
}
v_reusejp_3523_:
{
return v___x_3524_;
}
}
}
else
{
lean_dec(v_a_3517_);
return v___x_3519_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__2___boxed(lean_object* v_a_3528_, lean_object* v_asyncEnv_3529_, lean_object* v_decl_3530_, lean_object* v_x_3531_, lean_object* v___y_3532_, lean_object* v___y_3533_, lean_object* v___y_3534_){
_start:
{
lean_object* v_res_3535_; 
v_res_3535_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__2(v_a_3528_, v_asyncEnv_3529_, v_decl_3530_, v_x_3531_, v___y_3532_, v___y_3533_);
lean_dec(v___y_3533_);
lean_dec_ref(v___y_3532_);
lean_dec_ref(v_x_3531_);
return v_res_3535_;
}
}
static lean_object* _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__3___closed__1(void){
_start:
{
lean_object* v___x_3537_; lean_object* v___x_3538_; 
v___x_3537_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__3___closed__0));
v___x_3538_ = l_Lean_stringToMessageData(v___x_3537_);
return v___x_3538_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__3(lean_object* v_decl_3539_, lean_object* v_x_3540_, lean_object* v___y_3541_, lean_object* v___y_3542_){
_start:
{
lean_object* v___x_3544_; lean_object* v___x_3545_; lean_object* v___x_3546_; lean_object* v___x_3547_; lean_object* v___x_3548_; lean_object* v___x_3549_; lean_object* v___x_3550_; 
v___x_3544_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__3___closed__1, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__3___closed__1_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__3___closed__1);
v___x_3545_ = l_Lean_Declaration_getNames(v_decl_3539_);
v___x_3546_ = lean_box(0);
v___x_3547_ = l_List_mapTR_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__0(v___x_3545_, v___x_3546_);
v___x_3548_ = l_Lean_MessageData_ofList(v___x_3547_);
v___x_3549_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3549_, 0, v___x_3544_);
lean_ctor_set(v___x_3549_, 1, v___x_3548_);
v___x_3550_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3550_, 0, v___x_3549_);
return v___x_3550_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__3___boxed(lean_object* v_decl_3551_, lean_object* v_x_3552_, lean_object* v___y_3553_, lean_object* v___y_3554_, lean_object* v___y_3555_){
_start:
{
lean_object* v_res_3556_; 
v_res_3556_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__3(v_decl_3551_, v_x_3552_, v___y_3553_, v___y_3554_);
lean_dec(v___y_3554_);
lean_dec_ref(v___y_3553_);
lean_dec_ref(v_x_3552_);
return v_res_3556_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(lean_object* v_cls_3559_, lean_object* v_msg_3560_, lean_object* v___y_3561_, lean_object* v___y_3562_){
_start:
{
lean_object* v_ref_3564_; lean_object* v___x_3565_; lean_object* v_a_3566_; lean_object* v___x_3568_; uint8_t v_isShared_3569_; uint8_t v_isSharedCheck_3611_; 
v_ref_3564_ = lean_ctor_get(v___y_3561_, 2);
v___x_3565_ = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15(v_msg_3560_, v___y_3561_, v___y_3562_);
v_a_3566_ = lean_ctor_get(v___x_3565_, 0);
v_isSharedCheck_3611_ = !lean_is_exclusive(v___x_3565_);
if (v_isSharedCheck_3611_ == 0)
{
v___x_3568_ = v___x_3565_;
v_isShared_3569_ = v_isSharedCheck_3611_;
goto v_resetjp_3567_;
}
else
{
lean_inc(v_a_3566_);
lean_dec(v___x_3565_);
v___x_3568_ = lean_box(0);
v_isShared_3569_ = v_isSharedCheck_3611_;
goto v_resetjp_3567_;
}
v_resetjp_3567_:
{
lean_object* v___x_3570_; lean_object* v_traceState_3571_; lean_object* v_env_3572_; lean_object* v_nextMacroScope_3573_; lean_object* v_ngen_3574_; lean_object* v_auxDeclNGen_3575_; lean_object* v_cache_3576_; lean_object* v_recordedDeps_3577_; lean_object* v_messages_3578_; lean_object* v_infoState_3579_; lean_object* v_snapshotTasks_3580_; lean_object* v___x_3582_; uint8_t v_isShared_3583_; uint8_t v_isSharedCheck_3610_; 
v___x_3570_ = lean_st_ref_take(v___y_3562_);
v_traceState_3571_ = lean_ctor_get(v___x_3570_, 4);
v_env_3572_ = lean_ctor_get(v___x_3570_, 0);
v_nextMacroScope_3573_ = lean_ctor_get(v___x_3570_, 1);
v_ngen_3574_ = lean_ctor_get(v___x_3570_, 2);
v_auxDeclNGen_3575_ = lean_ctor_get(v___x_3570_, 3);
v_cache_3576_ = lean_ctor_get(v___x_3570_, 5);
v_recordedDeps_3577_ = lean_ctor_get(v___x_3570_, 6);
v_messages_3578_ = lean_ctor_get(v___x_3570_, 7);
v_infoState_3579_ = lean_ctor_get(v___x_3570_, 8);
v_snapshotTasks_3580_ = lean_ctor_get(v___x_3570_, 9);
v_isSharedCheck_3610_ = !lean_is_exclusive(v___x_3570_);
if (v_isSharedCheck_3610_ == 0)
{
v___x_3582_ = v___x_3570_;
v_isShared_3583_ = v_isSharedCheck_3610_;
goto v_resetjp_3581_;
}
else
{
lean_inc(v_snapshotTasks_3580_);
lean_inc(v_infoState_3579_);
lean_inc(v_messages_3578_);
lean_inc(v_recordedDeps_3577_);
lean_inc(v_cache_3576_);
lean_inc(v_traceState_3571_);
lean_inc(v_auxDeclNGen_3575_);
lean_inc(v_ngen_3574_);
lean_inc(v_nextMacroScope_3573_);
lean_inc(v_env_3572_);
lean_dec(v___x_3570_);
v___x_3582_ = lean_box(0);
v_isShared_3583_ = v_isSharedCheck_3610_;
goto v_resetjp_3581_;
}
v_resetjp_3581_:
{
uint64_t v_tid_3584_; lean_object* v_traces_3585_; lean_object* v___x_3587_; uint8_t v_isShared_3588_; uint8_t v_isSharedCheck_3609_; 
v_tid_3584_ = lean_ctor_get_uint64(v_traceState_3571_, sizeof(void*)*1);
v_traces_3585_ = lean_ctor_get(v_traceState_3571_, 0);
v_isSharedCheck_3609_ = !lean_is_exclusive(v_traceState_3571_);
if (v_isSharedCheck_3609_ == 0)
{
v___x_3587_ = v_traceState_3571_;
v_isShared_3588_ = v_isSharedCheck_3609_;
goto v_resetjp_3586_;
}
else
{
lean_inc(v_traces_3585_);
lean_dec(v_traceState_3571_);
v___x_3587_ = lean_box(0);
v_isShared_3588_ = v_isSharedCheck_3609_;
goto v_resetjp_3586_;
}
v_resetjp_3586_:
{
lean_object* v___x_3589_; lean_object* v___x_3590_; double v___x_3591_; uint8_t v___x_3592_; lean_object* v___x_3593_; lean_object* v___x_3594_; lean_object* v___x_3595_; lean_object* v___x_3596_; lean_object* v___x_3597_; lean_object* v___x_3598_; lean_object* v___x_3600_; 
v___x_3589_ = lean_box(0);
v___x_3590_ = lean_box(0);
v___x_3591_ = lean_float_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__0, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__0);
v___x_3592_ = 0;
v___x_3593_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___closed__0));
v___x_3594_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_3594_, 0, v_cls_3559_);
lean_ctor_set(v___x_3594_, 1, v___x_3590_);
lean_ctor_set(v___x_3594_, 2, v___x_3593_);
lean_ctor_set_float(v___x_3594_, sizeof(void*)*3, v___x_3591_);
lean_ctor_set_float(v___x_3594_, sizeof(void*)*3 + 8, v___x_3591_);
lean_ctor_set_uint8(v___x_3594_, sizeof(void*)*3 + 16, v___x_3592_);
v___x_3595_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0___closed__0));
v___x_3596_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v___x_3596_, 0, v___x_3594_);
lean_ctor_set(v___x_3596_, 1, v_a_3566_);
lean_ctor_set(v___x_3596_, 2, v___x_3595_);
lean_inc(v_ref_3564_);
v___x_3597_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3597_, 0, v_ref_3564_);
lean_ctor_set(v___x_3597_, 1, v___x_3596_);
v___x_3598_ = l_Lean_PersistentArray_push___redArg(v_traces_3585_, v___x_3597_);
if (v_isShared_3588_ == 0)
{
lean_ctor_set(v___x_3587_, 0, v___x_3598_);
v___x_3600_ = v___x_3587_;
goto v_reusejp_3599_;
}
else
{
lean_object* v_reuseFailAlloc_3608_; 
v_reuseFailAlloc_3608_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_3608_, 0, v___x_3598_);
lean_ctor_set_uint64(v_reuseFailAlloc_3608_, sizeof(void*)*1, v_tid_3584_);
v___x_3600_ = v_reuseFailAlloc_3608_;
goto v_reusejp_3599_;
}
v_reusejp_3599_:
{
lean_object* v___x_3602_; 
if (v_isShared_3583_ == 0)
{
lean_ctor_set(v___x_3582_, 4, v___x_3600_);
v___x_3602_ = v___x_3582_;
goto v_reusejp_3601_;
}
else
{
lean_object* v_reuseFailAlloc_3607_; 
v_reuseFailAlloc_3607_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3607_, 0, v_env_3572_);
lean_ctor_set(v_reuseFailAlloc_3607_, 1, v_nextMacroScope_3573_);
lean_ctor_set(v_reuseFailAlloc_3607_, 2, v_ngen_3574_);
lean_ctor_set(v_reuseFailAlloc_3607_, 3, v_auxDeclNGen_3575_);
lean_ctor_set(v_reuseFailAlloc_3607_, 4, v___x_3600_);
lean_ctor_set(v_reuseFailAlloc_3607_, 5, v_cache_3576_);
lean_ctor_set(v_reuseFailAlloc_3607_, 6, v_recordedDeps_3577_);
lean_ctor_set(v_reuseFailAlloc_3607_, 7, v_messages_3578_);
lean_ctor_set(v_reuseFailAlloc_3607_, 8, v_infoState_3579_);
lean_ctor_set(v_reuseFailAlloc_3607_, 9, v_snapshotTasks_3580_);
v___x_3602_ = v_reuseFailAlloc_3607_;
goto v_reusejp_3601_;
}
v_reusejp_3601_:
{
lean_object* v___x_3603_; lean_object* v___x_3605_; 
v___x_3603_ = lean_st_ref_put(v___y_3562_, v___x_3602_);
if (v_isShared_3569_ == 0)
{
lean_ctor_set(v___x_3568_, 0, v___x_3589_);
v___x_3605_ = v___x_3568_;
goto v_reusejp_3604_;
}
else
{
lean_object* v_reuseFailAlloc_3606_; 
v_reuseFailAlloc_3606_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3606_, 0, v___x_3589_);
v___x_3605_ = v_reuseFailAlloc_3606_;
goto v_reusejp_3604_;
}
v_reusejp_3604_:
{
return v___x_3605_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0___boxed(lean_object* v_cls_3612_, lean_object* v_msg_3613_, lean_object* v___y_3614_, lean_object* v___y_3615_, lean_object* v___y_3616_){
_start:
{
lean_object* v_res_3617_; 
v_res_3617_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_3612_, v_msg_3613_, v___y_3614_, v___y_3615_);
lean_dec(v___y_3615_);
lean_dec_ref(v___y_3614_);
return v_res_3617_;
}
}
static lean_object* _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4___closed__1(void){
_start:
{
lean_object* v___x_3619_; lean_object* v___x_3620_; 
v___x_3619_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4___closed__0));
v___x_3620_ = l_Lean_stringToMessageData(v___x_3619_);
return v___x_3620_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4(lean_object* v_decl_3621_, lean_object* v_cls_3622_, lean_object* v_x_3623_, lean_object* v___y_3624_, lean_object* v___y_3625_){
_start:
{
lean_object* v_toCold_3627_; lean_object* v_options_3628_; uint8_t v_hasTrace_3629_; 
v_toCold_3627_ = lean_ctor_get(v___y_3624_, 0);
v_options_3628_ = lean_ctor_get(v_toCold_3627_, 2);
v_hasTrace_3629_ = lean_ctor_get_uint8(v_options_3628_, sizeof(void*)*1);
if (v_hasTrace_3629_ == 0)
{
lean_object* v___x_3630_; 
lean_dec(v_cls_3622_);
v___x_3630_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_3621_, v___y_3624_, v___y_3625_);
return v___x_3630_;
}
else
{
lean_object* v_inheritedTraceOptions_3631_; lean_object* v___x_3632_; lean_object* v___x_3633_; uint8_t v___x_3634_; 
v_inheritedTraceOptions_3631_ = lean_ctor_get(v_toCold_3627_, 11);
v___x_3632_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0));
lean_inc(v_cls_3622_);
v___x_3633_ = l_Lean_Name_append(v___x_3632_, v_cls_3622_);
v___x_3634_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3631_, v_options_3628_, v___x_3633_);
lean_dec(v___x_3633_);
if (v___x_3634_ == 0)
{
lean_object* v___x_3635_; 
lean_dec(v_cls_3622_);
v___x_3635_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_3621_, v___y_3624_, v___y_3625_);
return v___x_3635_;
}
else
{
lean_object* v___x_3636_; lean_object* v___x_3637_; 
v___x_3636_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4___closed__1, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4___closed__1_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4___closed__1);
v___x_3637_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_3622_, v___x_3636_, v___y_3624_, v___y_3625_);
if (lean_obj_tag(v___x_3637_) == 0)
{
lean_object* v___x_3638_; 
lean_dec_ref_known(v___x_3637_, 1);
v___x_3638_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_3621_, v___y_3624_, v___y_3625_);
return v___x_3638_;
}
else
{
lean_dec(v_decl_3621_);
return v___x_3637_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4___boxed(lean_object* v_decl_3639_, lean_object* v_cls_3640_, lean_object* v_x_3641_, lean_object* v___y_3642_, lean_object* v___y_3643_, lean_object* v___y_3644_){
_start:
{
lean_object* v_res_3645_; 
v_res_3645_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4(v_decl_3639_, v_cls_3640_, v_x_3641_, v___y_3642_, v___y_3643_);
lean_dec(v___y_3643_);
lean_dec_ref(v___y_3642_);
lean_dec(v_x_3641_);
return v_res_3645_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3___redArg(lean_object* v_opt_3646_, lean_object* v___y_3647_){
_start:
{
lean_object* v___x_3649_; uint8_t v___x_3650_; lean_object* v___x_3651_; lean_object* v___x_3652_; 
v___x_3649_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_3647_);
v___x_3650_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v___x_3649_, v_opt_3646_);
lean_dec_ref(v___x_3649_);
v___x_3651_ = lean_box(v___x_3650_);
v___x_3652_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3652_, 0, v___x_3651_);
return v___x_3652_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3___redArg___boxed(lean_object* v_opt_3653_, lean_object* v___y_3654_, lean_object* v___y_3655_){
_start:
{
lean_object* v_res_3656_; 
v_res_3656_ = l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3___redArg(v_opt_3653_, v___y_3654_);
lean_dec_ref(v___y_3654_);
lean_dec_ref(v_opt_3653_);
return v_res_3656_;
}
}
LEAN_EXPORT uint8_t l_List_all___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__2(lean_object* v_x_3657_){
_start:
{
if (lean_obj_tag(v_x_3657_) == 0)
{
uint8_t v___x_3658_; 
v___x_3658_ = 1;
return v___x_3658_;
}
else
{
lean_object* v_head_3659_; lean_object* v_tail_3660_; uint8_t v___x_3661_; 
v_head_3659_ = lean_ctor_get(v_x_3657_, 0);
v_tail_3660_ = lean_ctor_get(v_x_3657_, 1);
v___x_3661_ = l_Lean_isPrivateName(v_head_3659_);
if (v___x_3661_ == 0)
{
return v___x_3661_;
}
else
{
v_x_3657_ = v_tail_3660_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_all___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__2___boxed(lean_object* v_x_3663_){
_start:
{
uint8_t v_res_3664_; lean_object* v_r_3665_; 
v_res_3664_ = l_List_all___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__2(v_x_3663_);
lean_dec(v_x_3663_);
v_r_3665_ = lean_box(v_res_3664_);
return v_r_3665_;
}
}
static lean_object* _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3(void){
_start:
{
lean_object* v___x_3671_; lean_object* v___x_3672_; 
v___x_3671_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__2));
v___x_3672_ = l_Lean_stringToMessageData(v___x_3671_);
return v___x_3672_;
}
}
static lean_object* _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5(void){
_start:
{
lean_object* v___x_3674_; lean_object* v___x_3675_; 
v___x_3674_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__4));
v___x_3675_ = l_Lean_stringToMessageData(v___x_3674_);
return v___x_3675_;
}
}
static lean_object* _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7(void){
_start:
{
lean_object* v___x_3677_; lean_object* v___x_3678_; 
v___x_3677_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__6));
v___x_3678_ = l_Lean_stringToMessageData(v___x_3677_);
return v___x_3678_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9(lean_object* v_decl_3679_, uint8_t v_hasTrace_3680_, uint8_t v___x_3681_, lean_object* v_cls_3682_, lean_object* v___x_3683_, lean_object* v___x_3684_, lean_object* v_____x_3685_, lean_object* v_exportedInfo_x3f_3686_, lean_object* v___y_3687_, lean_object* v___y_3688_){
_start:
{
lean_object* v___y_3691_; lean_object* v___y_3692_; lean_object* v_a_3693_; lean_object* v___y_3704_; lean_object* v___y_3705_; lean_object* v___y_3706_; lean_object* v___y_3707_; lean_object* v___y_3708_; lean_object* v___y_3709_; lean_object* v___y_3710_; lean_object* v___y_3711_; lean_object* v___y_3712_; lean_object* v___y_3713_; lean_object* v___y_3714_; lean_object* v_snd_3785_; lean_object* v_fst_3786_; lean_object* v___x_3788_; uint8_t v_isShared_3789_; uint8_t v_isSharedCheck_3917_; 
v_snd_3785_ = lean_ctor_get(v_____x_3685_, 1);
v_fst_3786_ = lean_ctor_get(v_____x_3685_, 0);
v_isSharedCheck_3917_ = !lean_is_exclusive(v_____x_3685_);
if (v_isSharedCheck_3917_ == 0)
{
v___x_3788_ = v_____x_3685_;
v_isShared_3789_ = v_isSharedCheck_3917_;
goto v_resetjp_3787_;
}
else
{
lean_inc(v_snd_3785_);
lean_inc(v_fst_3786_);
lean_dec(v_____x_3685_);
v___x_3788_ = lean_box(0);
v_isShared_3789_ = v_isSharedCheck_3917_;
goto v_resetjp_3787_;
}
v___jp_3690_:
{
lean_object* v___x_3694_; lean_object* v___x_3696_; uint8_t v_isShared_3697_; uint8_t v_isSharedCheck_3701_; 
v___x_3694_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_3691_, v___y_3692_);
v_isSharedCheck_3701_ = !lean_is_exclusive(v___x_3694_);
if (v_isSharedCheck_3701_ == 0)
{
lean_object* v_unused_3702_; 
v_unused_3702_ = lean_ctor_get(v___x_3694_, 0);
lean_dec(v_unused_3702_);
v___x_3696_ = v___x_3694_;
v_isShared_3697_ = v_isSharedCheck_3701_;
goto v_resetjp_3695_;
}
else
{
lean_dec(v___x_3694_);
v___x_3696_ = lean_box(0);
v_isShared_3697_ = v_isSharedCheck_3701_;
goto v_resetjp_3695_;
}
v_resetjp_3695_:
{
lean_object* v___x_3699_; 
if (v_isShared_3697_ == 0)
{
lean_ctor_set_tag(v___x_3696_, 1);
lean_ctor_set(v___x_3696_, 0, v_a_3693_);
v___x_3699_ = v___x_3696_;
goto v_reusejp_3698_;
}
else
{
lean_object* v_reuseFailAlloc_3700_; 
v_reuseFailAlloc_3700_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3700_, 0, v_a_3693_);
v___x_3699_ = v_reuseFailAlloc_3700_;
goto v_reusejp_3698_;
}
v_reusejp_3698_:
{
return v___x_3699_;
}
}
}
v___jp_3703_:
{
lean_object* v___x_3715_; 
lean_inc_ref(v___y_3704_);
v___x_3715_ = l_Lean_Environment_AddConstAsyncResult_commitConst(v___y_3705_, v___y_3704_, v___y_3713_, v___y_3714_);
if (lean_obj_tag(v___x_3715_) == 0)
{
lean_object* v___x_3716_; lean_object* v___x_3718_; uint8_t v_isShared_3719_; uint8_t v_isSharedCheck_3771_; 
lean_dec_ref_known(v___x_3715_, 1);
lean_dec(v___y_3709_);
lean_inc_ref(v___y_3710_);
v___x_3716_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_3710_, v___y_3712_);
v_isSharedCheck_3771_ = !lean_is_exclusive(v___x_3716_);
if (v_isSharedCheck_3771_ == 0)
{
lean_object* v_unused_3772_; 
v_unused_3772_ = lean_ctor_get(v___x_3716_, 0);
lean_dec(v_unused_3772_);
v___x_3718_ = v___x_3716_;
v_isShared_3719_ = v_isSharedCheck_3771_;
goto v_resetjp_3717_;
}
else
{
lean_dec(v___x_3716_);
v___x_3718_ = lean_box(0);
v_isShared_3719_ = v_isSharedCheck_3771_;
goto v_resetjp_3717_;
}
v_resetjp_3717_:
{
lean_object* v___x_3720_; lean_object* v___x_3721_; uint8_t v___x_3722_; 
v___x_3720_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_3708_);
v___x_3721_ = l_Lean_Elab_async;
v___x_3722_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v___x_3720_, v___x_3721_);
lean_dec_ref(v___x_3720_);
if (v___x_3722_ == 0)
{
lean_object* v___x_3723_; lean_object* v_r_3724_; 
lean_del_object(v___x_3718_);
lean_dec_ref(v___y_3707_);
lean_dec_ref(v___y_3706_);
v___x_3723_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_3704_, v___y_3712_);
lean_dec_ref(v___x_3723_);
v_r_3724_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_3679_, v___y_3708_, v___y_3712_);
if (lean_obj_tag(v_r_3724_) == 0)
{
lean_object* v_a_3725_; lean_object* v___x_3727_; uint8_t v_isShared_3728_; uint8_t v_isSharedCheck_3743_; 
v_a_3725_ = lean_ctor_get(v_r_3724_, 0);
v_isSharedCheck_3743_ = !lean_is_exclusive(v_r_3724_);
if (v_isSharedCheck_3743_ == 0)
{
v___x_3727_ = v_r_3724_;
v_isShared_3728_ = v_isSharedCheck_3743_;
goto v_resetjp_3726_;
}
else
{
lean_inc(v_a_3725_);
lean_dec(v_r_3724_);
v___x_3727_ = lean_box(0);
v_isShared_3728_ = v_isSharedCheck_3743_;
goto v_resetjp_3726_;
}
v_resetjp_3726_:
{
lean_object* v___x_3730_; 
lean_inc(v_a_3725_);
if (v_isShared_3728_ == 0)
{
lean_ctor_set_tag(v___x_3727_, 1);
v___x_3730_ = v___x_3727_;
goto v_reusejp_3729_;
}
else
{
lean_object* v_reuseFailAlloc_3742_; 
v_reuseFailAlloc_3742_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3742_, 0, v_a_3725_);
v___x_3730_ = v_reuseFailAlloc_3742_;
goto v_reusejp_3729_;
}
v_reusejp_3729_:
{
lean_object* v___x_3731_; 
v___x_3731_ = lean_apply_2(v___y_3711_, v___x_3730_, lean_box(0));
if (lean_obj_tag(v___x_3731_) == 0)
{
lean_object* v___x_3732_; lean_object* v___x_3734_; uint8_t v_isShared_3735_; uint8_t v_isSharedCheck_3739_; 
lean_dec_ref_known(v___x_3731_, 1);
v___x_3732_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_3710_, v___y_3712_);
v_isSharedCheck_3739_ = !lean_is_exclusive(v___x_3732_);
if (v_isSharedCheck_3739_ == 0)
{
lean_object* v_unused_3740_; 
v_unused_3740_ = lean_ctor_get(v___x_3732_, 0);
lean_dec(v_unused_3740_);
v___x_3734_ = v___x_3732_;
v_isShared_3735_ = v_isSharedCheck_3739_;
goto v_resetjp_3733_;
}
else
{
lean_dec(v___x_3732_);
v___x_3734_ = lean_box(0);
v_isShared_3735_ = v_isSharedCheck_3739_;
goto v_resetjp_3733_;
}
v_resetjp_3733_:
{
lean_object* v___x_3737_; 
if (v_isShared_3735_ == 0)
{
lean_ctor_set(v___x_3734_, 0, v_a_3725_);
v___x_3737_ = v___x_3734_;
goto v_reusejp_3736_;
}
else
{
lean_object* v_reuseFailAlloc_3738_; 
v_reuseFailAlloc_3738_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3738_, 0, v_a_3725_);
v___x_3737_ = v_reuseFailAlloc_3738_;
goto v_reusejp_3736_;
}
v_reusejp_3736_:
{
return v___x_3737_;
}
}
}
else
{
lean_object* v_a_3741_; 
lean_dec(v_a_3725_);
v_a_3741_ = lean_ctor_get(v___x_3731_, 0);
lean_inc(v_a_3741_);
lean_dec_ref_known(v___x_3731_, 1);
v___y_3691_ = v___y_3710_;
v___y_3692_ = v___y_3712_;
v_a_3693_ = v_a_3741_;
goto v___jp_3690_;
}
}
}
}
else
{
lean_object* v_a_3744_; lean_object* v___x_3745_; lean_object* v___x_3746_; 
v_a_3744_ = lean_ctor_get(v_r_3724_, 0);
lean_inc(v_a_3744_);
lean_dec_ref_known(v_r_3724_, 1);
v___x_3745_ = lean_box(0);
v___x_3746_ = lean_apply_2(v___y_3711_, v___x_3745_, lean_box(0));
if (lean_obj_tag(v___x_3746_) == 0)
{
lean_dec_ref_known(v___x_3746_, 1);
v___y_3691_ = v___y_3710_;
v___y_3692_ = v___y_3712_;
v_a_3693_ = v_a_3744_;
goto v___jp_3690_;
}
else
{
lean_object* v_a_3747_; 
lean_dec(v_a_3744_);
v_a_3747_ = lean_ctor_get(v___x_3746_, 0);
lean_inc(v_a_3747_);
lean_dec_ref_known(v___x_3746_, 1);
v___y_3691_ = v___y_3710_;
v___y_3692_ = v___y_3712_;
v_a_3693_ = v_a_3747_;
goto v___jp_3690_;
}
}
}
else
{
lean_object* v___x_3748_; lean_object* v___x_3750_; 
lean_dec_ref(v___y_3711_);
lean_dec_ref(v___y_3710_);
lean_dec_ref(v___y_3704_);
lean_dec(v_decl_3679_);
v___x_3748_ = l_IO_CancelToken_new();
if (v_isShared_3719_ == 0)
{
lean_ctor_set_tag(v___x_3718_, 1);
lean_ctor_set(v___x_3718_, 0, v___x_3748_);
v___x_3750_ = v___x_3718_;
goto v_reusejp_3749_;
}
else
{
lean_object* v_reuseFailAlloc_3770_; 
v_reuseFailAlloc_3770_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3770_, 0, v___x_3748_);
v___x_3750_ = v_reuseFailAlloc_3770_;
goto v_reusejp_3749_;
}
v_reusejp_3749_:
{
lean_object* v___x_3751_; lean_object* v___x_3752_; lean_object* v___x_3753_; lean_object* v___x_3754_; 
v___x_3751_ = lean_unsigned_to_nat(0u);
v___x_3752_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__1));
v___x_3753_ = l_Lean_Name_toString(v___x_3752_, v_hasTrace_3680_);
lean_inc_ref(v___x_3750_);
v___x_3754_ = l_Lean_Core_wrapAsyncAsSnapshot___redArg(v___y_3706_, v___x_3750_, v___x_3753_, v___y_3708_, v___y_3712_);
if (lean_obj_tag(v___x_3754_) == 0)
{
lean_object* v_a_3755_; lean_object* v_checked_3756_; lean_object* v___x_3757_; lean_object* v___x_3758_; lean_object* v___x_3759_; lean_object* v___x_3760_; lean_object* v___x_3761_; 
v_a_3755_ = lean_ctor_get(v___x_3754_, 0);
lean_inc(v_a_3755_);
lean_dec_ref_known(v___x_3754_, 1);
v_checked_3756_ = lean_ctor_get(v___y_3707_, 2);
lean_inc_ref(v_checked_3756_);
lean_dec_ref(v___y_3707_);
v___x_3757_ = lean_io_map_task(v_a_3755_, v_checked_3756_, v___x_3751_, v___x_3681_);
v___x_3758_ = lean_box(0);
v___x_3759_ = lean_box(2);
v___x_3760_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3760_, 0, v___x_3758_);
lean_ctor_set(v___x_3760_, 1, v___x_3759_);
lean_ctor_set(v___x_3760_, 2, v___x_3750_);
lean_ctor_set(v___x_3760_, 3, v___x_3757_);
v___x_3761_ = l_Lean_Core_logSnapshotTask___redArg(v___x_3760_, v___y_3712_);
return v___x_3761_;
}
else
{
lean_object* v_a_3762_; lean_object* v___x_3764_; uint8_t v_isShared_3765_; uint8_t v_isSharedCheck_3769_; 
lean_dec_ref(v___x_3750_);
lean_dec_ref(v___y_3707_);
v_a_3762_ = lean_ctor_get(v___x_3754_, 0);
v_isSharedCheck_3769_ = !lean_is_exclusive(v___x_3754_);
if (v_isSharedCheck_3769_ == 0)
{
v___x_3764_ = v___x_3754_;
v_isShared_3765_ = v_isSharedCheck_3769_;
goto v_resetjp_3763_;
}
else
{
lean_inc(v_a_3762_);
lean_dec(v___x_3754_);
v___x_3764_ = lean_box(0);
v_isShared_3765_ = v_isSharedCheck_3769_;
goto v_resetjp_3763_;
}
v_resetjp_3763_:
{
lean_object* v___x_3767_; 
if (v_isShared_3765_ == 0)
{
v___x_3767_ = v___x_3764_;
goto v_reusejp_3766_;
}
else
{
lean_object* v_reuseFailAlloc_3768_; 
v_reuseFailAlloc_3768_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3768_, 0, v_a_3762_);
v___x_3767_ = v_reuseFailAlloc_3768_;
goto v_reusejp_3766_;
}
v_reusejp_3766_:
{
return v___x_3767_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_3773_; lean_object* v___x_3775_; uint8_t v_isShared_3776_; uint8_t v_isSharedCheck_3784_; 
lean_dec_ref(v___y_3711_);
lean_dec_ref(v___y_3710_);
lean_dec_ref(v___y_3707_);
lean_dec_ref(v___y_3706_);
lean_dec_ref(v___y_3704_);
lean_dec(v_decl_3679_);
v_a_3773_ = lean_ctor_get(v___x_3715_, 0);
v_isSharedCheck_3784_ = !lean_is_exclusive(v___x_3715_);
if (v_isSharedCheck_3784_ == 0)
{
v___x_3775_ = v___x_3715_;
v_isShared_3776_ = v_isSharedCheck_3784_;
goto v_resetjp_3774_;
}
else
{
lean_inc(v_a_3773_);
lean_dec(v___x_3715_);
v___x_3775_ = lean_box(0);
v_isShared_3776_ = v_isSharedCheck_3784_;
goto v_resetjp_3774_;
}
v_resetjp_3774_:
{
lean_object* v___x_3777_; lean_object* v___x_3778_; lean_object* v___x_3779_; lean_object* v___x_3780_; lean_object* v___x_3782_; 
v___x_3777_ = lean_io_error_to_string(v_a_3773_);
v___x_3778_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3778_, 0, v___x_3777_);
v___x_3779_ = l_Lean_MessageData_ofFormat(v___x_3778_);
v___x_3780_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3780_, 0, v___y_3709_);
lean_ctor_set(v___x_3780_, 1, v___x_3779_);
if (v_isShared_3776_ == 0)
{
lean_ctor_set(v___x_3775_, 0, v___x_3780_);
v___x_3782_ = v___x_3775_;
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
v_resetjp_3787_:
{
lean_object* v_fst_3790_; lean_object* v_snd_3791_; lean_object* v___x_3793_; uint8_t v_isShared_3794_; uint8_t v_isSharedCheck_3916_; 
v_fst_3790_ = lean_ctor_get(v_snd_3785_, 0);
v_snd_3791_ = lean_ctor_get(v_snd_3785_, 1);
v_isSharedCheck_3916_ = !lean_is_exclusive(v_snd_3785_);
if (v_isSharedCheck_3916_ == 0)
{
v___x_3793_ = v_snd_3785_;
v_isShared_3794_ = v_isSharedCheck_3916_;
goto v_resetjp_3792_;
}
else
{
lean_inc(v_snd_3791_);
lean_inc(v_fst_3790_);
lean_dec(v_snd_3785_);
v___x_3793_ = lean_box(0);
v_isShared_3794_ = v_isSharedCheck_3916_;
goto v_resetjp_3792_;
}
v_resetjp_3792_:
{
lean_object* v___y_3796_; lean_object* v___y_3797_; lean_object* v___y_3798_; lean_object* v___y_3799_; lean_object* v___y_3800_; lean_object* v_exportedInfo_x3f_3825_; lean_object* v___y_3826_; lean_object* v___y_3827_; lean_object* v___y_3837_; lean_object* v___y_3838_; lean_object* v___y_3841_; lean_object* v___y_3842_; lean_object* v___y_3845_; lean_object* v___y_3846_; lean_object* v___x_3906_; lean_object* v_env_3907_; uint8_t v___x_3908_; 
v___x_3906_ = lean_st_ref_get(v___y_3688_);
v_env_3907_ = lean_ctor_get(v___x_3906_, 0);
lean_inc_ref(v_env_3907_);
lean_dec(v___x_3906_);
v___x_3908_ = l_Lean_Environment_containsOnBranch(v_env_3907_, v_fst_3786_);
lean_dec_ref(v_env_3907_);
if (v___x_3908_ == 0)
{
lean_del_object(v___x_3788_);
v___y_3845_ = v___y_3687_;
v___y_3846_ = v___y_3688_;
goto v___jp_3844_;
}
else
{
lean_object* v___x_3909_; lean_object* v_env_3910_; lean_object* v___x_3911_; lean_object* v___x_3913_; 
lean_del_object(v___x_3793_);
lean_dec(v_snd_3791_);
lean_dec(v_fst_3790_);
lean_dec(v_exportedInfo_x3f_3686_);
lean_dec(v___x_3684_);
lean_dec_ref(v___x_3683_);
lean_dec(v_cls_3682_);
lean_dec(v_decl_3679_);
v___x_3909_ = lean_st_ref_get(v___y_3688_);
v_env_3910_ = lean_ctor_get(v___x_3909_, 0);
lean_inc_ref(v_env_3910_);
lean_dec(v___x_3909_);
v___x_3911_ = lean_elab_environment_to_kernel_env(v_env_3910_);
lean_dec_ref(v_env_3910_);
if (v_isShared_3789_ == 0)
{
lean_ctor_set_tag(v___x_3788_, 1);
lean_ctor_set(v___x_3788_, 1, v_fst_3786_);
lean_ctor_set(v___x_3788_, 0, v___x_3911_);
v___x_3913_ = v___x_3788_;
goto v_reusejp_3912_;
}
else
{
lean_object* v_reuseFailAlloc_3915_; 
v_reuseFailAlloc_3915_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3915_, 0, v___x_3911_);
lean_ctor_set(v_reuseFailAlloc_3915_, 1, v_fst_3786_);
v___x_3913_ = v_reuseFailAlloc_3915_;
goto v_reusejp_3912_;
}
v_reusejp_3912_:
{
lean_object* v___x_3914_; 
v___x_3914_ = l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0___redArg(v___x_3913_, v___y_3687_, v___y_3688_);
return v___x_3914_;
}
}
v___jp_3795_:
{
lean_object* v_ref_3801_; uint8_t v___x_3802_; lean_object* v___x_3803_; 
v_ref_3801_ = lean_ctor_get(v___y_3797_, 2);
v___x_3802_ = lean_unbox(v_snd_3791_);
lean_dec(v_snd_3791_);
lean_inc_ref(v___y_3799_);
v___x_3803_ = l_Lean_Environment_addConstAsync(v___y_3799_, v_fst_3786_, v___x_3802_, v___y_3800_, v___x_3681_, v_hasTrace_3680_);
if (lean_obj_tag(v___x_3803_) == 0)
{
lean_object* v_a_3804_; lean_object* v_mainEnv_3805_; lean_object* v_asyncEnv_3806_; lean_object* v___f_3807_; lean_object* v___f_3808_; lean_object* v___x_3809_; 
lean_del_object(v___x_3793_);
v_a_3804_ = lean_ctor_get(v___x_3803_, 0);
lean_inc_n(v_a_3804_, 3);
lean_dec_ref_known(v___x_3803_, 1);
v_mainEnv_3805_ = lean_ctor_get(v_a_3804_, 0);
lean_inc_ref(v_mainEnv_3805_);
v_asyncEnv_3806_ = lean_ctor_get(v_a_3804_, 1);
lean_inc_ref_n(v_asyncEnv_3806_, 2);
lean_inc(v_ref_3801_);
lean_inc(v___y_3798_);
v___f_3807_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__0___boxed), 5, 3);
lean_closure_set(v___f_3807_, 0, v___y_3798_);
lean_closure_set(v___f_3807_, 1, v_a_3804_);
lean_closure_set(v___f_3807_, 2, v_ref_3801_);
lean_inc(v_decl_3679_);
v___f_3808_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__2___boxed), 7, 3);
lean_closure_set(v___f_3808_, 0, v_a_3804_);
lean_closure_set(v___f_3808_, 1, v_asyncEnv_3806_);
lean_closure_set(v___f_3808_, 2, v_decl_3679_);
v___x_3809_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3809_, 0, v_fst_3790_);
if (lean_obj_tag(v___y_3796_) == 0)
{
lean_inc_ref(v___x_3809_);
lean_inc(v_ref_3801_);
v___y_3704_ = v_asyncEnv_3806_;
v___y_3705_ = v_a_3804_;
v___y_3706_ = v___f_3808_;
v___y_3707_ = v___y_3799_;
v___y_3708_ = v___y_3797_;
v___y_3709_ = v_ref_3801_;
v___y_3710_ = v_mainEnv_3805_;
v___y_3711_ = v___f_3807_;
v___y_3712_ = v___y_3798_;
v___y_3713_ = v___x_3809_;
v___y_3714_ = v___x_3809_;
goto v___jp_3703_;
}
else
{
lean_inc(v_ref_3801_);
v___y_3704_ = v_asyncEnv_3806_;
v___y_3705_ = v_a_3804_;
v___y_3706_ = v___f_3808_;
v___y_3707_ = v___y_3799_;
v___y_3708_ = v___y_3797_;
v___y_3709_ = v_ref_3801_;
v___y_3710_ = v_mainEnv_3805_;
v___y_3711_ = v___f_3807_;
v___y_3712_ = v___y_3798_;
v___y_3713_ = v___x_3809_;
v___y_3714_ = v___y_3796_;
goto v___jp_3703_;
}
}
else
{
lean_object* v_a_3810_; lean_object* v___x_3812_; uint8_t v_isShared_3813_; uint8_t v_isSharedCheck_3823_; 
lean_dec_ref(v___y_3799_);
lean_dec(v___y_3796_);
lean_dec(v_fst_3790_);
lean_dec(v_decl_3679_);
v_a_3810_ = lean_ctor_get(v___x_3803_, 0);
v_isSharedCheck_3823_ = !lean_is_exclusive(v___x_3803_);
if (v_isSharedCheck_3823_ == 0)
{
v___x_3812_ = v___x_3803_;
v_isShared_3813_ = v_isSharedCheck_3823_;
goto v_resetjp_3811_;
}
else
{
lean_inc(v_a_3810_);
lean_dec(v___x_3803_);
v___x_3812_ = lean_box(0);
v_isShared_3813_ = v_isSharedCheck_3823_;
goto v_resetjp_3811_;
}
v_resetjp_3811_:
{
lean_object* v___x_3814_; lean_object* v___x_3815_; lean_object* v___x_3816_; lean_object* v___x_3818_; 
v___x_3814_ = lean_io_error_to_string(v_a_3810_);
v___x_3815_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3815_, 0, v___x_3814_);
v___x_3816_ = l_Lean_MessageData_ofFormat(v___x_3815_);
lean_inc(v_ref_3801_);
if (v_isShared_3794_ == 0)
{
lean_ctor_set(v___x_3793_, 1, v___x_3816_);
lean_ctor_set(v___x_3793_, 0, v_ref_3801_);
v___x_3818_ = v___x_3793_;
goto v_reusejp_3817_;
}
else
{
lean_object* v_reuseFailAlloc_3822_; 
v_reuseFailAlloc_3822_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3822_, 0, v_ref_3801_);
lean_ctor_set(v_reuseFailAlloc_3822_, 1, v___x_3816_);
v___x_3818_ = v_reuseFailAlloc_3822_;
goto v_reusejp_3817_;
}
v_reusejp_3817_:
{
lean_object* v___x_3820_; 
if (v_isShared_3813_ == 0)
{
lean_ctor_set(v___x_3812_, 0, v___x_3818_);
v___x_3820_ = v___x_3812_;
goto v_reusejp_3819_;
}
else
{
lean_object* v_reuseFailAlloc_3821_; 
v_reuseFailAlloc_3821_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3821_, 0, v___x_3818_);
v___x_3820_ = v_reuseFailAlloc_3821_;
goto v_reusejp_3819_;
}
v_reusejp_3819_:
{
return v___x_3820_;
}
}
}
}
}
v___jp_3824_:
{
lean_object* v___x_3828_; 
v___x_3828_ = lean_st_ref_get(v___y_3827_);
if (lean_obj_tag(v_exportedInfo_x3f_3825_) == 0)
{
lean_object* v_env_3829_; lean_object* v___x_3830_; 
v_env_3829_ = lean_ctor_get(v___x_3828_, 0);
lean_inc_ref(v_env_3829_);
lean_dec(v___x_3828_);
v___x_3830_ = lean_box(0);
v___y_3796_ = v_exportedInfo_x3f_3825_;
v___y_3797_ = v___y_3826_;
v___y_3798_ = v___y_3827_;
v___y_3799_ = v_env_3829_;
v___y_3800_ = v___x_3830_;
goto v___jp_3795_;
}
else
{
lean_object* v_env_3831_; lean_object* v_val_3832_; uint8_t v___x_3833_; lean_object* v___x_3834_; lean_object* v___x_3835_; 
v_env_3831_ = lean_ctor_get(v___x_3828_, 0);
lean_inc_ref(v_env_3831_);
lean_dec(v___x_3828_);
v_val_3832_ = lean_ctor_get(v_exportedInfo_x3f_3825_, 0);
v___x_3833_ = l_Lean_ConstantKind_ofConstantInfo(v_val_3832_);
v___x_3834_ = lean_box(v___x_3833_);
v___x_3835_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3835_, 0, v___x_3834_);
v___y_3796_ = v_exportedInfo_x3f_3825_;
v___y_3797_ = v___y_3826_;
v___y_3798_ = v___y_3827_;
v___y_3799_ = v_env_3831_;
v___y_3800_ = v___x_3835_;
goto v___jp_3795_;
}
}
v___jp_3836_:
{
lean_object* v___x_3839_; 
lean_inc(v_fst_3790_);
v___x_3839_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3839_, 0, v_fst_3790_);
v_exportedInfo_x3f_3825_ = v___x_3839_;
v___y_3826_ = v___y_3837_;
v___y_3827_ = v___y_3838_;
goto v___jp_3824_;
}
v___jp_3840_:
{
lean_object* v___x_3843_; 
lean_inc(v_fst_3790_);
v___x_3843_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3843_, 0, v_fst_3790_);
v_exportedInfo_x3f_3825_ = v___x_3843_;
v___y_3826_ = v___y_3841_;
v___y_3827_ = v___y_3842_;
goto v___jp_3824_;
}
v___jp_3844_:
{
lean_object* v___x_3847_; uint8_t v___x_3848_; 
lean_inc(v_decl_3679_);
v___x_3847_ = l_Lean_Declaration_getTopLevelNames(v_decl_3679_);
v___x_3848_ = l_List_all___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__2(v___x_3847_);
lean_dec(v___x_3847_);
if (v___x_3848_ == 0)
{
lean_dec(v___x_3684_);
if (lean_obj_tag(v_exportedInfo_x3f_3686_) == 0)
{
lean_object* v_toCold_3849_; lean_object* v_options_3850_; uint8_t v_hasTrace_3851_; 
lean_dec_ref(v___x_3683_);
v_toCold_3849_ = lean_ctor_get(v___y_3845_, 0);
v_options_3850_ = lean_ctor_get(v_toCold_3849_, 2);
v_hasTrace_3851_ = lean_ctor_get_uint8(v_options_3850_, sizeof(void*)*1);
if (v_hasTrace_3851_ == 0)
{
lean_dec(v_cls_3682_);
v___y_3837_ = v___y_3845_;
v___y_3838_ = v___y_3846_;
goto v___jp_3836_;
}
else
{
lean_object* v_inheritedTraceOptions_3852_; lean_object* v___x_3853_; lean_object* v___x_3854_; uint8_t v___x_3855_; 
v_inheritedTraceOptions_3852_ = lean_ctor_get(v_toCold_3849_, 11);
v___x_3853_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0));
lean_inc(v_cls_3682_);
v___x_3854_ = l_Lean_Name_append(v___x_3853_, v_cls_3682_);
v___x_3855_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3852_, v_options_3850_, v___x_3854_);
lean_dec(v___x_3854_);
if (v___x_3855_ == 0)
{
lean_dec(v_cls_3682_);
v___y_3837_ = v___y_3845_;
v___y_3838_ = v___y_3846_;
goto v___jp_3836_;
}
else
{
lean_object* v___x_3856_; lean_object* v___x_3857_; 
v___x_3856_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3);
v___x_3857_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_3682_, v___x_3856_, v___y_3845_, v___y_3846_);
if (lean_obj_tag(v___x_3857_) == 0)
{
lean_dec_ref_known(v___x_3857_, 1);
v___y_3837_ = v___y_3845_;
v___y_3838_ = v___y_3846_;
goto v___jp_3836_;
}
else
{
lean_del_object(v___x_3793_);
lean_dec(v_snd_3791_);
lean_dec(v_fst_3790_);
lean_dec(v_fst_3786_);
lean_dec(v_decl_3679_);
return v___x_3857_;
}
}
}
}
else
{
lean_object* v___x_3858_; lean_object* v_env_3859_; lean_object* v___x_3860_; lean_object* v___x_3861_; uint8_t v___x_3862_; lean_object* v___x_3863_; 
lean_dec(v_cls_3682_);
v___x_3858_ = lean_st_ref_get(v___y_3846_);
v_env_3859_ = lean_ctor_get(v___x_3858_, 0);
lean_inc_ref(v_env_3859_);
lean_dec(v___x_3858_);
v___x_3860_ = l___private_Lean_OriginalConstKind_0__Lean_privateConstKindsExt;
v___x_3861_ = lean_box(1);
v___x_3862_ = 0;
lean_inc(v_fst_3786_);
v___x_3863_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v___x_3860_, v_env_3859_, v_fst_3786_, v___x_3861_, v___x_3862_);
lean_dec_ref(v_env_3859_);
if (lean_obj_tag(v___x_3863_) == 0)
{
lean_object* v___x_3864_; lean_object* v_env_3865_; lean_object* v_nextMacroScope_3866_; lean_object* v_ngen_3867_; lean_object* v_auxDeclNGen_3868_; lean_object* v_traceState_3869_; lean_object* v_recordedDeps_3870_; lean_object* v_messages_3871_; lean_object* v_infoState_3872_; lean_object* v_snapshotTasks_3873_; lean_object* v___x_3875_; uint8_t v_isShared_3876_; uint8_t v_isSharedCheck_3882_; 
v___x_3864_ = lean_st_ref_take(v___y_3846_);
v_env_3865_ = lean_ctor_get(v___x_3864_, 0);
v_nextMacroScope_3866_ = lean_ctor_get(v___x_3864_, 1);
v_ngen_3867_ = lean_ctor_get(v___x_3864_, 2);
v_auxDeclNGen_3868_ = lean_ctor_get(v___x_3864_, 3);
v_traceState_3869_ = lean_ctor_get(v___x_3864_, 4);
v_recordedDeps_3870_ = lean_ctor_get(v___x_3864_, 6);
v_messages_3871_ = lean_ctor_get(v___x_3864_, 7);
v_infoState_3872_ = lean_ctor_get(v___x_3864_, 8);
v_snapshotTasks_3873_ = lean_ctor_get(v___x_3864_, 9);
v_isSharedCheck_3882_ = !lean_is_exclusive(v___x_3864_);
if (v_isSharedCheck_3882_ == 0)
{
lean_object* v_unused_3883_; 
v_unused_3883_ = lean_ctor_get(v___x_3864_, 5);
lean_dec(v_unused_3883_);
v___x_3875_ = v___x_3864_;
v_isShared_3876_ = v_isSharedCheck_3882_;
goto v_resetjp_3874_;
}
else
{
lean_inc(v_snapshotTasks_3873_);
lean_inc(v_infoState_3872_);
lean_inc(v_messages_3871_);
lean_inc(v_recordedDeps_3870_);
lean_inc(v_traceState_3869_);
lean_inc(v_auxDeclNGen_3868_);
lean_inc(v_ngen_3867_);
lean_inc(v_nextMacroScope_3866_);
lean_inc(v_env_3865_);
lean_dec(v___x_3864_);
v___x_3875_ = lean_box(0);
v_isShared_3876_ = v_isSharedCheck_3882_;
goto v_resetjp_3874_;
}
v_resetjp_3874_:
{
lean_object* v___x_3877_; lean_object* v___x_3879_; 
lean_inc(v_snd_3791_);
lean_inc(v_fst_3786_);
v___x_3877_ = l_Lean_MapDeclarationExtension_insert___redArg(v___x_3860_, v_env_3865_, v_fst_3786_, v_snd_3791_, v___x_3848_);
if (v_isShared_3876_ == 0)
{
lean_ctor_set(v___x_3875_, 5, v___x_3683_);
lean_ctor_set(v___x_3875_, 0, v___x_3877_);
v___x_3879_ = v___x_3875_;
goto v_reusejp_3878_;
}
else
{
lean_object* v_reuseFailAlloc_3881_; 
v_reuseFailAlloc_3881_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3881_, 0, v___x_3877_);
lean_ctor_set(v_reuseFailAlloc_3881_, 1, v_nextMacroScope_3866_);
lean_ctor_set(v_reuseFailAlloc_3881_, 2, v_ngen_3867_);
lean_ctor_set(v_reuseFailAlloc_3881_, 3, v_auxDeclNGen_3868_);
lean_ctor_set(v_reuseFailAlloc_3881_, 4, v_traceState_3869_);
lean_ctor_set(v_reuseFailAlloc_3881_, 5, v___x_3683_);
lean_ctor_set(v_reuseFailAlloc_3881_, 6, v_recordedDeps_3870_);
lean_ctor_set(v_reuseFailAlloc_3881_, 7, v_messages_3871_);
lean_ctor_set(v_reuseFailAlloc_3881_, 8, v_infoState_3872_);
lean_ctor_set(v_reuseFailAlloc_3881_, 9, v_snapshotTasks_3873_);
v___x_3879_ = v_reuseFailAlloc_3881_;
goto v_reusejp_3878_;
}
v_reusejp_3878_:
{
lean_object* v___x_3880_; 
v___x_3880_ = lean_st_ref_put(v___y_3846_, v___x_3879_);
v_exportedInfo_x3f_3825_ = v_exportedInfo_x3f_3686_;
v___y_3826_ = v___y_3845_;
v___y_3827_ = v___y_3846_;
goto v___jp_3824_;
}
}
}
else
{
lean_dec_ref_known(v___x_3863_, 1);
lean_dec_ref(v___x_3683_);
v_exportedInfo_x3f_3825_ = v_exportedInfo_x3f_3686_;
v___y_3826_ = v___y_3845_;
v___y_3827_ = v___y_3846_;
goto v___jp_3824_;
}
}
}
else
{
lean_object* v___x_3884_; lean_object* v___x_3885_; lean_object* v_a_3886_; uint8_t v___x_3887_; 
lean_dec(v_exportedInfo_x3f_3686_);
lean_dec_ref(v___x_3683_);
v___x_3884_ = l_Lean_ResolveName_backward_privateInPublic;
v___x_3885_ = l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3___redArg(v___x_3884_, v___y_3845_);
v_a_3886_ = lean_ctor_get(v___x_3885_, 0);
lean_inc(v_a_3886_);
lean_dec_ref(v___x_3885_);
v___x_3887_ = lean_unbox(v_a_3886_);
lean_dec(v_a_3886_);
if (v___x_3887_ == 0)
{
lean_object* v_toCold_3888_; lean_object* v_options_3889_; uint8_t v_hasTrace_3890_; 
v_toCold_3888_ = lean_ctor_get(v___y_3845_, 0);
v_options_3889_ = lean_ctor_get(v_toCold_3888_, 2);
v_hasTrace_3890_ = lean_ctor_get_uint8(v_options_3889_, sizeof(void*)*1);
if (v_hasTrace_3890_ == 0)
{
lean_dec(v_cls_3682_);
v_exportedInfo_x3f_3825_ = v___x_3684_;
v___y_3826_ = v___y_3845_;
v___y_3827_ = v___y_3846_;
goto v___jp_3824_;
}
else
{
lean_object* v_inheritedTraceOptions_3891_; lean_object* v___x_3892_; lean_object* v___x_3893_; uint8_t v___x_3894_; 
v_inheritedTraceOptions_3891_ = lean_ctor_get(v_toCold_3888_, 11);
v___x_3892_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0));
lean_inc(v_cls_3682_);
v___x_3893_ = l_Lean_Name_append(v___x_3892_, v_cls_3682_);
v___x_3894_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3891_, v_options_3889_, v___x_3893_);
lean_dec(v___x_3893_);
if (v___x_3894_ == 0)
{
lean_dec(v_cls_3682_);
v_exportedInfo_x3f_3825_ = v___x_3684_;
v___y_3826_ = v___y_3845_;
v___y_3827_ = v___y_3846_;
goto v___jp_3824_;
}
else
{
lean_object* v___x_3895_; lean_object* v___x_3896_; 
v___x_3895_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5);
v___x_3896_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_3682_, v___x_3895_, v___y_3845_, v___y_3846_);
if (lean_obj_tag(v___x_3896_) == 0)
{
lean_dec_ref_known(v___x_3896_, 1);
v_exportedInfo_x3f_3825_ = v___x_3684_;
v___y_3826_ = v___y_3845_;
v___y_3827_ = v___y_3846_;
goto v___jp_3824_;
}
else
{
lean_del_object(v___x_3793_);
lean_dec(v_snd_3791_);
lean_dec(v_fst_3790_);
lean_dec(v_fst_3786_);
lean_dec(v___x_3684_);
lean_dec(v_decl_3679_);
return v___x_3896_;
}
}
}
}
else
{
lean_object* v_toCold_3897_; lean_object* v_options_3898_; uint8_t v_hasTrace_3899_; 
lean_dec(v___x_3684_);
v_toCold_3897_ = lean_ctor_get(v___y_3845_, 0);
v_options_3898_ = lean_ctor_get(v_toCold_3897_, 2);
v_hasTrace_3899_ = lean_ctor_get_uint8(v_options_3898_, sizeof(void*)*1);
if (v_hasTrace_3899_ == 0)
{
lean_dec(v_cls_3682_);
v___y_3841_ = v___y_3845_;
v___y_3842_ = v___y_3846_;
goto v___jp_3840_;
}
else
{
lean_object* v_inheritedTraceOptions_3900_; lean_object* v___x_3901_; lean_object* v___x_3902_; uint8_t v___x_3903_; 
v_inheritedTraceOptions_3900_ = lean_ctor_get(v_toCold_3897_, 11);
v___x_3901_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0));
lean_inc(v_cls_3682_);
v___x_3902_ = l_Lean_Name_append(v___x_3901_, v_cls_3682_);
v___x_3903_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3900_, v_options_3898_, v___x_3902_);
lean_dec(v___x_3902_);
if (v___x_3903_ == 0)
{
lean_dec(v_cls_3682_);
v___y_3841_ = v___y_3845_;
v___y_3842_ = v___y_3846_;
goto v___jp_3840_;
}
else
{
lean_object* v___x_3904_; lean_object* v___x_3905_; 
v___x_3904_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7);
v___x_3905_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_3682_, v___x_3904_, v___y_3845_, v___y_3846_);
if (lean_obj_tag(v___x_3905_) == 0)
{
lean_dec_ref_known(v___x_3905_, 1);
v___y_3841_ = v___y_3845_;
v___y_3842_ = v___y_3846_;
goto v___jp_3840_;
}
else
{
lean_del_object(v___x_3793_);
lean_dec(v_snd_3791_);
lean_dec(v_fst_3790_);
lean_dec(v_fst_3786_);
lean_dec(v_decl_3679_);
return v___x_3905_;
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
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___boxed(lean_object* v_decl_3918_, lean_object* v_hasTrace_3919_, lean_object* v___x_3920_, lean_object* v_cls_3921_, lean_object* v___x_3922_, lean_object* v___x_3923_, lean_object* v_____x_3924_, lean_object* v_exportedInfo_x3f_3925_, lean_object* v___y_3926_, lean_object* v___y_3927_, lean_object* v___y_3928_){
_start:
{
uint8_t v_hasTrace_boxed_3929_; uint8_t v___x_54786__boxed_3930_; lean_object* v_res_3931_; 
v_hasTrace_boxed_3929_ = lean_unbox(v_hasTrace_3919_);
v___x_54786__boxed_3930_ = lean_unbox(v___x_3920_);
v_res_3931_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9(v_decl_3918_, v_hasTrace_boxed_3929_, v___x_54786__boxed_3930_, v_cls_3921_, v___x_3922_, v___x_3923_, v_____x_3924_, v_exportedInfo_x3f_3925_, v___y_3926_, v___y_3927_);
lean_dec(v___y_3927_);
lean_dec_ref(v___y_3926_);
return v_res_3931_;
}
}
static lean_object* _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1(void){
_start:
{
lean_object* v___x_3933_; lean_object* v___x_3934_; 
v___x_3933_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__0));
v___x_3934_ = l_Lean_stringToMessageData(v___x_3933_);
return v___x_3934_;
}
}
static lean_object* _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3(void){
_start:
{
lean_object* v___x_3936_; lean_object* v___x_3937_; 
v___x_3936_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__2));
v___x_3937_ = l_Lean_stringToMessageData(v___x_3936_);
return v___x_3937_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5(lean_object* v___f_3938_, uint8_t v___x_3939_, uint8_t v_forceExpose_3940_, lean_object* v___x_3941_, lean_object* v_cls_3942_, lean_object* v_defn_3943_, lean_object* v___y_3944_, lean_object* v___y_3945_){
_start:
{
lean_object* v_exportedInfo_x3f_3948_; lean_object* v___y_3949_; lean_object* v___y_3950_; lean_object* v___y_3960_; lean_object* v___y_3961_; lean_object* v___y_3962_; uint8_t v___y_3963_; uint8_t v___y_3968_; lean_object* v___x_3973_; lean_object* v_env_3974_; lean_object* v___x_3975_; 
v___x_3973_ = lean_st_ref_get(v___y_3945_);
v_env_3974_ = lean_ctor_get(v___x_3973_, 0);
lean_inc_ref(v_env_3974_);
lean_dec(v___x_3973_);
v___x_3975_ = lean_st_ref_get(v___y_3945_);
if (v_forceExpose_3940_ == 0)
{
lean_object* v_env_3976_; lean_object* v___x_3977_; uint8_t v_isModule_3978_; 
v_env_3976_ = lean_ctor_get(v___x_3975_, 0);
lean_inc_ref(v_env_3976_);
lean_dec(v___x_3975_);
v___x_3977_ = l_Lean_Environment_header(v_env_3974_);
lean_dec_ref(v_env_3974_);
v_isModule_3978_ = lean_ctor_get_uint8(v___x_3977_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_3977_);
if (v_isModule_3978_ == 0)
{
lean_dec_ref(v_env_3976_);
lean_dec(v_cls_3942_);
v_exportedInfo_x3f_3948_ = v___x_3941_;
v___y_3949_ = v___y_3944_;
v___y_3950_ = v___y_3945_;
goto v___jp_3947_;
}
else
{
uint8_t v_isExporting_3979_; 
v_isExporting_3979_ = lean_ctor_get_uint8(v_env_3976_, sizeof(void*)*13);
lean_dec_ref(v_env_3976_);
if (v_isExporting_3979_ == 0)
{
lean_object* v_toCold_3980_; lean_object* v_options_3981_; uint8_t v_hasTrace_3982_; 
lean_dec(v___x_3941_);
v_toCold_3980_ = lean_ctor_get(v___y_3944_, 0);
v_options_3981_ = lean_ctor_get(v_toCold_3980_, 2);
v_hasTrace_3982_ = lean_ctor_get_uint8(v_options_3981_, sizeof(void*)*1);
if (v_hasTrace_3982_ == 0)
{
lean_dec(v_cls_3942_);
v___y_3968_ = v_isModule_3978_;
goto v___jp_3967_;
}
else
{
lean_object* v_inheritedTraceOptions_3983_; lean_object* v___x_3984_; lean_object* v___x_3985_; uint8_t v___x_3986_; 
v_inheritedTraceOptions_3983_ = lean_ctor_get(v_toCold_3980_, 11);
v___x_3984_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0));
lean_inc(v_cls_3942_);
v___x_3985_ = l_Lean_Name_append(v___x_3984_, v_cls_3942_);
v___x_3986_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3983_, v_options_3981_, v___x_3985_);
lean_dec(v___x_3985_);
if (v___x_3986_ == 0)
{
lean_dec(v_cls_3942_);
v___y_3968_ = v_isModule_3978_;
goto v___jp_3967_;
}
else
{
lean_object* v_toConstantVal_3987_; lean_object* v_name_3988_; lean_object* v___x_3989_; lean_object* v___x_3990_; lean_object* v___x_3991_; lean_object* v___x_3992_; lean_object* v___x_3993_; lean_object* v___x_3994_; 
v_toConstantVal_3987_ = lean_ctor_get(v_defn_3943_, 0);
v_name_3988_ = lean_ctor_get(v_toConstantVal_3987_, 0);
v___x_3989_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1);
lean_inc(v_name_3988_);
v___x_3990_ = l_Lean_MessageData_ofName(v_name_3988_);
v___x_3991_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3991_, 0, v___x_3989_);
lean_ctor_set(v___x_3991_, 1, v___x_3990_);
v___x_3992_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3);
v___x_3993_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3993_, 0, v___x_3991_);
lean_ctor_set(v___x_3993_, 1, v___x_3992_);
v___x_3994_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_3942_, v___x_3993_, v___y_3944_, v___y_3945_);
if (lean_obj_tag(v___x_3994_) == 0)
{
lean_dec_ref_known(v___x_3994_, 1);
v___y_3968_ = v_isModule_3978_;
goto v___jp_3967_;
}
else
{
lean_dec_ref(v_defn_3943_);
lean_dec_ref(v___f_3938_);
return v___x_3994_;
}
}
}
}
else
{
lean_dec(v_cls_3942_);
v_exportedInfo_x3f_3948_ = v___x_3941_;
v___y_3949_ = v___y_3944_;
v___y_3950_ = v___y_3945_;
goto v___jp_3947_;
}
}
}
else
{
lean_dec(v___x_3975_);
lean_dec_ref(v_env_3974_);
lean_dec(v_cls_3942_);
v_exportedInfo_x3f_3948_ = v___x_3941_;
v___y_3949_ = v___y_3944_;
v___y_3950_ = v___y_3945_;
goto v___jp_3947_;
}
v___jp_3947_:
{
lean_object* v_toConstantVal_3951_; lean_object* v_name_3952_; lean_object* v___x_3953_; uint8_t v___x_3954_; lean_object* v___x_3955_; lean_object* v___x_3956_; lean_object* v___x_3957_; lean_object* v___x_3958_; 
v_toConstantVal_3951_ = lean_ctor_get(v_defn_3943_, 0);
v_name_3952_ = lean_ctor_get(v_toConstantVal_3951_, 0);
lean_inc(v_name_3952_);
v___x_3953_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3953_, 0, v_defn_3943_);
v___x_3954_ = 0;
v___x_3955_ = lean_box(v___x_3954_);
v___x_3956_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3956_, 0, v___x_3953_);
lean_ctor_set(v___x_3956_, 1, v___x_3955_);
v___x_3957_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3957_, 0, v_name_3952_);
lean_ctor_set(v___x_3957_, 1, v___x_3956_);
lean_inc(v___y_3950_);
lean_inc_ref(v___y_3949_);
v___x_3958_ = lean_apply_5(v___f_3938_, v___x_3957_, v_exportedInfo_x3f_3948_, v___y_3949_, v___y_3950_, lean_box(0));
return v___x_3958_;
}
v___jp_3959_:
{
lean_object* v___x_3964_; lean_object* v___x_3965_; lean_object* v___x_3966_; 
v___x_3964_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3964_, 0, v___y_3961_);
lean_ctor_set_uint8(v___x_3964_, sizeof(void*)*1, v___y_3963_);
v___x_3965_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3965_, 0, v___x_3964_);
v___x_3966_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3966_, 0, v___x_3965_);
v_exportedInfo_x3f_3948_ = v___x_3966_;
v___y_3949_ = v___y_3960_;
v___y_3950_ = v___y_3962_;
goto v___jp_3947_;
}
v___jp_3967_:
{
lean_object* v_toConstantVal_3969_; uint8_t v_safety_3970_; uint8_t v___x_3971_; uint8_t v___x_3972_; 
v_toConstantVal_3969_ = lean_ctor_get(v_defn_3943_, 0);
v_safety_3970_ = lean_ctor_get_uint8(v_defn_3943_, sizeof(void*)*4);
v___x_3971_ = 1;
v___x_3972_ = l_Lean_instBEqDefinitionSafety_beq(v_safety_3970_, v___x_3971_);
if (v___x_3972_ == 0)
{
lean_inc_ref(v_toConstantVal_3969_);
v___y_3960_ = v___y_3944_;
v___y_3961_ = v_toConstantVal_3969_;
v___y_3962_ = v___y_3945_;
v___y_3963_ = v___y_3968_;
goto v___jp_3959_;
}
else
{
lean_inc_ref(v_toConstantVal_3969_);
v___y_3960_ = v___y_3944_;
v___y_3961_ = v_toConstantVal_3969_;
v___y_3962_ = v___y_3945_;
v___y_3963_ = v___x_3939_;
goto v___jp_3959_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___boxed(lean_object* v___f_3995_, lean_object* v___x_3996_, lean_object* v_forceExpose_3997_, lean_object* v___x_3998_, lean_object* v_cls_3999_, lean_object* v_defn_4000_, lean_object* v___y_4001_, lean_object* v___y_4002_, lean_object* v___y_4003_){
_start:
{
uint8_t v___x_55254__boxed_4004_; uint8_t v_forceExpose_boxed_4005_; lean_object* v_res_4006_; 
v___x_55254__boxed_4004_ = lean_unbox(v___x_3996_);
v_forceExpose_boxed_4005_ = lean_unbox(v_forceExpose_3997_);
v_res_4006_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5(v___f_3995_, v___x_55254__boxed_4004_, v_forceExpose_boxed_4005_, v___x_3998_, v_cls_3999_, v_defn_4000_, v___y_4001_, v___y_4002_);
lean_dec(v___y_4002_);
lean_dec_ref(v___y_4001_);
return v_res_4006_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__6(lean_object* v_val_4007_, lean_object* v___f_4008_, lean_object* v_____r_4009_, lean_object* v_exportedInfo_x3f_4010_, lean_object* v___y_4011_, lean_object* v___y_4012_){
_start:
{
lean_object* v_toConstantVal_4014_; lean_object* v_name_4015_; lean_object* v___x_4016_; uint8_t v___x_4017_; lean_object* v___x_4018_; lean_object* v___x_4019_; lean_object* v___x_4020_; lean_object* v___x_4021_; 
v_toConstantVal_4014_ = lean_ctor_get(v_val_4007_, 0);
v_name_4015_ = lean_ctor_get(v_toConstantVal_4014_, 0);
lean_inc(v_name_4015_);
v___x_4016_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_4016_, 0, v_val_4007_);
v___x_4017_ = 1;
v___x_4018_ = lean_box(v___x_4017_);
v___x_4019_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4019_, 0, v___x_4016_);
lean_ctor_set(v___x_4019_, 1, v___x_4018_);
v___x_4020_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4020_, 0, v_name_4015_);
lean_ctor_set(v___x_4020_, 1, v___x_4019_);
lean_inc(v___y_4012_);
lean_inc_ref(v___y_4011_);
v___x_4021_ = lean_apply_5(v___f_4008_, v___x_4020_, v_exportedInfo_x3f_4010_, v___y_4011_, v___y_4012_, lean_box(0));
return v___x_4021_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__6___boxed(lean_object* v_val_4022_, lean_object* v___f_4023_, lean_object* v_____r_4024_, lean_object* v_exportedInfo_x3f_4025_, lean_object* v___y_4026_, lean_object* v___y_4027_, lean_object* v___y_4028_){
_start:
{
lean_object* v_res_4029_; 
v_res_4029_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__6(v_val_4022_, v___f_4023_, v_____r_4024_, v_exportedInfo_x3f_4025_, v___y_4026_, v___y_4027_);
lean_dec(v___y_4027_);
lean_dec_ref(v___y_4026_);
return v_res_4029_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__7(lean_object* v_val_4030_, uint8_t v___x_4031_, lean_object* v___f_4032_, lean_object* v_____r_4033_, lean_object* v___y_4034_, lean_object* v___y_4035_){
_start:
{
lean_object* v_toConstantVal_4037_; lean_object* v___x_4038_; lean_object* v___x_4039_; lean_object* v___x_4040_; lean_object* v___x_4041_; lean_object* v___x_4042_; 
v_toConstantVal_4037_ = lean_ctor_get(v_val_4030_, 0);
lean_inc_ref(v_toConstantVal_4037_);
v___x_4038_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4038_, 0, v_toConstantVal_4037_);
lean_ctor_set_uint8(v___x_4038_, sizeof(void*)*1, v___x_4031_);
v___x_4039_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4039_, 0, v___x_4038_);
v___x_4040_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4040_, 0, v___x_4039_);
v___x_4041_ = lean_box(0);
lean_inc(v___y_4035_);
lean_inc_ref(v___y_4034_);
v___x_4042_ = lean_apply_5(v___f_4032_, v___x_4041_, v___x_4040_, v___y_4034_, v___y_4035_, lean_box(0));
return v___x_4042_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__7___boxed(lean_object* v_val_4043_, lean_object* v___x_4044_, lean_object* v___f_4045_, lean_object* v_____r_4046_, lean_object* v___y_4047_, lean_object* v___y_4048_, lean_object* v___y_4049_){
_start:
{
uint8_t v___x_55379__boxed_4050_; lean_object* v_res_4051_; 
v___x_55379__boxed_4050_ = lean_unbox(v___x_4044_);
v_res_4051_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__7(v_val_4043_, v___x_55379__boxed_4050_, v___f_4045_, v_____r_4046_, v___y_4047_, v___y_4048_);
lean_dec(v___y_4048_);
lean_dec_ref(v___y_4047_);
lean_dec_ref(v_val_4043_);
return v_res_4051_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__8(lean_object* v_val_4052_, lean_object* v___f_4053_, lean_object* v_____r_4054_, lean_object* v_exportedInfo_x3f_4055_, lean_object* v___y_4056_, lean_object* v___y_4057_){
_start:
{
lean_object* v_toConstantVal_4059_; lean_object* v_name_4060_; lean_object* v___x_4061_; uint8_t v___x_4062_; lean_object* v___x_4063_; lean_object* v___x_4064_; lean_object* v___x_4065_; lean_object* v___x_4066_; 
v_toConstantVal_4059_ = lean_ctor_get(v_val_4052_, 0);
v_name_4060_ = lean_ctor_get(v_toConstantVal_4059_, 0);
lean_inc(v_name_4060_);
v___x_4061_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4061_, 0, v_val_4052_);
v___x_4062_ = 3;
v___x_4063_ = lean_box(v___x_4062_);
v___x_4064_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4064_, 0, v___x_4061_);
lean_ctor_set(v___x_4064_, 1, v___x_4063_);
v___x_4065_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4065_, 0, v_name_4060_);
lean_ctor_set(v___x_4065_, 1, v___x_4064_);
lean_inc(v___y_4057_);
lean_inc_ref(v___y_4056_);
v___x_4066_ = lean_apply_5(v___f_4053_, v___x_4065_, v_exportedInfo_x3f_4055_, v___y_4056_, v___y_4057_, lean_box(0));
return v___x_4066_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__8___boxed(lean_object* v_val_4067_, lean_object* v___f_4068_, lean_object* v_____r_4069_, lean_object* v_exportedInfo_x3f_4070_, lean_object* v___y_4071_, lean_object* v___y_4072_, lean_object* v___y_4073_){
_start:
{
lean_object* v_res_4074_; 
v_res_4074_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__8(v_val_4067_, v___f_4068_, v_____r_4069_, v_exportedInfo_x3f_4070_, v___y_4071_, v___y_4072_);
lean_dec(v___y_4072_);
lean_dec_ref(v___y_4071_);
return v_res_4074_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__10(lean_object* v_val_4075_, lean_object* v___f_4076_, lean_object* v_____r_4077_, lean_object* v___y_4078_, lean_object* v___y_4079_){
_start:
{
lean_object* v_toConstantVal_4081_; uint8_t v_isUnsafe_4082_; lean_object* v___x_4083_; lean_object* v___x_4084_; lean_object* v___x_4085_; lean_object* v___x_4086_; lean_object* v___x_4087_; 
v_toConstantVal_4081_ = lean_ctor_get(v_val_4075_, 0);
v_isUnsafe_4082_ = lean_ctor_get_uint8(v_val_4075_, sizeof(void*)*3);
lean_inc_ref(v_toConstantVal_4081_);
v___x_4083_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4083_, 0, v_toConstantVal_4081_);
lean_ctor_set_uint8(v___x_4083_, sizeof(void*)*1, v_isUnsafe_4082_);
v___x_4084_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4084_, 0, v___x_4083_);
v___x_4085_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4085_, 0, v___x_4084_);
v___x_4086_ = lean_box(0);
lean_inc(v___y_4079_);
lean_inc_ref(v___y_4078_);
v___x_4087_ = lean_apply_5(v___f_4076_, v___x_4086_, v___x_4085_, v___y_4078_, v___y_4079_, lean_box(0));
return v___x_4087_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__10___boxed(lean_object* v_val_4088_, lean_object* v___f_4089_, lean_object* v_____r_4090_, lean_object* v___y_4091_, lean_object* v___y_4092_, lean_object* v___y_4093_){
_start:
{
lean_object* v_res_4094_; 
v_res_4094_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__10(v_val_4088_, v___f_4089_, v_____r_4090_, v___y_4091_, v___y_4092_);
lean_dec(v___y_4092_);
lean_dec_ref(v___y_4091_);
lean_dec_ref(v_val_4088_);
return v_res_4094_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__14(lean_object* v_decl_4095_, uint8_t v___x_4096_, lean_object* v_cls_4097_, lean_object* v___x_4098_, lean_object* v___x_4099_, lean_object* v_____x_4100_, lean_object* v_exportedInfo_x3f_4101_, lean_object* v___y_4102_, lean_object* v___y_4103_){
_start:
{
lean_object* v___y_4106_; lean_object* v___y_4107_; lean_object* v_a_4108_; uint8_t v___y_4119_; lean_object* v___y_4120_; lean_object* v___y_4121_; lean_object* v___y_4122_; lean_object* v___y_4123_; lean_object* v___y_4124_; lean_object* v___y_4125_; lean_object* v___y_4126_; lean_object* v___y_4127_; lean_object* v___y_4128_; lean_object* v___y_4129_; lean_object* v___y_4130_; lean_object* v_snd_4201_; lean_object* v_fst_4202_; lean_object* v___x_4204_; uint8_t v_isShared_4205_; uint8_t v_isSharedCheck_4334_; 
v_snd_4201_ = lean_ctor_get(v_____x_4100_, 1);
v_fst_4202_ = lean_ctor_get(v_____x_4100_, 0);
v_isSharedCheck_4334_ = !lean_is_exclusive(v_____x_4100_);
if (v_isSharedCheck_4334_ == 0)
{
v___x_4204_ = v_____x_4100_;
v_isShared_4205_ = v_isSharedCheck_4334_;
goto v_resetjp_4203_;
}
else
{
lean_inc(v_snd_4201_);
lean_inc(v_fst_4202_);
lean_dec(v_____x_4100_);
v___x_4204_ = lean_box(0);
v_isShared_4205_ = v_isSharedCheck_4334_;
goto v_resetjp_4203_;
}
v___jp_4105_:
{
lean_object* v___x_4109_; lean_object* v___x_4111_; uint8_t v_isShared_4112_; uint8_t v_isSharedCheck_4116_; 
v___x_4109_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_4106_, v___y_4107_);
v_isSharedCheck_4116_ = !lean_is_exclusive(v___x_4109_);
if (v_isSharedCheck_4116_ == 0)
{
lean_object* v_unused_4117_; 
v_unused_4117_ = lean_ctor_get(v___x_4109_, 0);
lean_dec(v_unused_4117_);
v___x_4111_ = v___x_4109_;
v_isShared_4112_ = v_isSharedCheck_4116_;
goto v_resetjp_4110_;
}
else
{
lean_dec(v___x_4109_);
v___x_4111_ = lean_box(0);
v_isShared_4112_ = v_isSharedCheck_4116_;
goto v_resetjp_4110_;
}
v_resetjp_4110_:
{
lean_object* v___x_4114_; 
if (v_isShared_4112_ == 0)
{
lean_ctor_set_tag(v___x_4111_, 1);
lean_ctor_set(v___x_4111_, 0, v_a_4108_);
v___x_4114_ = v___x_4111_;
goto v_reusejp_4113_;
}
else
{
lean_object* v_reuseFailAlloc_4115_; 
v_reuseFailAlloc_4115_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4115_, 0, v_a_4108_);
v___x_4114_ = v_reuseFailAlloc_4115_;
goto v_reusejp_4113_;
}
v_reusejp_4113_:
{
return v___x_4114_;
}
}
}
v___jp_4118_:
{
lean_object* v___x_4131_; 
lean_inc_ref(v___y_4121_);
v___x_4131_ = l_Lean_Environment_AddConstAsyncResult_commitConst(v___y_4122_, v___y_4121_, v___y_4127_, v___y_4130_);
if (lean_obj_tag(v___x_4131_) == 0)
{
lean_object* v___x_4132_; lean_object* v___x_4134_; uint8_t v_isShared_4135_; uint8_t v_isSharedCheck_4187_; 
lean_dec_ref_known(v___x_4131_, 1);
lean_dec(v___y_4123_);
lean_inc_ref(v___y_4120_);
v___x_4132_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_4120_, v___y_4126_);
v_isSharedCheck_4187_ = !lean_is_exclusive(v___x_4132_);
if (v_isSharedCheck_4187_ == 0)
{
lean_object* v_unused_4188_; 
v_unused_4188_ = lean_ctor_get(v___x_4132_, 0);
lean_dec(v_unused_4188_);
v___x_4134_ = v___x_4132_;
v_isShared_4135_ = v_isSharedCheck_4187_;
goto v_resetjp_4133_;
}
else
{
lean_dec(v___x_4132_);
v___x_4134_ = lean_box(0);
v_isShared_4135_ = v_isSharedCheck_4187_;
goto v_resetjp_4133_;
}
v_resetjp_4133_:
{
lean_object* v___x_4136_; lean_object* v___x_4137_; uint8_t v___x_4138_; 
v___x_4136_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_4128_);
v___x_4137_ = l_Lean_Elab_async;
v___x_4138_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v___x_4136_, v___x_4137_);
lean_dec_ref(v___x_4136_);
if (v___x_4138_ == 0)
{
lean_object* v___x_4139_; lean_object* v_r_4140_; 
lean_del_object(v___x_4134_);
lean_dec_ref(v___y_4129_);
lean_dec_ref(v___y_4124_);
v___x_4139_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_4121_, v___y_4126_);
lean_dec_ref(v___x_4139_);
v_r_4140_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_4095_, v___y_4128_, v___y_4126_);
if (lean_obj_tag(v_r_4140_) == 0)
{
lean_object* v_a_4141_; lean_object* v___x_4143_; uint8_t v_isShared_4144_; uint8_t v_isSharedCheck_4159_; 
v_a_4141_ = lean_ctor_get(v_r_4140_, 0);
v_isSharedCheck_4159_ = !lean_is_exclusive(v_r_4140_);
if (v_isSharedCheck_4159_ == 0)
{
v___x_4143_ = v_r_4140_;
v_isShared_4144_ = v_isSharedCheck_4159_;
goto v_resetjp_4142_;
}
else
{
lean_inc(v_a_4141_);
lean_dec(v_r_4140_);
v___x_4143_ = lean_box(0);
v_isShared_4144_ = v_isSharedCheck_4159_;
goto v_resetjp_4142_;
}
v_resetjp_4142_:
{
lean_object* v___x_4146_; 
lean_inc(v_a_4141_);
if (v_isShared_4144_ == 0)
{
lean_ctor_set_tag(v___x_4143_, 1);
v___x_4146_ = v___x_4143_;
goto v_reusejp_4145_;
}
else
{
lean_object* v_reuseFailAlloc_4158_; 
v_reuseFailAlloc_4158_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4158_, 0, v_a_4141_);
v___x_4146_ = v_reuseFailAlloc_4158_;
goto v_reusejp_4145_;
}
v_reusejp_4145_:
{
lean_object* v___x_4147_; 
v___x_4147_ = lean_apply_2(v___y_4125_, v___x_4146_, lean_box(0));
if (lean_obj_tag(v___x_4147_) == 0)
{
lean_object* v___x_4148_; lean_object* v___x_4150_; uint8_t v_isShared_4151_; uint8_t v_isSharedCheck_4155_; 
lean_dec_ref_known(v___x_4147_, 1);
v___x_4148_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_4120_, v___y_4126_);
v_isSharedCheck_4155_ = !lean_is_exclusive(v___x_4148_);
if (v_isSharedCheck_4155_ == 0)
{
lean_object* v_unused_4156_; 
v_unused_4156_ = lean_ctor_get(v___x_4148_, 0);
lean_dec(v_unused_4156_);
v___x_4150_ = v___x_4148_;
v_isShared_4151_ = v_isSharedCheck_4155_;
goto v_resetjp_4149_;
}
else
{
lean_dec(v___x_4148_);
v___x_4150_ = lean_box(0);
v_isShared_4151_ = v_isSharedCheck_4155_;
goto v_resetjp_4149_;
}
v_resetjp_4149_:
{
lean_object* v___x_4153_; 
if (v_isShared_4151_ == 0)
{
lean_ctor_set(v___x_4150_, 0, v_a_4141_);
v___x_4153_ = v___x_4150_;
goto v_reusejp_4152_;
}
else
{
lean_object* v_reuseFailAlloc_4154_; 
v_reuseFailAlloc_4154_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4154_, 0, v_a_4141_);
v___x_4153_ = v_reuseFailAlloc_4154_;
goto v_reusejp_4152_;
}
v_reusejp_4152_:
{
return v___x_4153_;
}
}
}
else
{
lean_object* v_a_4157_; 
lean_dec(v_a_4141_);
v_a_4157_ = lean_ctor_get(v___x_4147_, 0);
lean_inc(v_a_4157_);
lean_dec_ref_known(v___x_4147_, 1);
v___y_4106_ = v___y_4120_;
v___y_4107_ = v___y_4126_;
v_a_4108_ = v_a_4157_;
goto v___jp_4105_;
}
}
}
}
else
{
lean_object* v_a_4160_; lean_object* v___x_4161_; lean_object* v___x_4162_; 
v_a_4160_ = lean_ctor_get(v_r_4140_, 0);
lean_inc(v_a_4160_);
lean_dec_ref_known(v_r_4140_, 1);
v___x_4161_ = lean_box(0);
v___x_4162_ = lean_apply_2(v___y_4125_, v___x_4161_, lean_box(0));
if (lean_obj_tag(v___x_4162_) == 0)
{
lean_dec_ref_known(v___x_4162_, 1);
v___y_4106_ = v___y_4120_;
v___y_4107_ = v___y_4126_;
v_a_4108_ = v_a_4160_;
goto v___jp_4105_;
}
else
{
lean_object* v_a_4163_; 
lean_dec(v_a_4160_);
v_a_4163_ = lean_ctor_get(v___x_4162_, 0);
lean_inc(v_a_4163_);
lean_dec_ref_known(v___x_4162_, 1);
v___y_4106_ = v___y_4120_;
v___y_4107_ = v___y_4126_;
v_a_4108_ = v_a_4163_;
goto v___jp_4105_;
}
}
}
else
{
lean_object* v___x_4164_; lean_object* v___x_4166_; 
lean_dec_ref(v___y_4125_);
lean_dec_ref(v___y_4121_);
lean_dec_ref(v___y_4120_);
lean_dec(v_decl_4095_);
v___x_4164_ = l_IO_CancelToken_new();
if (v_isShared_4135_ == 0)
{
lean_ctor_set_tag(v___x_4134_, 1);
lean_ctor_set(v___x_4134_, 0, v___x_4164_);
v___x_4166_ = v___x_4134_;
goto v_reusejp_4165_;
}
else
{
lean_object* v_reuseFailAlloc_4186_; 
v_reuseFailAlloc_4186_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4186_, 0, v___x_4164_);
v___x_4166_ = v_reuseFailAlloc_4186_;
goto v_reusejp_4165_;
}
v_reusejp_4165_:
{
lean_object* v___x_4167_; lean_object* v___x_4168_; lean_object* v___x_4169_; lean_object* v___x_4170_; 
v___x_4167_ = lean_unsigned_to_nat(0u);
v___x_4168_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__1));
v___x_4169_ = l_Lean_Name_toString(v___x_4168_, v___x_4096_);
lean_inc_ref(v___x_4166_);
v___x_4170_ = l_Lean_Core_wrapAsyncAsSnapshot___redArg(v___y_4129_, v___x_4166_, v___x_4169_, v___y_4128_, v___y_4126_);
if (lean_obj_tag(v___x_4170_) == 0)
{
lean_object* v_a_4171_; lean_object* v_checked_4172_; lean_object* v___x_4173_; lean_object* v___x_4174_; lean_object* v___x_4175_; lean_object* v___x_4176_; lean_object* v___x_4177_; 
v_a_4171_ = lean_ctor_get(v___x_4170_, 0);
lean_inc(v_a_4171_);
lean_dec_ref_known(v___x_4170_, 1);
v_checked_4172_ = lean_ctor_get(v___y_4124_, 2);
lean_inc_ref(v_checked_4172_);
lean_dec_ref(v___y_4124_);
v___x_4173_ = lean_io_map_task(v_a_4171_, v_checked_4172_, v___x_4167_, v___y_4119_);
v___x_4174_ = lean_box(0);
v___x_4175_ = lean_box(2);
v___x_4176_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_4176_, 0, v___x_4174_);
lean_ctor_set(v___x_4176_, 1, v___x_4175_);
lean_ctor_set(v___x_4176_, 2, v___x_4166_);
lean_ctor_set(v___x_4176_, 3, v___x_4173_);
v___x_4177_ = l_Lean_Core_logSnapshotTask___redArg(v___x_4176_, v___y_4126_);
return v___x_4177_;
}
else
{
lean_object* v_a_4178_; lean_object* v___x_4180_; uint8_t v_isShared_4181_; uint8_t v_isSharedCheck_4185_; 
lean_dec_ref(v___x_4166_);
lean_dec_ref(v___y_4124_);
v_a_4178_ = lean_ctor_get(v___x_4170_, 0);
v_isSharedCheck_4185_ = !lean_is_exclusive(v___x_4170_);
if (v_isSharedCheck_4185_ == 0)
{
v___x_4180_ = v___x_4170_;
v_isShared_4181_ = v_isSharedCheck_4185_;
goto v_resetjp_4179_;
}
else
{
lean_inc(v_a_4178_);
lean_dec(v___x_4170_);
v___x_4180_ = lean_box(0);
v_isShared_4181_ = v_isSharedCheck_4185_;
goto v_resetjp_4179_;
}
v_resetjp_4179_:
{
lean_object* v___x_4183_; 
if (v_isShared_4181_ == 0)
{
v___x_4183_ = v___x_4180_;
goto v_reusejp_4182_;
}
else
{
lean_object* v_reuseFailAlloc_4184_; 
v_reuseFailAlloc_4184_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4184_, 0, v_a_4178_);
v___x_4183_ = v_reuseFailAlloc_4184_;
goto v_reusejp_4182_;
}
v_reusejp_4182_:
{
return v___x_4183_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_4189_; lean_object* v___x_4191_; uint8_t v_isShared_4192_; uint8_t v_isSharedCheck_4200_; 
lean_dec_ref(v___y_4129_);
lean_dec_ref(v___y_4125_);
lean_dec_ref(v___y_4124_);
lean_dec_ref(v___y_4121_);
lean_dec_ref(v___y_4120_);
lean_dec(v_decl_4095_);
v_a_4189_ = lean_ctor_get(v___x_4131_, 0);
v_isSharedCheck_4200_ = !lean_is_exclusive(v___x_4131_);
if (v_isSharedCheck_4200_ == 0)
{
v___x_4191_ = v___x_4131_;
v_isShared_4192_ = v_isSharedCheck_4200_;
goto v_resetjp_4190_;
}
else
{
lean_inc(v_a_4189_);
lean_dec(v___x_4131_);
v___x_4191_ = lean_box(0);
v_isShared_4192_ = v_isSharedCheck_4200_;
goto v_resetjp_4190_;
}
v_resetjp_4190_:
{
lean_object* v___x_4193_; lean_object* v___x_4194_; lean_object* v___x_4195_; lean_object* v___x_4196_; lean_object* v___x_4198_; 
v___x_4193_ = lean_io_error_to_string(v_a_4189_);
v___x_4194_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4194_, 0, v___x_4193_);
v___x_4195_ = l_Lean_MessageData_ofFormat(v___x_4194_);
v___x_4196_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4196_, 0, v___y_4123_);
lean_ctor_set(v___x_4196_, 1, v___x_4195_);
if (v_isShared_4192_ == 0)
{
lean_ctor_set(v___x_4191_, 0, v___x_4196_);
v___x_4198_ = v___x_4191_;
goto v_reusejp_4197_;
}
else
{
lean_object* v_reuseFailAlloc_4199_; 
v_reuseFailAlloc_4199_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4199_, 0, v___x_4196_);
v___x_4198_ = v_reuseFailAlloc_4199_;
goto v_reusejp_4197_;
}
v_reusejp_4197_:
{
return v___x_4198_;
}
}
}
}
v_resetjp_4203_:
{
lean_object* v_fst_4206_; lean_object* v_snd_4207_; lean_object* v___x_4209_; uint8_t v_isShared_4210_; uint8_t v_isSharedCheck_4333_; 
v_fst_4206_ = lean_ctor_get(v_snd_4201_, 0);
v_snd_4207_ = lean_ctor_get(v_snd_4201_, 1);
v_isSharedCheck_4333_ = !lean_is_exclusive(v_snd_4201_);
if (v_isSharedCheck_4333_ == 0)
{
v___x_4209_ = v_snd_4201_;
v_isShared_4210_ = v_isSharedCheck_4333_;
goto v_resetjp_4208_;
}
else
{
lean_inc(v_snd_4207_);
lean_inc(v_fst_4206_);
lean_dec(v_snd_4201_);
v___x_4209_ = lean_box(0);
v_isShared_4210_ = v_isSharedCheck_4333_;
goto v_resetjp_4208_;
}
v_resetjp_4208_:
{
lean_object* v___y_4212_; lean_object* v___y_4213_; lean_object* v___y_4214_; lean_object* v___y_4215_; lean_object* v___y_4216_; lean_object* v_exportedInfo_x3f_4242_; lean_object* v___y_4243_; lean_object* v___y_4244_; lean_object* v___y_4254_; lean_object* v___y_4255_; lean_object* v___y_4258_; lean_object* v___y_4259_; lean_object* v___y_4262_; lean_object* v___y_4263_; lean_object* v___x_4323_; lean_object* v_env_4324_; uint8_t v___x_4325_; 
v___x_4323_ = lean_st_ref_get(v___y_4103_);
v_env_4324_ = lean_ctor_get(v___x_4323_, 0);
lean_inc_ref(v_env_4324_);
lean_dec(v___x_4323_);
v___x_4325_ = l_Lean_Environment_containsOnBranch(v_env_4324_, v_fst_4202_);
lean_dec_ref(v_env_4324_);
if (v___x_4325_ == 0)
{
lean_del_object(v___x_4204_);
v___y_4262_ = v___y_4102_;
v___y_4263_ = v___y_4103_;
goto v___jp_4261_;
}
else
{
lean_object* v___x_4326_; lean_object* v_env_4327_; lean_object* v___x_4328_; lean_object* v___x_4330_; 
lean_del_object(v___x_4209_);
lean_dec(v_snd_4207_);
lean_dec(v_fst_4206_);
lean_dec(v_exportedInfo_x3f_4101_);
lean_dec(v___x_4099_);
lean_dec_ref(v___x_4098_);
lean_dec(v_cls_4097_);
lean_dec(v_decl_4095_);
v___x_4326_ = lean_st_ref_get(v___y_4103_);
v_env_4327_ = lean_ctor_get(v___x_4326_, 0);
lean_inc_ref(v_env_4327_);
lean_dec(v___x_4326_);
v___x_4328_ = lean_elab_environment_to_kernel_env(v_env_4327_);
lean_dec_ref(v_env_4327_);
if (v_isShared_4205_ == 0)
{
lean_ctor_set_tag(v___x_4204_, 1);
lean_ctor_set(v___x_4204_, 1, v_fst_4202_);
lean_ctor_set(v___x_4204_, 0, v___x_4328_);
v___x_4330_ = v___x_4204_;
goto v_reusejp_4329_;
}
else
{
lean_object* v_reuseFailAlloc_4332_; 
v_reuseFailAlloc_4332_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4332_, 0, v___x_4328_);
lean_ctor_set(v_reuseFailAlloc_4332_, 1, v_fst_4202_);
v___x_4330_ = v_reuseFailAlloc_4332_;
goto v_reusejp_4329_;
}
v_reusejp_4329_:
{
lean_object* v___x_4331_; 
v___x_4331_ = l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0___redArg(v___x_4330_, v___y_4102_, v___y_4103_);
return v___x_4331_;
}
}
v___jp_4211_:
{
lean_object* v_ref_4217_; uint8_t v___x_4218_; uint8_t v___x_4219_; lean_object* v___x_4220_; 
v_ref_4217_ = lean_ctor_get(v___y_4214_, 2);
v___x_4218_ = 0;
v___x_4219_ = lean_unbox(v_snd_4207_);
lean_dec(v_snd_4207_);
lean_inc_ref(v___y_4215_);
v___x_4220_ = l_Lean_Environment_addConstAsync(v___y_4215_, v_fst_4202_, v___x_4219_, v___y_4216_, v___x_4218_, v___x_4096_);
if (lean_obj_tag(v___x_4220_) == 0)
{
lean_object* v_a_4221_; lean_object* v_mainEnv_4222_; lean_object* v_asyncEnv_4223_; lean_object* v___f_4224_; lean_object* v___f_4225_; lean_object* v___x_4226_; 
lean_del_object(v___x_4209_);
v_a_4221_ = lean_ctor_get(v___x_4220_, 0);
lean_inc_n(v_a_4221_, 3);
lean_dec_ref_known(v___x_4220_, 1);
v_mainEnv_4222_ = lean_ctor_get(v_a_4221_, 0);
lean_inc_ref(v_mainEnv_4222_);
v_asyncEnv_4223_ = lean_ctor_get(v_a_4221_, 1);
lean_inc_ref_n(v_asyncEnv_4223_, 2);
lean_inc(v_ref_4217_);
lean_inc(v___y_4213_);
v___f_4224_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__0___boxed), 5, 3);
lean_closure_set(v___f_4224_, 0, v___y_4213_);
lean_closure_set(v___f_4224_, 1, v_a_4221_);
lean_closure_set(v___f_4224_, 2, v_ref_4217_);
lean_inc(v_decl_4095_);
v___f_4225_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__2___boxed), 7, 3);
lean_closure_set(v___f_4225_, 0, v_a_4221_);
lean_closure_set(v___f_4225_, 1, v_asyncEnv_4223_);
lean_closure_set(v___f_4225_, 2, v_decl_4095_);
v___x_4226_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4226_, 0, v_fst_4206_);
if (lean_obj_tag(v___y_4212_) == 0)
{
lean_inc_ref(v___x_4226_);
lean_inc(v_ref_4217_);
v___y_4119_ = v___x_4218_;
v___y_4120_ = v_mainEnv_4222_;
v___y_4121_ = v_asyncEnv_4223_;
v___y_4122_ = v_a_4221_;
v___y_4123_ = v_ref_4217_;
v___y_4124_ = v___y_4215_;
v___y_4125_ = v___f_4224_;
v___y_4126_ = v___y_4213_;
v___y_4127_ = v___x_4226_;
v___y_4128_ = v___y_4214_;
v___y_4129_ = v___f_4225_;
v___y_4130_ = v___x_4226_;
goto v___jp_4118_;
}
else
{
lean_inc(v_ref_4217_);
v___y_4119_ = v___x_4218_;
v___y_4120_ = v_mainEnv_4222_;
v___y_4121_ = v_asyncEnv_4223_;
v___y_4122_ = v_a_4221_;
v___y_4123_ = v_ref_4217_;
v___y_4124_ = v___y_4215_;
v___y_4125_ = v___f_4224_;
v___y_4126_ = v___y_4213_;
v___y_4127_ = v___x_4226_;
v___y_4128_ = v___y_4214_;
v___y_4129_ = v___f_4225_;
v___y_4130_ = v___y_4212_;
goto v___jp_4118_;
}
}
else
{
lean_object* v_a_4227_; lean_object* v___x_4229_; uint8_t v_isShared_4230_; uint8_t v_isSharedCheck_4240_; 
lean_dec_ref(v___y_4215_);
lean_dec(v___y_4212_);
lean_dec(v_fst_4206_);
lean_dec(v_decl_4095_);
v_a_4227_ = lean_ctor_get(v___x_4220_, 0);
v_isSharedCheck_4240_ = !lean_is_exclusive(v___x_4220_);
if (v_isSharedCheck_4240_ == 0)
{
v___x_4229_ = v___x_4220_;
v_isShared_4230_ = v_isSharedCheck_4240_;
goto v_resetjp_4228_;
}
else
{
lean_inc(v_a_4227_);
lean_dec(v___x_4220_);
v___x_4229_ = lean_box(0);
v_isShared_4230_ = v_isSharedCheck_4240_;
goto v_resetjp_4228_;
}
v_resetjp_4228_:
{
lean_object* v___x_4231_; lean_object* v___x_4232_; lean_object* v___x_4233_; lean_object* v___x_4235_; 
v___x_4231_ = lean_io_error_to_string(v_a_4227_);
v___x_4232_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4232_, 0, v___x_4231_);
v___x_4233_ = l_Lean_MessageData_ofFormat(v___x_4232_);
lean_inc(v_ref_4217_);
if (v_isShared_4210_ == 0)
{
lean_ctor_set(v___x_4209_, 1, v___x_4233_);
lean_ctor_set(v___x_4209_, 0, v_ref_4217_);
v___x_4235_ = v___x_4209_;
goto v_reusejp_4234_;
}
else
{
lean_object* v_reuseFailAlloc_4239_; 
v_reuseFailAlloc_4239_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4239_, 0, v_ref_4217_);
lean_ctor_set(v_reuseFailAlloc_4239_, 1, v___x_4233_);
v___x_4235_ = v_reuseFailAlloc_4239_;
goto v_reusejp_4234_;
}
v_reusejp_4234_:
{
lean_object* v___x_4237_; 
if (v_isShared_4230_ == 0)
{
lean_ctor_set(v___x_4229_, 0, v___x_4235_);
v___x_4237_ = v___x_4229_;
goto v_reusejp_4236_;
}
else
{
lean_object* v_reuseFailAlloc_4238_; 
v_reuseFailAlloc_4238_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4238_, 0, v___x_4235_);
v___x_4237_ = v_reuseFailAlloc_4238_;
goto v_reusejp_4236_;
}
v_reusejp_4236_:
{
return v___x_4237_;
}
}
}
}
}
v___jp_4241_:
{
lean_object* v___x_4245_; 
v___x_4245_ = lean_st_ref_get(v___y_4244_);
if (lean_obj_tag(v_exportedInfo_x3f_4242_) == 0)
{
lean_object* v_env_4246_; lean_object* v___x_4247_; 
v_env_4246_ = lean_ctor_get(v___x_4245_, 0);
lean_inc_ref(v_env_4246_);
lean_dec(v___x_4245_);
v___x_4247_ = lean_box(0);
v___y_4212_ = v_exportedInfo_x3f_4242_;
v___y_4213_ = v___y_4244_;
v___y_4214_ = v___y_4243_;
v___y_4215_ = v_env_4246_;
v___y_4216_ = v___x_4247_;
goto v___jp_4211_;
}
else
{
lean_object* v_env_4248_; lean_object* v_val_4249_; uint8_t v___x_4250_; lean_object* v___x_4251_; lean_object* v___x_4252_; 
v_env_4248_ = lean_ctor_get(v___x_4245_, 0);
lean_inc_ref(v_env_4248_);
lean_dec(v___x_4245_);
v_val_4249_ = lean_ctor_get(v_exportedInfo_x3f_4242_, 0);
v___x_4250_ = l_Lean_ConstantKind_ofConstantInfo(v_val_4249_);
v___x_4251_ = lean_box(v___x_4250_);
v___x_4252_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4252_, 0, v___x_4251_);
v___y_4212_ = v_exportedInfo_x3f_4242_;
v___y_4213_ = v___y_4244_;
v___y_4214_ = v___y_4243_;
v___y_4215_ = v_env_4248_;
v___y_4216_ = v___x_4252_;
goto v___jp_4211_;
}
}
v___jp_4253_:
{
lean_object* v___x_4256_; 
lean_inc(v_fst_4206_);
v___x_4256_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4256_, 0, v_fst_4206_);
v_exportedInfo_x3f_4242_ = v___x_4256_;
v___y_4243_ = v___y_4254_;
v___y_4244_ = v___y_4255_;
goto v___jp_4241_;
}
v___jp_4257_:
{
lean_object* v___x_4260_; 
lean_inc(v_fst_4206_);
v___x_4260_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4260_, 0, v_fst_4206_);
v_exportedInfo_x3f_4242_ = v___x_4260_;
v___y_4243_ = v___y_4258_;
v___y_4244_ = v___y_4259_;
goto v___jp_4241_;
}
v___jp_4261_:
{
lean_object* v___x_4264_; uint8_t v___x_4265_; 
lean_inc(v_decl_4095_);
v___x_4264_ = l_Lean_Declaration_getTopLevelNames(v_decl_4095_);
v___x_4265_ = l_List_all___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__2(v___x_4264_);
lean_dec(v___x_4264_);
if (v___x_4265_ == 0)
{
lean_dec(v___x_4099_);
if (lean_obj_tag(v_exportedInfo_x3f_4101_) == 0)
{
lean_object* v_toCold_4266_; lean_object* v_options_4267_; uint8_t v_hasTrace_4268_; 
lean_dec_ref(v___x_4098_);
v_toCold_4266_ = lean_ctor_get(v___y_4262_, 0);
v_options_4267_ = lean_ctor_get(v_toCold_4266_, 2);
v_hasTrace_4268_ = lean_ctor_get_uint8(v_options_4267_, sizeof(void*)*1);
if (v_hasTrace_4268_ == 0)
{
lean_dec(v_cls_4097_);
v___y_4254_ = v___y_4262_;
v___y_4255_ = v___y_4263_;
goto v___jp_4253_;
}
else
{
lean_object* v_inheritedTraceOptions_4269_; lean_object* v___x_4270_; lean_object* v___x_4271_; uint8_t v___x_4272_; 
v_inheritedTraceOptions_4269_ = lean_ctor_get(v_toCold_4266_, 11);
v___x_4270_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0));
lean_inc(v_cls_4097_);
v___x_4271_ = l_Lean_Name_append(v___x_4270_, v_cls_4097_);
v___x_4272_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4269_, v_options_4267_, v___x_4271_);
lean_dec(v___x_4271_);
if (v___x_4272_ == 0)
{
lean_dec(v_cls_4097_);
v___y_4254_ = v___y_4262_;
v___y_4255_ = v___y_4263_;
goto v___jp_4253_;
}
else
{
lean_object* v___x_4273_; lean_object* v___x_4274_; 
v___x_4273_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3);
v___x_4274_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4097_, v___x_4273_, v___y_4262_, v___y_4263_);
if (lean_obj_tag(v___x_4274_) == 0)
{
lean_dec_ref_known(v___x_4274_, 1);
v___y_4254_ = v___y_4262_;
v___y_4255_ = v___y_4263_;
goto v___jp_4253_;
}
else
{
lean_del_object(v___x_4209_);
lean_dec(v_snd_4207_);
lean_dec(v_fst_4206_);
lean_dec(v_fst_4202_);
lean_dec(v_decl_4095_);
return v___x_4274_;
}
}
}
}
else
{
lean_object* v___x_4275_; lean_object* v_env_4276_; lean_object* v___x_4277_; lean_object* v___x_4278_; uint8_t v___x_4279_; lean_object* v___x_4280_; 
lean_dec(v_cls_4097_);
v___x_4275_ = lean_st_ref_get(v___y_4263_);
v_env_4276_ = lean_ctor_get(v___x_4275_, 0);
lean_inc_ref(v_env_4276_);
lean_dec(v___x_4275_);
v___x_4277_ = l___private_Lean_OriginalConstKind_0__Lean_privateConstKindsExt;
v___x_4278_ = lean_box(1);
v___x_4279_ = 0;
lean_inc(v_fst_4202_);
v___x_4280_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v___x_4277_, v_env_4276_, v_fst_4202_, v___x_4278_, v___x_4279_);
lean_dec_ref(v_env_4276_);
if (lean_obj_tag(v___x_4280_) == 0)
{
lean_object* v___x_4281_; lean_object* v_env_4282_; lean_object* v_nextMacroScope_4283_; lean_object* v_ngen_4284_; lean_object* v_auxDeclNGen_4285_; lean_object* v_traceState_4286_; lean_object* v_recordedDeps_4287_; lean_object* v_messages_4288_; lean_object* v_infoState_4289_; lean_object* v_snapshotTasks_4290_; lean_object* v___x_4292_; uint8_t v_isShared_4293_; uint8_t v_isSharedCheck_4299_; 
v___x_4281_ = lean_st_ref_take(v___y_4263_);
v_env_4282_ = lean_ctor_get(v___x_4281_, 0);
v_nextMacroScope_4283_ = lean_ctor_get(v___x_4281_, 1);
v_ngen_4284_ = lean_ctor_get(v___x_4281_, 2);
v_auxDeclNGen_4285_ = lean_ctor_get(v___x_4281_, 3);
v_traceState_4286_ = lean_ctor_get(v___x_4281_, 4);
v_recordedDeps_4287_ = lean_ctor_get(v___x_4281_, 6);
v_messages_4288_ = lean_ctor_get(v___x_4281_, 7);
v_infoState_4289_ = lean_ctor_get(v___x_4281_, 8);
v_snapshotTasks_4290_ = lean_ctor_get(v___x_4281_, 9);
v_isSharedCheck_4299_ = !lean_is_exclusive(v___x_4281_);
if (v_isSharedCheck_4299_ == 0)
{
lean_object* v_unused_4300_; 
v_unused_4300_ = lean_ctor_get(v___x_4281_, 5);
lean_dec(v_unused_4300_);
v___x_4292_ = v___x_4281_;
v_isShared_4293_ = v_isSharedCheck_4299_;
goto v_resetjp_4291_;
}
else
{
lean_inc(v_snapshotTasks_4290_);
lean_inc(v_infoState_4289_);
lean_inc(v_messages_4288_);
lean_inc(v_recordedDeps_4287_);
lean_inc(v_traceState_4286_);
lean_inc(v_auxDeclNGen_4285_);
lean_inc(v_ngen_4284_);
lean_inc(v_nextMacroScope_4283_);
lean_inc(v_env_4282_);
lean_dec(v___x_4281_);
v___x_4292_ = lean_box(0);
v_isShared_4293_ = v_isSharedCheck_4299_;
goto v_resetjp_4291_;
}
v_resetjp_4291_:
{
lean_object* v___x_4294_; lean_object* v___x_4296_; 
lean_inc(v_snd_4207_);
lean_inc(v_fst_4202_);
v___x_4294_ = l_Lean_MapDeclarationExtension_insert___redArg(v___x_4277_, v_env_4282_, v_fst_4202_, v_snd_4207_, v___x_4265_);
if (v_isShared_4293_ == 0)
{
lean_ctor_set(v___x_4292_, 5, v___x_4098_);
lean_ctor_set(v___x_4292_, 0, v___x_4294_);
v___x_4296_ = v___x_4292_;
goto v_reusejp_4295_;
}
else
{
lean_object* v_reuseFailAlloc_4298_; 
v_reuseFailAlloc_4298_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4298_, 0, v___x_4294_);
lean_ctor_set(v_reuseFailAlloc_4298_, 1, v_nextMacroScope_4283_);
lean_ctor_set(v_reuseFailAlloc_4298_, 2, v_ngen_4284_);
lean_ctor_set(v_reuseFailAlloc_4298_, 3, v_auxDeclNGen_4285_);
lean_ctor_set(v_reuseFailAlloc_4298_, 4, v_traceState_4286_);
lean_ctor_set(v_reuseFailAlloc_4298_, 5, v___x_4098_);
lean_ctor_set(v_reuseFailAlloc_4298_, 6, v_recordedDeps_4287_);
lean_ctor_set(v_reuseFailAlloc_4298_, 7, v_messages_4288_);
lean_ctor_set(v_reuseFailAlloc_4298_, 8, v_infoState_4289_);
lean_ctor_set(v_reuseFailAlloc_4298_, 9, v_snapshotTasks_4290_);
v___x_4296_ = v_reuseFailAlloc_4298_;
goto v_reusejp_4295_;
}
v_reusejp_4295_:
{
lean_object* v___x_4297_; 
v___x_4297_ = lean_st_ref_put(v___y_4263_, v___x_4296_);
v_exportedInfo_x3f_4242_ = v_exportedInfo_x3f_4101_;
v___y_4243_ = v___y_4262_;
v___y_4244_ = v___y_4263_;
goto v___jp_4241_;
}
}
}
else
{
lean_dec_ref_known(v___x_4280_, 1);
lean_dec_ref(v___x_4098_);
v_exportedInfo_x3f_4242_ = v_exportedInfo_x3f_4101_;
v___y_4243_ = v___y_4262_;
v___y_4244_ = v___y_4263_;
goto v___jp_4241_;
}
}
}
else
{
lean_object* v___x_4301_; lean_object* v___x_4302_; lean_object* v_a_4303_; uint8_t v___x_4304_; 
lean_dec(v_exportedInfo_x3f_4101_);
lean_dec_ref(v___x_4098_);
v___x_4301_ = l_Lean_ResolveName_backward_privateInPublic;
v___x_4302_ = l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3___redArg(v___x_4301_, v___y_4262_);
v_a_4303_ = lean_ctor_get(v___x_4302_, 0);
lean_inc(v_a_4303_);
lean_dec_ref(v___x_4302_);
v___x_4304_ = lean_unbox(v_a_4303_);
lean_dec(v_a_4303_);
if (v___x_4304_ == 0)
{
lean_object* v_toCold_4305_; lean_object* v_options_4306_; uint8_t v_hasTrace_4307_; 
v_toCold_4305_ = lean_ctor_get(v___y_4262_, 0);
v_options_4306_ = lean_ctor_get(v_toCold_4305_, 2);
v_hasTrace_4307_ = lean_ctor_get_uint8(v_options_4306_, sizeof(void*)*1);
if (v_hasTrace_4307_ == 0)
{
lean_dec(v_cls_4097_);
v_exportedInfo_x3f_4242_ = v___x_4099_;
v___y_4243_ = v___y_4262_;
v___y_4244_ = v___y_4263_;
goto v___jp_4241_;
}
else
{
lean_object* v_inheritedTraceOptions_4308_; lean_object* v___x_4309_; lean_object* v___x_4310_; uint8_t v___x_4311_; 
v_inheritedTraceOptions_4308_ = lean_ctor_get(v_toCold_4305_, 11);
v___x_4309_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0));
lean_inc(v_cls_4097_);
v___x_4310_ = l_Lean_Name_append(v___x_4309_, v_cls_4097_);
v___x_4311_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4308_, v_options_4306_, v___x_4310_);
lean_dec(v___x_4310_);
if (v___x_4311_ == 0)
{
lean_dec(v_cls_4097_);
v_exportedInfo_x3f_4242_ = v___x_4099_;
v___y_4243_ = v___y_4262_;
v___y_4244_ = v___y_4263_;
goto v___jp_4241_;
}
else
{
lean_object* v___x_4312_; lean_object* v___x_4313_; 
v___x_4312_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5);
v___x_4313_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4097_, v___x_4312_, v___y_4262_, v___y_4263_);
if (lean_obj_tag(v___x_4313_) == 0)
{
lean_dec_ref_known(v___x_4313_, 1);
v_exportedInfo_x3f_4242_ = v___x_4099_;
v___y_4243_ = v___y_4262_;
v___y_4244_ = v___y_4263_;
goto v___jp_4241_;
}
else
{
lean_del_object(v___x_4209_);
lean_dec(v_snd_4207_);
lean_dec(v_fst_4206_);
lean_dec(v_fst_4202_);
lean_dec(v___x_4099_);
lean_dec(v_decl_4095_);
return v___x_4313_;
}
}
}
}
else
{
lean_object* v_toCold_4314_; lean_object* v_options_4315_; uint8_t v_hasTrace_4316_; 
lean_dec(v___x_4099_);
v_toCold_4314_ = lean_ctor_get(v___y_4262_, 0);
v_options_4315_ = lean_ctor_get(v_toCold_4314_, 2);
v_hasTrace_4316_ = lean_ctor_get_uint8(v_options_4315_, sizeof(void*)*1);
if (v_hasTrace_4316_ == 0)
{
lean_dec(v_cls_4097_);
v___y_4258_ = v___y_4262_;
v___y_4259_ = v___y_4263_;
goto v___jp_4257_;
}
else
{
lean_object* v_inheritedTraceOptions_4317_; lean_object* v___x_4318_; lean_object* v___x_4319_; uint8_t v___x_4320_; 
v_inheritedTraceOptions_4317_ = lean_ctor_get(v_toCold_4314_, 11);
v___x_4318_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0));
lean_inc(v_cls_4097_);
v___x_4319_ = l_Lean_Name_append(v___x_4318_, v_cls_4097_);
v___x_4320_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4317_, v_options_4315_, v___x_4319_);
lean_dec(v___x_4319_);
if (v___x_4320_ == 0)
{
lean_dec(v_cls_4097_);
v___y_4258_ = v___y_4262_;
v___y_4259_ = v___y_4263_;
goto v___jp_4257_;
}
else
{
lean_object* v___x_4321_; lean_object* v___x_4322_; 
v___x_4321_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7);
v___x_4322_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4097_, v___x_4321_, v___y_4262_, v___y_4263_);
if (lean_obj_tag(v___x_4322_) == 0)
{
lean_dec_ref_known(v___x_4322_, 1);
v___y_4258_ = v___y_4262_;
v___y_4259_ = v___y_4263_;
goto v___jp_4257_;
}
else
{
lean_del_object(v___x_4209_);
lean_dec(v_snd_4207_);
lean_dec(v_fst_4206_);
lean_dec(v_fst_4202_);
lean_dec(v_decl_4095_);
return v___x_4322_;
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
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__14___boxed(lean_object* v_decl_4335_, lean_object* v___x_4336_, lean_object* v_cls_4337_, lean_object* v___x_4338_, lean_object* v___x_4339_, lean_object* v_____x_4340_, lean_object* v_exportedInfo_x3f_4341_, lean_object* v___y_4342_, lean_object* v___y_4343_, lean_object* v___y_4344_){
_start:
{
uint8_t v___x_55510__boxed_4345_; lean_object* v_res_4346_; 
v___x_55510__boxed_4345_ = lean_unbox(v___x_4336_);
v_res_4346_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__14(v_decl_4335_, v___x_55510__boxed_4345_, v_cls_4337_, v___x_4338_, v___x_4339_, v_____x_4340_, v_exportedInfo_x3f_4341_, v___y_4342_, v___y_4343_);
lean_dec(v___y_4343_);
lean_dec_ref(v___y_4342_);
return v_res_4346_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__11(lean_object* v___f_4347_, uint8_t v_forceExpose_4348_, lean_object* v___x_4349_, lean_object* v_cls_4350_, lean_object* v_defn_4351_, lean_object* v___y_4352_, lean_object* v___y_4353_){
_start:
{
lean_object* v_exportedInfo_x3f_4356_; lean_object* v___y_4357_; lean_object* v___y_4358_; lean_object* v___y_4368_; lean_object* v___y_4369_; lean_object* v___y_4370_; uint8_t v___y_4371_; lean_object* v___x_4375_; lean_object* v_env_4376_; lean_object* v___x_4377_; 
v___x_4375_ = lean_st_ref_get(v___y_4353_);
v_env_4376_ = lean_ctor_get(v___x_4375_, 0);
lean_inc_ref(v_env_4376_);
lean_dec(v___x_4375_);
v___x_4377_ = lean_st_ref_get(v___y_4353_);
if (v_forceExpose_4348_ == 0)
{
lean_object* v_env_4378_; lean_object* v___x_4379_; uint8_t v_isModule_4380_; 
v_env_4378_ = lean_ctor_get(v___x_4377_, 0);
lean_inc_ref(v_env_4378_);
lean_dec(v___x_4377_);
v___x_4379_ = l_Lean_Environment_header(v_env_4376_);
lean_dec_ref(v_env_4376_);
v_isModule_4380_ = lean_ctor_get_uint8(v___x_4379_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_4379_);
if (v_isModule_4380_ == 0)
{
lean_dec_ref(v_env_4378_);
lean_dec(v_cls_4350_);
v_exportedInfo_x3f_4356_ = v___x_4349_;
v___y_4357_ = v___y_4352_;
v___y_4358_ = v___y_4353_;
goto v___jp_4355_;
}
else
{
uint8_t v_isExporting_4381_; lean_object* v___y_4383_; lean_object* v___y_4384_; 
v_isExporting_4381_ = lean_ctor_get_uint8(v_env_4378_, sizeof(void*)*13);
lean_dec_ref(v_env_4378_);
if (v_isExporting_4381_ == 0)
{
lean_object* v_toCold_4389_; lean_object* v_options_4390_; uint8_t v_hasTrace_4391_; 
lean_dec(v___x_4349_);
v_toCold_4389_ = lean_ctor_get(v___y_4352_, 0);
v_options_4390_ = lean_ctor_get(v_toCold_4389_, 2);
v_hasTrace_4391_ = lean_ctor_get_uint8(v_options_4390_, sizeof(void*)*1);
if (v_hasTrace_4391_ == 0)
{
lean_dec(v_cls_4350_);
v___y_4383_ = v___y_4352_;
v___y_4384_ = v___y_4353_;
goto v___jp_4382_;
}
else
{
lean_object* v_inheritedTraceOptions_4392_; lean_object* v___x_4393_; lean_object* v___x_4394_; uint8_t v___x_4395_; 
v_inheritedTraceOptions_4392_ = lean_ctor_get(v_toCold_4389_, 11);
v___x_4393_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0));
lean_inc(v_cls_4350_);
v___x_4394_ = l_Lean_Name_append(v___x_4393_, v_cls_4350_);
v___x_4395_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4392_, v_options_4390_, v___x_4394_);
lean_dec(v___x_4394_);
if (v___x_4395_ == 0)
{
lean_dec(v_cls_4350_);
v___y_4383_ = v___y_4352_;
v___y_4384_ = v___y_4353_;
goto v___jp_4382_;
}
else
{
lean_object* v_toConstantVal_4396_; lean_object* v_name_4397_; lean_object* v___x_4398_; lean_object* v___x_4399_; lean_object* v___x_4400_; lean_object* v___x_4401_; lean_object* v___x_4402_; lean_object* v___x_4403_; 
v_toConstantVal_4396_ = lean_ctor_get(v_defn_4351_, 0);
v_name_4397_ = lean_ctor_get(v_toConstantVal_4396_, 0);
v___x_4398_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1);
lean_inc(v_name_4397_);
v___x_4399_ = l_Lean_MessageData_ofName(v_name_4397_);
v___x_4400_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4400_, 0, v___x_4398_);
lean_ctor_set(v___x_4400_, 1, v___x_4399_);
v___x_4401_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3);
v___x_4402_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4402_, 0, v___x_4400_);
lean_ctor_set(v___x_4402_, 1, v___x_4401_);
v___x_4403_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4350_, v___x_4402_, v___y_4352_, v___y_4353_);
if (lean_obj_tag(v___x_4403_) == 0)
{
lean_dec_ref_known(v___x_4403_, 1);
v___y_4383_ = v___y_4352_;
v___y_4384_ = v___y_4353_;
goto v___jp_4382_;
}
else
{
lean_dec_ref(v_defn_4351_);
lean_dec_ref(v___f_4347_);
return v___x_4403_;
}
}
}
}
else
{
lean_dec(v_cls_4350_);
v_exportedInfo_x3f_4356_ = v___x_4349_;
v___y_4357_ = v___y_4352_;
v___y_4358_ = v___y_4353_;
goto v___jp_4355_;
}
v___jp_4382_:
{
lean_object* v_toConstantVal_4385_; uint8_t v_safety_4386_; uint8_t v___x_4387_; uint8_t v___x_4388_; 
v_toConstantVal_4385_ = lean_ctor_get(v_defn_4351_, 0);
v_safety_4386_ = lean_ctor_get_uint8(v_defn_4351_, sizeof(void*)*4);
v___x_4387_ = 1;
v___x_4388_ = l_Lean_instBEqDefinitionSafety_beq(v_safety_4386_, v___x_4387_);
if (v___x_4388_ == 0)
{
lean_inc_ref(v_toConstantVal_4385_);
v___y_4368_ = v___y_4384_;
v___y_4369_ = v___y_4383_;
v___y_4370_ = v_toConstantVal_4385_;
v___y_4371_ = v_isModule_4380_;
goto v___jp_4367_;
}
else
{
lean_inc_ref(v_toConstantVal_4385_);
v___y_4368_ = v___y_4384_;
v___y_4369_ = v___y_4383_;
v___y_4370_ = v_toConstantVal_4385_;
v___y_4371_ = v_isExporting_4381_;
goto v___jp_4367_;
}
}
}
}
else
{
lean_dec(v___x_4377_);
lean_dec_ref(v_env_4376_);
lean_dec(v_cls_4350_);
v_exportedInfo_x3f_4356_ = v___x_4349_;
v___y_4357_ = v___y_4352_;
v___y_4358_ = v___y_4353_;
goto v___jp_4355_;
}
v___jp_4355_:
{
lean_object* v_toConstantVal_4359_; lean_object* v_name_4360_; lean_object* v___x_4361_; uint8_t v___x_4362_; lean_object* v___x_4363_; lean_object* v___x_4364_; lean_object* v___x_4365_; lean_object* v___x_4366_; 
v_toConstantVal_4359_ = lean_ctor_get(v_defn_4351_, 0);
v_name_4360_ = lean_ctor_get(v_toConstantVal_4359_, 0);
lean_inc(v_name_4360_);
v___x_4361_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4361_, 0, v_defn_4351_);
v___x_4362_ = 0;
v___x_4363_ = lean_box(v___x_4362_);
v___x_4364_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4364_, 0, v___x_4361_);
lean_ctor_set(v___x_4364_, 1, v___x_4363_);
v___x_4365_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4365_, 0, v_name_4360_);
lean_ctor_set(v___x_4365_, 1, v___x_4364_);
lean_inc(v___y_4358_);
lean_inc_ref(v___y_4357_);
v___x_4366_ = lean_apply_5(v___f_4347_, v___x_4365_, v_exportedInfo_x3f_4356_, v___y_4357_, v___y_4358_, lean_box(0));
return v___x_4366_;
}
v___jp_4367_:
{
lean_object* v___x_4372_; lean_object* v___x_4373_; lean_object* v___x_4374_; 
v___x_4372_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4372_, 0, v___y_4370_);
lean_ctor_set_uint8(v___x_4372_, sizeof(void*)*1, v___y_4371_);
v___x_4373_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4373_, 0, v___x_4372_);
v___x_4374_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4374_, 0, v___x_4373_);
v_exportedInfo_x3f_4356_ = v___x_4374_;
v___y_4357_ = v___y_4369_;
v___y_4358_ = v___y_4368_;
goto v___jp_4355_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__11___boxed(lean_object* v___f_4404_, lean_object* v_forceExpose_4405_, lean_object* v___x_4406_, lean_object* v_cls_4407_, lean_object* v_defn_4408_, lean_object* v___y_4409_, lean_object* v___y_4410_, lean_object* v___y_4411_){
_start:
{
uint8_t v_forceExpose_boxed_4412_; lean_object* v_res_4413_; 
v_forceExpose_boxed_4412_ = lean_unbox(v_forceExpose_4405_);
v_res_4413_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__11(v___f_4404_, v_forceExpose_boxed_4412_, v___x_4406_, v_cls_4407_, v_defn_4408_, v___y_4409_, v___y_4410_);
lean_dec(v___y_4410_);
lean_dec_ref(v___y_4409_);
return v_res_4413_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__13(lean_object* v_val_4414_, lean_object* v___f_4415_, lean_object* v_____r_4416_, lean_object* v___y_4417_, lean_object* v___y_4418_){
_start:
{
lean_object* v_toConstantVal_4420_; uint8_t v___x_4421_; lean_object* v___x_4422_; lean_object* v___x_4423_; lean_object* v___x_4424_; lean_object* v___x_4425_; lean_object* v___x_4426_; 
v_toConstantVal_4420_ = lean_ctor_get(v_val_4414_, 0);
v___x_4421_ = 0;
lean_inc_ref(v_toConstantVal_4420_);
v___x_4422_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4422_, 0, v_toConstantVal_4420_);
lean_ctor_set_uint8(v___x_4422_, sizeof(void*)*1, v___x_4421_);
v___x_4423_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4423_, 0, v___x_4422_);
v___x_4424_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4424_, 0, v___x_4423_);
v___x_4425_ = lean_box(0);
lean_inc(v___y_4418_);
lean_inc_ref(v___y_4417_);
v___x_4426_ = lean_apply_5(v___f_4415_, v___x_4425_, v___x_4424_, v___y_4417_, v___y_4418_, lean_box(0));
return v___x_4426_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__13___boxed(lean_object* v_val_4427_, lean_object* v___f_4428_, lean_object* v_____r_4429_, lean_object* v___y_4430_, lean_object* v___y_4431_, lean_object* v___y_4432_){
_start:
{
lean_object* v_res_4433_; 
v_res_4433_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__13(v_val_4427_, v___f_4428_, v_____r_4429_, v___y_4430_, v___y_4431_);
lean_dec(v___y_4431_);
lean_dec_ref(v___y_4430_);
lean_dec_ref(v_val_4427_);
return v_res_4433_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__1(lean_object* v_x_4434_, lean_object* v_x_4435_){
_start:
{
if (lean_obj_tag(v_x_4435_) == 0)
{
return v_x_4434_;
}
else
{
lean_object* v_head_4436_; lean_object* v_tail_4437_; lean_object* v___x_4438_; 
v_head_4436_ = lean_ctor_get(v_x_4435_, 0);
lean_inc(v_head_4436_);
v_tail_4437_ = lean_ctor_get(v_x_4435_, 1);
lean_inc(v_tail_4437_);
lean_dec_ref_known(v_x_4435_, 2);
v___x_4438_ = l___private_Lean_AddDecl_0__Lean_registerNamePrefixes(v_x_4434_, v_head_4436_);
v_x_4434_ = v___x_4438_;
v_x_4435_ = v_tail_4437_;
goto _start;
}
}
}
static lean_object* _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0(void){
_start:
{
lean_object* v_cls_4440_; lean_object* v___x_4441_; lean_object* v___x_4442_; 
v_cls_4440_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_initFn___closed__1_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2_));
v___x_4441_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0));
v___x_4442_ = l_Lean_Name_append(v___x_4441_, v_cls_4440_);
return v___x_4442_;
}
}
static lean_object* _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__2(void){
_start:
{
lean_object* v___x_4444_; lean_object* v___x_4445_; 
v___x_4444_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__1));
v___x_4445_ = l_Lean_stringToMessageData(v___x_4444_);
return v___x_4445_;
}
}
static lean_object* _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__4(void){
_start:
{
lean_object* v___x_4447_; lean_object* v___x_4448_; 
v___x_4447_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__3));
v___x_4448_ = l_Lean_stringToMessageData(v___x_4447_);
return v___x_4448_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore(lean_object* v_decl_4449_, uint8_t v_forceExpose_4450_, lean_object* v_a_4451_, lean_object* v_a_4452_){
_start:
{
lean_object* v___y_4455_; lean_object* v___y_4456_; lean_object* v_a_4457_; lean_object* v___y_4468_; lean_object* v___y_4469_; lean_object* v_a_4470_; lean_object* v_toCold_4480_; lean_object* v_options_4481_; lean_object* v_inheritedTraceOptions_4482_; uint8_t v_hasTrace_4483_; lean_object* v___y_4485_; uint8_t v___y_4486_; lean_object* v___y_4487_; lean_object* v___y_4488_; lean_object* v___y_4489_; lean_object* v___y_4490_; lean_object* v___y_4491_; lean_object* v___y_4492_; lean_object* v___y_4493_; lean_object* v___y_4494_; lean_object* v___y_4495_; lean_object* v___y_4496_; lean_object* v___y_4568_; lean_object* v___y_4569_; lean_object* v___y_4570_; lean_object* v___y_4571_; lean_object* v___y_4572_; uint8_t v___y_4573_; lean_object* v___y_4574_; lean_object* v___y_4575_; lean_object* v___y_4598_; lean_object* v___y_4599_; uint8_t v___y_4600_; lean_object* v_exportedInfo_x3f_4601_; lean_object* v___y_4602_; lean_object* v___y_4603_; lean_object* v___y_4613_; lean_object* v___y_4614_; uint8_t v___y_4615_; lean_object* v___y_4616_; lean_object* v___y_4617_; lean_object* v___y_4620_; lean_object* v___y_4621_; uint8_t v___y_4622_; lean_object* v___y_4623_; lean_object* v___y_4624_; lean_object* v_cls_4626_; lean_object* v___y_4628_; lean_object* v_options_4629_; lean_object* v_inheritedTraceOptions_4630_; lean_object* v___y_4631_; 
v_toCold_4480_ = lean_ctor_get(v_a_4451_, 0);
v_options_4481_ = lean_ctor_get(v_toCold_4480_, 2);
v_inheritedTraceOptions_4482_ = lean_ctor_get(v_toCold_4480_, 11);
v_hasTrace_4483_ = lean_ctor_get_uint8(v_options_4481_, sizeof(void*)*1);
v_cls_4626_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_initFn___closed__1_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2_));
if (v_hasTrace_4483_ == 0)
{
lean_object* v___x_4638_; lean_object* v_env_4639_; lean_object* v_nextMacroScope_4640_; lean_object* v_ngen_4641_; lean_object* v_auxDeclNGen_4642_; lean_object* v_traceState_4643_; lean_object* v_recordedDeps_4644_; lean_object* v_messages_4645_; lean_object* v_infoState_4646_; lean_object* v_snapshotTasks_4647_; lean_object* v___x_4649_; uint8_t v_isShared_4650_; uint8_t v_isSharedCheck_4848_; 
v___x_4638_ = lean_st_ref_take(v_a_4452_);
v_env_4639_ = lean_ctor_get(v___x_4638_, 0);
v_nextMacroScope_4640_ = lean_ctor_get(v___x_4638_, 1);
v_ngen_4641_ = lean_ctor_get(v___x_4638_, 2);
v_auxDeclNGen_4642_ = lean_ctor_get(v___x_4638_, 3);
v_traceState_4643_ = lean_ctor_get(v___x_4638_, 4);
v_recordedDeps_4644_ = lean_ctor_get(v___x_4638_, 6);
v_messages_4645_ = lean_ctor_get(v___x_4638_, 7);
v_infoState_4646_ = lean_ctor_get(v___x_4638_, 8);
v_snapshotTasks_4647_ = lean_ctor_get(v___x_4638_, 9);
v_isSharedCheck_4848_ = !lean_is_exclusive(v___x_4638_);
if (v_isSharedCheck_4848_ == 0)
{
lean_object* v_unused_4849_; 
v_unused_4849_ = lean_ctor_get(v___x_4638_, 5);
lean_dec(v_unused_4849_);
v___x_4649_ = v___x_4638_;
v_isShared_4650_ = v_isSharedCheck_4848_;
goto v_resetjp_4648_;
}
else
{
lean_inc(v_snapshotTasks_4647_);
lean_inc(v_infoState_4646_);
lean_inc(v_messages_4645_);
lean_inc(v_recordedDeps_4644_);
lean_inc(v_traceState_4643_);
lean_inc(v_auxDeclNGen_4642_);
lean_inc(v_ngen_4641_);
lean_inc(v_nextMacroScope_4640_);
lean_inc(v_env_4639_);
lean_dec(v___x_4638_);
v___x_4649_ = lean_box(0);
v_isShared_4650_ = v_isSharedCheck_4848_;
goto v_resetjp_4648_;
}
v_resetjp_4648_:
{
lean_object* v___x_4651_; lean_object* v___x_4652_; lean_object* v___x_4653_; lean_object* v___x_4655_; 
lean_inc(v_decl_4449_);
v___x_4651_ = l_Lean_Declaration_getNames(v_decl_4449_);
v___x_4652_ = l_List_foldl___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__1(v_env_4639_, v___x_4651_);
v___x_4653_ = lean_obj_once(&l_Lean_snapshotEnvLinterOptions___closed__2, &l_Lean_snapshotEnvLinterOptions___closed__2_once, _init_l_Lean_snapshotEnvLinterOptions___closed__2);
if (v_isShared_4650_ == 0)
{
lean_ctor_set(v___x_4649_, 5, v___x_4653_);
lean_ctor_set(v___x_4649_, 0, v___x_4652_);
v___x_4655_ = v___x_4649_;
goto v_reusejp_4654_;
}
else
{
lean_object* v_reuseFailAlloc_4847_; 
v_reuseFailAlloc_4847_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4847_, 0, v___x_4652_);
lean_ctor_set(v_reuseFailAlloc_4847_, 1, v_nextMacroScope_4640_);
lean_ctor_set(v_reuseFailAlloc_4847_, 2, v_ngen_4641_);
lean_ctor_set(v_reuseFailAlloc_4847_, 3, v_auxDeclNGen_4642_);
lean_ctor_set(v_reuseFailAlloc_4847_, 4, v_traceState_4643_);
lean_ctor_set(v_reuseFailAlloc_4847_, 5, v___x_4653_);
lean_ctor_set(v_reuseFailAlloc_4847_, 6, v_recordedDeps_4644_);
lean_ctor_set(v_reuseFailAlloc_4847_, 7, v_messages_4645_);
lean_ctor_set(v_reuseFailAlloc_4847_, 8, v_infoState_4646_);
lean_ctor_set(v_reuseFailAlloc_4847_, 9, v_snapshotTasks_4647_);
v___x_4655_ = v_reuseFailAlloc_4847_;
goto v_reusejp_4654_;
}
v_reusejp_4654_:
{
lean_object* v___x_4656_; lean_object* v___x_4657_; lean_object* v___y_4659_; lean_object* v___y_4660_; lean_object* v___y_4661_; uint8_t v___y_4662_; lean_object* v___y_4663_; lean_object* v___y_4664_; lean_object* v_fst_4723_; lean_object* v_fst_4724_; uint8_t v_snd_4725_; lean_object* v_exportedInfo_x3f_4726_; lean_object* v___y_4727_; lean_object* v___y_4728_; lean_object* v___y_4738_; lean_object* v_exportedInfo_x3f_4739_; lean_object* v___y_4740_; lean_object* v___y_4741_; lean_object* v___y_4747_; lean_object* v___y_4748_; lean_object* v___y_4749_; lean_object* v___y_4750_; uint8_t v___y_4751_; uint8_t v___y_4756_; lean_object* v___y_4757_; lean_object* v_toConstantVal_4758_; uint8_t v_safety_4759_; lean_object* v___y_4760_; lean_object* v___y_4761_; uint8_t v___y_4765_; lean_object* v___y_4766_; lean_object* v___y_4767_; lean_object* v___y_4768_; lean_object* v_defn_4772_; lean_object* v___y_4773_; lean_object* v___y_4774_; 
v___x_4656_ = lean_st_ref_put(v_a_4452_, v___x_4655_);
v___x_4657_ = lean_box(0);
switch(lean_obj_tag(v_decl_4449_))
{
case 2:
{
lean_object* v_val_4797_; lean_object* v_exportedInfo_x3f_4799_; lean_object* v___y_4800_; lean_object* v___y_4801_; lean_object* v___x_4806_; 
v_val_4797_ = lean_ctor_get(v_decl_4449_, 0);
v___x_4806_ = lean_st_ref_get(v_a_4452_);
if (v_forceExpose_4450_ == 0)
{
lean_object* v_env_4807_; lean_object* v___x_4808_; uint8_t v_isModule_4809_; 
v_env_4807_ = lean_ctor_get(v___x_4806_, 0);
lean_inc_ref(v_env_4807_);
lean_dec(v___x_4806_);
v___x_4808_ = l_Lean_Environment_header(v_env_4807_);
lean_dec_ref(v_env_4807_);
v_isModule_4809_ = lean_ctor_get_uint8(v___x_4808_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_4808_);
if (v_isModule_4809_ == 0)
{
v_exportedInfo_x3f_4799_ = v___x_4657_;
v___y_4800_ = v_a_4451_;
v___y_4801_ = v_a_4452_;
goto v___jp_4798_;
}
else
{
lean_object* v_toConstantVal_4810_; lean_object* v___x_4811_; lean_object* v___x_4812_; lean_object* v___x_4813_; 
v_toConstantVal_4810_ = lean_ctor_get(v_val_4797_, 0);
lean_inc_ref(v_toConstantVal_4810_);
v___x_4811_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4811_, 0, v_toConstantVal_4810_);
lean_ctor_set_uint8(v___x_4811_, sizeof(void*)*1, v_hasTrace_4483_);
v___x_4812_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4812_, 0, v___x_4811_);
v___x_4813_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4813_, 0, v___x_4812_);
v_exportedInfo_x3f_4799_ = v___x_4813_;
v___y_4800_ = v_a_4451_;
v___y_4801_ = v_a_4452_;
goto v___jp_4798_;
}
}
else
{
lean_dec(v___x_4806_);
v_exportedInfo_x3f_4799_ = v___x_4657_;
v___y_4800_ = v_a_4451_;
v___y_4801_ = v_a_4452_;
goto v___jp_4798_;
}
v___jp_4798_:
{
lean_object* v_toConstantVal_4802_; lean_object* v_name_4803_; lean_object* v___x_4804_; uint8_t v___x_4805_; 
v_toConstantVal_4802_ = lean_ctor_get(v_val_4797_, 0);
v_name_4803_ = lean_ctor_get(v_toConstantVal_4802_, 0);
lean_inc_ref(v_val_4797_);
v___x_4804_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_4804_, 0, v_val_4797_);
v___x_4805_ = 1;
lean_inc(v_name_4803_);
v_fst_4723_ = v_name_4803_;
v_fst_4724_ = v___x_4804_;
v_snd_4725_ = v___x_4805_;
v_exportedInfo_x3f_4726_ = v_exportedInfo_x3f_4799_;
v___y_4727_ = v___y_4800_;
v___y_4728_ = v___y_4801_;
goto v___jp_4722_;
}
}
case 1:
{
lean_object* v_val_4814_; 
v_val_4814_ = lean_ctor_get(v_decl_4449_, 0);
lean_inc_ref(v_val_4814_);
v_defn_4772_ = v_val_4814_;
v___y_4773_ = v_a_4451_;
v___y_4774_ = v_a_4452_;
goto v___jp_4771_;
}
case 5:
{
lean_object* v_defns_4815_; 
v_defns_4815_ = lean_ctor_get(v_decl_4449_, 0);
if (lean_obj_tag(v_defns_4815_) == 1)
{
lean_object* v_tail_4816_; 
v_tail_4816_ = lean_ctor_get(v_defns_4815_, 1);
if (lean_obj_tag(v_tail_4816_) == 0)
{
lean_object* v_head_4817_; 
v_head_4817_ = lean_ctor_get(v_defns_4815_, 0);
lean_inc(v_head_4817_);
v_defn_4772_ = v_head_4817_;
v___y_4773_ = v_a_4451_;
v___y_4774_ = v_a_4452_;
goto v___jp_4771_;
}
else
{
lean_object* v___x_4818_; 
v___x_4818_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_4449_, v_a_4451_, v_a_4452_);
return v___x_4818_;
}
}
else
{
lean_object* v___x_4819_; 
v___x_4819_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_4449_, v_a_4451_, v_a_4452_);
return v___x_4819_;
}
}
case 3:
{
lean_object* v_val_4820_; lean_object* v_exportedInfo_x3f_4822_; lean_object* v___y_4823_; lean_object* v___y_4824_; lean_object* v___x_4829_; lean_object* v_env_4830_; lean_object* v___x_4831_; 
v_val_4820_ = lean_ctor_get(v_decl_4449_, 0);
v___x_4829_ = lean_st_ref_get(v_a_4452_);
v_env_4830_ = lean_ctor_get(v___x_4829_, 0);
lean_inc_ref(v_env_4830_);
lean_dec(v___x_4829_);
v___x_4831_ = lean_st_ref_get(v_a_4452_);
if (v_forceExpose_4450_ == 0)
{
lean_object* v_env_4832_; lean_object* v___x_4833_; uint8_t v_isModule_4834_; 
v_env_4832_ = lean_ctor_get(v___x_4831_, 0);
lean_inc_ref(v_env_4832_);
lean_dec(v___x_4831_);
v___x_4833_ = l_Lean_Environment_header(v_env_4830_);
lean_dec_ref(v_env_4830_);
v_isModule_4834_ = lean_ctor_get_uint8(v___x_4833_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_4833_);
if (v_isModule_4834_ == 0)
{
lean_dec_ref(v_env_4832_);
v_exportedInfo_x3f_4822_ = v___x_4657_;
v___y_4823_ = v_a_4451_;
v___y_4824_ = v_a_4452_;
goto v___jp_4821_;
}
else
{
uint8_t v_isExporting_4835_; 
v_isExporting_4835_ = lean_ctor_get_uint8(v_env_4832_, sizeof(void*)*13);
lean_dec_ref(v_env_4832_);
if (v_isExporting_4835_ == 0)
{
lean_object* v_toConstantVal_4836_; uint8_t v_isUnsafe_4837_; lean_object* v___x_4838_; lean_object* v___x_4839_; lean_object* v___x_4840_; 
v_toConstantVal_4836_ = lean_ctor_get(v_val_4820_, 0);
v_isUnsafe_4837_ = lean_ctor_get_uint8(v_val_4820_, sizeof(void*)*3);
lean_inc_ref(v_toConstantVal_4836_);
v___x_4838_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4838_, 0, v_toConstantVal_4836_);
lean_ctor_set_uint8(v___x_4838_, sizeof(void*)*1, v_isUnsafe_4837_);
v___x_4839_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4839_, 0, v___x_4838_);
v___x_4840_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4840_, 0, v___x_4839_);
v_exportedInfo_x3f_4822_ = v___x_4840_;
v___y_4823_ = v_a_4451_;
v___y_4824_ = v_a_4452_;
goto v___jp_4821_;
}
else
{
v_exportedInfo_x3f_4822_ = v___x_4657_;
v___y_4823_ = v_a_4451_;
v___y_4824_ = v_a_4452_;
goto v___jp_4821_;
}
}
}
else
{
lean_dec(v___x_4831_);
lean_dec_ref(v_env_4830_);
v_exportedInfo_x3f_4822_ = v___x_4657_;
v___y_4823_ = v_a_4451_;
v___y_4824_ = v_a_4452_;
goto v___jp_4821_;
}
v___jp_4821_:
{
lean_object* v_toConstantVal_4825_; lean_object* v_name_4826_; lean_object* v___x_4827_; uint8_t v___x_4828_; 
v_toConstantVal_4825_ = lean_ctor_get(v_val_4820_, 0);
v_name_4826_ = lean_ctor_get(v_toConstantVal_4825_, 0);
lean_inc_ref(v_val_4820_);
v___x_4827_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4827_, 0, v_val_4820_);
v___x_4828_ = 3;
lean_inc(v_name_4826_);
v_fst_4723_ = v_name_4826_;
v_fst_4724_ = v___x_4827_;
v_snd_4725_ = v___x_4828_;
v_exportedInfo_x3f_4726_ = v_exportedInfo_x3f_4822_;
v___y_4727_ = v___y_4823_;
v___y_4728_ = v___y_4824_;
goto v___jp_4722_;
}
}
case 0:
{
lean_object* v_val_4841_; lean_object* v_toConstantVal_4842_; lean_object* v_name_4843_; lean_object* v___x_4844_; uint8_t v___x_4845_; 
v_val_4841_ = lean_ctor_get(v_decl_4449_, 0);
v_toConstantVal_4842_ = lean_ctor_get(v_val_4841_, 0);
v_name_4843_ = lean_ctor_get(v_toConstantVal_4842_, 0);
lean_inc_ref(v_val_4841_);
v___x_4844_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4844_, 0, v_val_4841_);
v___x_4845_ = 2;
lean_inc(v_name_4843_);
v_fst_4723_ = v_name_4843_;
v_fst_4724_ = v___x_4844_;
v_snd_4725_ = v___x_4845_;
v_exportedInfo_x3f_4726_ = v___x_4657_;
v___y_4727_ = v_a_4451_;
v___y_4728_ = v_a_4452_;
goto v___jp_4722_;
}
default: 
{
lean_object* v___x_4846_; 
v___x_4846_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_4449_, v_a_4451_, v_a_4452_);
return v___x_4846_;
}
}
v___jp_4658_:
{
lean_object* v___x_4665_; uint8_t v___x_4666_; 
lean_inc(v_decl_4449_);
v___x_4665_ = l_Lean_Declaration_getTopLevelNames(v_decl_4449_);
v___x_4666_ = l_List_all___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__2(v___x_4665_);
lean_dec(v___x_4665_);
if (v___x_4666_ == 0)
{
if (lean_obj_tag(v___y_4661_) == 0)
{
lean_object* v_toCold_4667_; lean_object* v_options_4668_; uint8_t v_hasTrace_4669_; 
v_toCold_4667_ = lean_ctor_get(v___y_4663_, 0);
v_options_4668_ = lean_ctor_get(v_toCold_4667_, 2);
v_hasTrace_4669_ = lean_ctor_get_uint8(v_options_4668_, sizeof(void*)*1);
if (v_hasTrace_4669_ == 0)
{
v___y_4620_ = v___y_4659_;
v___y_4621_ = v___y_4660_;
v___y_4622_ = v___y_4662_;
v___y_4623_ = v___y_4663_;
v___y_4624_ = v___y_4664_;
goto v___jp_4619_;
}
else
{
lean_object* v_inheritedTraceOptions_4670_; lean_object* v___x_4671_; uint8_t v___x_4672_; 
v_inheritedTraceOptions_4670_ = lean_ctor_get(v_toCold_4667_, 11);
v___x_4671_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0, &l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0);
v___x_4672_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4670_, v_options_4668_, v___x_4671_);
if (v___x_4672_ == 0)
{
v___y_4620_ = v___y_4659_;
v___y_4621_ = v___y_4660_;
v___y_4622_ = v___y_4662_;
v___y_4623_ = v___y_4663_;
v___y_4624_ = v___y_4664_;
goto v___jp_4619_;
}
else
{
lean_object* v___x_4673_; lean_object* v___x_4674_; 
v___x_4673_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3);
v___x_4674_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4626_, v___x_4673_, v___y_4663_, v___y_4664_);
if (lean_obj_tag(v___x_4674_) == 0)
{
lean_dec_ref_known(v___x_4674_, 1);
v___y_4620_ = v___y_4659_;
v___y_4621_ = v___y_4660_;
v___y_4622_ = v___y_4662_;
v___y_4623_ = v___y_4663_;
v___y_4624_ = v___y_4664_;
goto v___jp_4619_;
}
else
{
lean_dec(v___y_4660_);
lean_dec_ref(v___y_4659_);
lean_dec(v_decl_4449_);
return v___x_4674_;
}
}
}
}
else
{
lean_object* v___x_4675_; lean_object* v_env_4676_; lean_object* v___x_4677_; lean_object* v___x_4678_; uint8_t v___x_4679_; lean_object* v___x_4680_; 
v___x_4675_ = lean_st_ref_get(v___y_4664_);
v_env_4676_ = lean_ctor_get(v___x_4675_, 0);
lean_inc_ref(v_env_4676_);
lean_dec(v___x_4675_);
v___x_4677_ = l___private_Lean_OriginalConstKind_0__Lean_privateConstKindsExt;
v___x_4678_ = lean_box(1);
v___x_4679_ = 0;
lean_inc(v___y_4660_);
v___x_4680_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v___x_4677_, v_env_4676_, v___y_4660_, v___x_4678_, v___x_4679_);
lean_dec_ref(v_env_4676_);
if (lean_obj_tag(v___x_4680_) == 0)
{
lean_object* v___x_4681_; lean_object* v_env_4682_; lean_object* v_nextMacroScope_4683_; lean_object* v_ngen_4684_; lean_object* v_auxDeclNGen_4685_; lean_object* v_traceState_4686_; lean_object* v_recordedDeps_4687_; lean_object* v_messages_4688_; lean_object* v_infoState_4689_; lean_object* v_snapshotTasks_4690_; lean_object* v___x_4692_; uint8_t v_isShared_4693_; uint8_t v_isSharedCheck_4700_; 
v___x_4681_ = lean_st_ref_take(v___y_4664_);
v_env_4682_ = lean_ctor_get(v___x_4681_, 0);
v_nextMacroScope_4683_ = lean_ctor_get(v___x_4681_, 1);
v_ngen_4684_ = lean_ctor_get(v___x_4681_, 2);
v_auxDeclNGen_4685_ = lean_ctor_get(v___x_4681_, 3);
v_traceState_4686_ = lean_ctor_get(v___x_4681_, 4);
v_recordedDeps_4687_ = lean_ctor_get(v___x_4681_, 6);
v_messages_4688_ = lean_ctor_get(v___x_4681_, 7);
v_infoState_4689_ = lean_ctor_get(v___x_4681_, 8);
v_snapshotTasks_4690_ = lean_ctor_get(v___x_4681_, 9);
v_isSharedCheck_4700_ = !lean_is_exclusive(v___x_4681_);
if (v_isSharedCheck_4700_ == 0)
{
lean_object* v_unused_4701_; 
v_unused_4701_ = lean_ctor_get(v___x_4681_, 5);
lean_dec(v_unused_4701_);
v___x_4692_ = v___x_4681_;
v_isShared_4693_ = v_isSharedCheck_4700_;
goto v_resetjp_4691_;
}
else
{
lean_inc(v_snapshotTasks_4690_);
lean_inc(v_infoState_4689_);
lean_inc(v_messages_4688_);
lean_inc(v_recordedDeps_4687_);
lean_inc(v_traceState_4686_);
lean_inc(v_auxDeclNGen_4685_);
lean_inc(v_ngen_4684_);
lean_inc(v_nextMacroScope_4683_);
lean_inc(v_env_4682_);
lean_dec(v___x_4681_);
v___x_4692_ = lean_box(0);
v_isShared_4693_ = v_isSharedCheck_4700_;
goto v_resetjp_4691_;
}
v_resetjp_4691_:
{
lean_object* v___x_4694_; lean_object* v___x_4695_; lean_object* v___x_4697_; 
v___x_4694_ = lean_box(v___y_4662_);
lean_inc(v___y_4660_);
v___x_4695_ = l_Lean_MapDeclarationExtension_insert___redArg(v___x_4677_, v_env_4682_, v___y_4660_, v___x_4694_, v___x_4666_);
if (v_isShared_4693_ == 0)
{
lean_ctor_set(v___x_4692_, 5, v___x_4653_);
lean_ctor_set(v___x_4692_, 0, v___x_4695_);
v___x_4697_ = v___x_4692_;
goto v_reusejp_4696_;
}
else
{
lean_object* v_reuseFailAlloc_4699_; 
v_reuseFailAlloc_4699_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4699_, 0, v___x_4695_);
lean_ctor_set(v_reuseFailAlloc_4699_, 1, v_nextMacroScope_4683_);
lean_ctor_set(v_reuseFailAlloc_4699_, 2, v_ngen_4684_);
lean_ctor_set(v_reuseFailAlloc_4699_, 3, v_auxDeclNGen_4685_);
lean_ctor_set(v_reuseFailAlloc_4699_, 4, v_traceState_4686_);
lean_ctor_set(v_reuseFailAlloc_4699_, 5, v___x_4653_);
lean_ctor_set(v_reuseFailAlloc_4699_, 6, v_recordedDeps_4687_);
lean_ctor_set(v_reuseFailAlloc_4699_, 7, v_messages_4688_);
lean_ctor_set(v_reuseFailAlloc_4699_, 8, v_infoState_4689_);
lean_ctor_set(v_reuseFailAlloc_4699_, 9, v_snapshotTasks_4690_);
v___x_4697_ = v_reuseFailAlloc_4699_;
goto v_reusejp_4696_;
}
v_reusejp_4696_:
{
lean_object* v___x_4698_; 
v___x_4698_ = lean_st_ref_put(v___y_4664_, v___x_4697_);
v___y_4598_ = v___y_4659_;
v___y_4599_ = v___y_4660_;
v___y_4600_ = v___y_4662_;
v_exportedInfo_x3f_4601_ = v___y_4661_;
v___y_4602_ = v___y_4663_;
v___y_4603_ = v___y_4664_;
goto v___jp_4597_;
}
}
}
else
{
lean_dec_ref_known(v___x_4680_, 1);
v___y_4598_ = v___y_4659_;
v___y_4599_ = v___y_4660_;
v___y_4600_ = v___y_4662_;
v_exportedInfo_x3f_4601_ = v___y_4661_;
v___y_4602_ = v___y_4663_;
v___y_4603_ = v___y_4664_;
goto v___jp_4597_;
}
}
}
else
{
lean_object* v___x_4702_; lean_object* v___x_4703_; lean_object* v_a_4704_; uint8_t v___x_4705_; 
lean_dec(v___y_4661_);
v___x_4702_ = l_Lean_ResolveName_backward_privateInPublic;
v___x_4703_ = l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3___redArg(v___x_4702_, v___y_4663_);
v_a_4704_ = lean_ctor_get(v___x_4703_, 0);
lean_inc(v_a_4704_);
lean_dec_ref(v___x_4703_);
v___x_4705_ = lean_unbox(v_a_4704_);
lean_dec(v_a_4704_);
if (v___x_4705_ == 0)
{
lean_object* v_toCold_4706_; lean_object* v_options_4707_; uint8_t v_hasTrace_4708_; 
v_toCold_4706_ = lean_ctor_get(v___y_4663_, 0);
v_options_4707_ = lean_ctor_get(v_toCold_4706_, 2);
v_hasTrace_4708_ = lean_ctor_get_uint8(v_options_4707_, sizeof(void*)*1);
if (v_hasTrace_4708_ == 0)
{
v___y_4598_ = v___y_4659_;
v___y_4599_ = v___y_4660_;
v___y_4600_ = v___y_4662_;
v_exportedInfo_x3f_4601_ = v___x_4657_;
v___y_4602_ = v___y_4663_;
v___y_4603_ = v___y_4664_;
goto v___jp_4597_;
}
else
{
lean_object* v_inheritedTraceOptions_4709_; lean_object* v___x_4710_; uint8_t v___x_4711_; 
v_inheritedTraceOptions_4709_ = lean_ctor_get(v_toCold_4706_, 11);
v___x_4710_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0, &l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0);
v___x_4711_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4709_, v_options_4707_, v___x_4710_);
if (v___x_4711_ == 0)
{
v___y_4598_ = v___y_4659_;
v___y_4599_ = v___y_4660_;
v___y_4600_ = v___y_4662_;
v_exportedInfo_x3f_4601_ = v___x_4657_;
v___y_4602_ = v___y_4663_;
v___y_4603_ = v___y_4664_;
goto v___jp_4597_;
}
else
{
lean_object* v___x_4712_; lean_object* v___x_4713_; 
v___x_4712_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5);
v___x_4713_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4626_, v___x_4712_, v___y_4663_, v___y_4664_);
if (lean_obj_tag(v___x_4713_) == 0)
{
lean_dec_ref_known(v___x_4713_, 1);
v___y_4598_ = v___y_4659_;
v___y_4599_ = v___y_4660_;
v___y_4600_ = v___y_4662_;
v_exportedInfo_x3f_4601_ = v___x_4657_;
v___y_4602_ = v___y_4663_;
v___y_4603_ = v___y_4664_;
goto v___jp_4597_;
}
else
{
lean_dec(v___y_4660_);
lean_dec_ref(v___y_4659_);
lean_dec(v_decl_4449_);
return v___x_4713_;
}
}
}
}
else
{
lean_object* v_toCold_4714_; lean_object* v_options_4715_; uint8_t v_hasTrace_4716_; 
v_toCold_4714_ = lean_ctor_get(v___y_4663_, 0);
v_options_4715_ = lean_ctor_get(v_toCold_4714_, 2);
v_hasTrace_4716_ = lean_ctor_get_uint8(v_options_4715_, sizeof(void*)*1);
if (v_hasTrace_4716_ == 0)
{
v___y_4613_ = v___y_4659_;
v___y_4614_ = v___y_4660_;
v___y_4615_ = v___y_4662_;
v___y_4616_ = v___y_4663_;
v___y_4617_ = v___y_4664_;
goto v___jp_4612_;
}
else
{
lean_object* v_inheritedTraceOptions_4717_; lean_object* v___x_4718_; uint8_t v___x_4719_; 
v_inheritedTraceOptions_4717_ = lean_ctor_get(v_toCold_4714_, 11);
v___x_4718_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0, &l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0);
v___x_4719_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4717_, v_options_4715_, v___x_4718_);
if (v___x_4719_ == 0)
{
v___y_4613_ = v___y_4659_;
v___y_4614_ = v___y_4660_;
v___y_4615_ = v___y_4662_;
v___y_4616_ = v___y_4663_;
v___y_4617_ = v___y_4664_;
goto v___jp_4612_;
}
else
{
lean_object* v___x_4720_; lean_object* v___x_4721_; 
v___x_4720_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7);
v___x_4721_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4626_, v___x_4720_, v___y_4663_, v___y_4664_);
if (lean_obj_tag(v___x_4721_) == 0)
{
lean_dec_ref_known(v___x_4721_, 1);
v___y_4613_ = v___y_4659_;
v___y_4614_ = v___y_4660_;
v___y_4615_ = v___y_4662_;
v___y_4616_ = v___y_4663_;
v___y_4617_ = v___y_4664_;
goto v___jp_4612_;
}
else
{
lean_dec(v___y_4660_);
lean_dec_ref(v___y_4659_);
lean_dec(v_decl_4449_);
return v___x_4721_;
}
}
}
}
}
}
v___jp_4722_:
{
lean_object* v___x_4729_; lean_object* v_env_4730_; uint8_t v___x_4731_; 
v___x_4729_ = lean_st_ref_get(v___y_4728_);
v_env_4730_ = lean_ctor_get(v___x_4729_, 0);
lean_inc_ref(v_env_4730_);
lean_dec(v___x_4729_);
v___x_4731_ = l_Lean_Environment_containsOnBranch(v_env_4730_, v_fst_4723_);
lean_dec_ref(v_env_4730_);
if (v___x_4731_ == 0)
{
v___y_4659_ = v_fst_4724_;
v___y_4660_ = v_fst_4723_;
v___y_4661_ = v_exportedInfo_x3f_4726_;
v___y_4662_ = v_snd_4725_;
v___y_4663_ = v___y_4727_;
v___y_4664_ = v___y_4728_;
goto v___jp_4658_;
}
else
{
lean_object* v___x_4732_; lean_object* v_env_4733_; lean_object* v___x_4734_; lean_object* v___x_4735_; lean_object* v___x_4736_; 
lean_dec(v_exportedInfo_x3f_4726_);
lean_dec_ref(v_fst_4724_);
lean_dec(v_decl_4449_);
v___x_4732_ = lean_st_ref_get(v___y_4728_);
v_env_4733_ = lean_ctor_get(v___x_4732_, 0);
lean_inc_ref(v_env_4733_);
lean_dec(v___x_4732_);
v___x_4734_ = lean_elab_environment_to_kernel_env(v_env_4733_);
lean_dec_ref(v_env_4733_);
v___x_4735_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4735_, 0, v___x_4734_);
lean_ctor_set(v___x_4735_, 1, v_fst_4723_);
v___x_4736_ = l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0___redArg(v___x_4735_, v___y_4727_, v___y_4728_);
return v___x_4736_;
}
}
v___jp_4737_:
{
lean_object* v_toConstantVal_4742_; lean_object* v_name_4743_; lean_object* v___x_4744_; uint8_t v___x_4745_; 
v_toConstantVal_4742_ = lean_ctor_get(v___y_4738_, 0);
v_name_4743_ = lean_ctor_get(v_toConstantVal_4742_, 0);
lean_inc(v_name_4743_);
v___x_4744_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4744_, 0, v___y_4738_);
v___x_4745_ = 0;
v_fst_4723_ = v_name_4743_;
v_fst_4724_ = v___x_4744_;
v_snd_4725_ = v___x_4745_;
v_exportedInfo_x3f_4726_ = v_exportedInfo_x3f_4739_;
v___y_4727_ = v___y_4740_;
v___y_4728_ = v___y_4741_;
goto v___jp_4722_;
}
v___jp_4746_:
{
lean_object* v___x_4752_; lean_object* v___x_4753_; lean_object* v___x_4754_; 
v___x_4752_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4752_, 0, v___y_4747_);
lean_ctor_set_uint8(v___x_4752_, sizeof(void*)*1, v___y_4751_);
v___x_4753_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4753_, 0, v___x_4752_);
v___x_4754_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4754_, 0, v___x_4753_);
v___y_4738_ = v___y_4750_;
v_exportedInfo_x3f_4739_ = v___x_4754_;
v___y_4740_ = v___y_4748_;
v___y_4741_ = v___y_4749_;
goto v___jp_4737_;
}
v___jp_4755_:
{
uint8_t v___x_4762_; uint8_t v___x_4763_; 
v___x_4762_ = 1;
v___x_4763_ = l_Lean_instBEqDefinitionSafety_beq(v_safety_4759_, v___x_4762_);
if (v___x_4763_ == 0)
{
v___y_4747_ = v_toConstantVal_4758_;
v___y_4748_ = v___y_4760_;
v___y_4749_ = v___y_4761_;
v___y_4750_ = v___y_4757_;
v___y_4751_ = v___y_4756_;
goto v___jp_4746_;
}
else
{
v___y_4747_ = v_toConstantVal_4758_;
v___y_4748_ = v___y_4760_;
v___y_4749_ = v___y_4761_;
v___y_4750_ = v___y_4757_;
v___y_4751_ = v_hasTrace_4483_;
goto v___jp_4746_;
}
}
v___jp_4764_:
{
lean_object* v_toConstantVal_4769_; uint8_t v_safety_4770_; 
v_toConstantVal_4769_ = lean_ctor_get(v___y_4766_, 0);
lean_inc_ref(v_toConstantVal_4769_);
v_safety_4770_ = lean_ctor_get_uint8(v___y_4766_, sizeof(void*)*4);
v___y_4756_ = v___y_4765_;
v___y_4757_ = v___y_4766_;
v_toConstantVal_4758_ = v_toConstantVal_4769_;
v_safety_4759_ = v_safety_4770_;
v___y_4760_ = v___y_4767_;
v___y_4761_ = v___y_4768_;
goto v___jp_4755_;
}
v___jp_4771_:
{
lean_object* v___x_4775_; lean_object* v_env_4776_; lean_object* v___x_4777_; 
v___x_4775_ = lean_st_ref_get(v___y_4774_);
v_env_4776_ = lean_ctor_get(v___x_4775_, 0);
lean_inc_ref(v_env_4776_);
lean_dec(v___x_4775_);
v___x_4777_ = lean_st_ref_get(v___y_4774_);
if (v_forceExpose_4450_ == 0)
{
lean_object* v_env_4778_; lean_object* v___x_4779_; uint8_t v_isModule_4780_; 
v_env_4778_ = lean_ctor_get(v___x_4777_, 0);
lean_inc_ref(v_env_4778_);
lean_dec(v___x_4777_);
v___x_4779_ = l_Lean_Environment_header(v_env_4776_);
lean_dec_ref(v_env_4776_);
v_isModule_4780_ = lean_ctor_get_uint8(v___x_4779_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_4779_);
if (v_isModule_4780_ == 0)
{
lean_dec_ref(v_env_4778_);
v___y_4738_ = v_defn_4772_;
v_exportedInfo_x3f_4739_ = v___x_4657_;
v___y_4740_ = v___y_4773_;
v___y_4741_ = v___y_4774_;
goto v___jp_4737_;
}
else
{
uint8_t v_isExporting_4781_; 
v_isExporting_4781_ = lean_ctor_get_uint8(v_env_4778_, sizeof(void*)*13);
lean_dec_ref(v_env_4778_);
if (v_isExporting_4781_ == 0)
{
lean_object* v_toCold_4782_; lean_object* v_options_4783_; uint8_t v_hasTrace_4784_; 
v_toCold_4782_ = lean_ctor_get(v___y_4773_, 0);
v_options_4783_ = lean_ctor_get(v_toCold_4782_, 2);
v_hasTrace_4784_ = lean_ctor_get_uint8(v_options_4783_, sizeof(void*)*1);
if (v_hasTrace_4784_ == 0)
{
v___y_4765_ = v_isModule_4780_;
v___y_4766_ = v_defn_4772_;
v___y_4767_ = v___y_4773_;
v___y_4768_ = v___y_4774_;
goto v___jp_4764_;
}
else
{
lean_object* v_inheritedTraceOptions_4785_; lean_object* v___x_4786_; uint8_t v___x_4787_; 
v_inheritedTraceOptions_4785_ = lean_ctor_get(v_toCold_4782_, 11);
v___x_4786_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0, &l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0);
v___x_4787_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4785_, v_options_4783_, v___x_4786_);
if (v___x_4787_ == 0)
{
v___y_4765_ = v_isModule_4780_;
v___y_4766_ = v_defn_4772_;
v___y_4767_ = v___y_4773_;
v___y_4768_ = v___y_4774_;
goto v___jp_4764_;
}
else
{
lean_object* v_toConstantVal_4788_; uint8_t v_safety_4789_; lean_object* v_name_4790_; lean_object* v___x_4791_; lean_object* v___x_4792_; lean_object* v___x_4793_; lean_object* v___x_4794_; lean_object* v___x_4795_; lean_object* v___x_4796_; 
v_toConstantVal_4788_ = lean_ctor_get(v_defn_4772_, 0);
lean_inc_ref(v_toConstantVal_4788_);
v_safety_4789_ = lean_ctor_get_uint8(v_defn_4772_, sizeof(void*)*4);
v_name_4790_ = lean_ctor_get(v_toConstantVal_4788_, 0);
v___x_4791_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1);
lean_inc(v_name_4790_);
v___x_4792_ = l_Lean_MessageData_ofName(v_name_4790_);
v___x_4793_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4793_, 0, v___x_4791_);
lean_ctor_set(v___x_4793_, 1, v___x_4792_);
v___x_4794_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3);
v___x_4795_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4795_, 0, v___x_4793_);
lean_ctor_set(v___x_4795_, 1, v___x_4794_);
v___x_4796_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4626_, v___x_4795_, v___y_4773_, v___y_4774_);
if (lean_obj_tag(v___x_4796_) == 0)
{
lean_dec_ref_known(v___x_4796_, 1);
v___y_4756_ = v_isModule_4780_;
v___y_4757_ = v_defn_4772_;
v_toConstantVal_4758_ = v_toConstantVal_4788_;
v_safety_4759_ = v_safety_4789_;
v___y_4760_ = v___y_4773_;
v___y_4761_ = v___y_4774_;
goto v___jp_4755_;
}
else
{
lean_dec_ref(v_toConstantVal_4788_);
lean_dec_ref(v_defn_4772_);
lean_dec(v_decl_4449_);
return v___x_4796_;
}
}
}
}
else
{
v___y_4738_ = v_defn_4772_;
v_exportedInfo_x3f_4739_ = v___x_4657_;
v___y_4740_ = v___y_4773_;
v___y_4741_ = v___y_4774_;
goto v___jp_4737_;
}
}
}
else
{
lean_dec(v___x_4777_);
lean_dec_ref(v_env_4776_);
v___y_4738_ = v_defn_4772_;
v_exportedInfo_x3f_4739_ = v___x_4657_;
v___y_4740_ = v___y_4773_;
v___y_4741_ = v___y_4774_;
goto v___jp_4737_;
}
}
}
}
}
else
{
lean_object* v___f_4850_; lean_object* v___x_4851_; lean_object* v___x_4852_; uint8_t v___x_4853_; lean_object* v___y_4855_; lean_object* v___y_4856_; lean_object* v_a_4857_; lean_object* v___y_4870_; lean_object* v___y_4871_; lean_object* v_a_4872_; lean_object* v___y_4875_; lean_object* v___y_4876_; lean_object* v___y_4877_; lean_object* v___y_4888_; lean_object* v___y_4889_; lean_object* v___y_4890_; lean_object* v___y_4891_; lean_object* v___y_4895_; lean_object* v___y_4896_; lean_object* v___y_4897_; lean_object* v___y_4898_; lean_object* v___y_4902_; lean_object* v___y_4903_; lean_object* v_a_4904_; lean_object* v___y_4914_; lean_object* v___y_4915_; lean_object* v_a_4916_; lean_object* v___y_4919_; lean_object* v___y_4920_; lean_object* v___y_4921_; lean_object* v___y_4932_; lean_object* v___y_4933_; lean_object* v___y_4934_; lean_object* v___y_4935_; lean_object* v___y_4939_; lean_object* v___y_4940_; lean_object* v___y_4941_; lean_object* v___y_4942_; 
lean_inc(v_decl_4449_);
v___f_4850_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__3___boxed), 5, 1);
lean_closure_set(v___f_4850_, 0, v_decl_4449_);
v___x_4851_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___closed__0));
v___x_4852_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0, &l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0);
v___x_4853_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4482_, v_options_4481_, v___x_4852_);
if (v___x_4853_ == 0)
{
lean_object* v___x_5129_; uint8_t v___x_5130_; lean_object* v___y_5132_; lean_object* v___y_5133_; lean_object* v___y_5134_; lean_object* v___y_5135_; lean_object* v___y_5136_; lean_object* v___y_5137_; lean_object* v___y_5138_; lean_object* v___y_5139_; lean_object* v___y_5140_; lean_object* v___y_5141_; lean_object* v___y_5142_; lean_object* v___y_5214_; uint8_t v___y_5215_; lean_object* v___y_5216_; lean_object* v___y_5217_; lean_object* v___y_5218_; lean_object* v___y_5219_; lean_object* v___y_5220_; lean_object* v___y_5221_; lean_object* v___y_5243_; lean_object* v___y_5244_; uint8_t v___y_5245_; lean_object* v_exportedInfo_x3f_5246_; lean_object* v___y_5247_; lean_object* v___y_5248_; lean_object* v___y_5258_; lean_object* v___y_5259_; uint8_t v___y_5260_; lean_object* v___y_5261_; lean_object* v___y_5262_; lean_object* v___y_5265_; lean_object* v___y_5266_; uint8_t v___y_5267_; lean_object* v___y_5268_; lean_object* v___y_5269_; 
v___x_5129_ = l_Lean_trace_profiler;
v___x_5130_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v_options_4481_, v___x_5129_);
if (v___x_5130_ == 0)
{
lean_object* v___x_5271_; lean_object* v_env_5272_; lean_object* v_nextMacroScope_5273_; lean_object* v_ngen_5274_; lean_object* v_auxDeclNGen_5275_; lean_object* v_traceState_5276_; lean_object* v_recordedDeps_5277_; lean_object* v_messages_5278_; lean_object* v_infoState_5279_; lean_object* v_snapshotTasks_5280_; lean_object* v___x_5282_; uint8_t v_isShared_5283_; uint8_t v_isSharedCheck_5496_; 
lean_dec_ref(v___f_4850_);
v___x_5271_ = lean_st_ref_take(v_a_4452_);
v_env_5272_ = lean_ctor_get(v___x_5271_, 0);
v_nextMacroScope_5273_ = lean_ctor_get(v___x_5271_, 1);
v_ngen_5274_ = lean_ctor_get(v___x_5271_, 2);
v_auxDeclNGen_5275_ = lean_ctor_get(v___x_5271_, 3);
v_traceState_5276_ = lean_ctor_get(v___x_5271_, 4);
v_recordedDeps_5277_ = lean_ctor_get(v___x_5271_, 6);
v_messages_5278_ = lean_ctor_get(v___x_5271_, 7);
v_infoState_5279_ = lean_ctor_get(v___x_5271_, 8);
v_snapshotTasks_5280_ = lean_ctor_get(v___x_5271_, 9);
v_isSharedCheck_5496_ = !lean_is_exclusive(v___x_5271_);
if (v_isSharedCheck_5496_ == 0)
{
lean_object* v_unused_5497_; 
v_unused_5497_ = lean_ctor_get(v___x_5271_, 5);
lean_dec(v_unused_5497_);
v___x_5282_ = v___x_5271_;
v_isShared_5283_ = v_isSharedCheck_5496_;
goto v_resetjp_5281_;
}
else
{
lean_inc(v_snapshotTasks_5280_);
lean_inc(v_infoState_5279_);
lean_inc(v_messages_5278_);
lean_inc(v_recordedDeps_5277_);
lean_inc(v_traceState_5276_);
lean_inc(v_auxDeclNGen_5275_);
lean_inc(v_ngen_5274_);
lean_inc(v_nextMacroScope_5273_);
lean_inc(v_env_5272_);
lean_dec(v___x_5271_);
v___x_5282_ = lean_box(0);
v_isShared_5283_ = v_isSharedCheck_5496_;
goto v_resetjp_5281_;
}
v_resetjp_5281_:
{
lean_object* v___x_5284_; lean_object* v___x_5285_; lean_object* v___x_5286_; lean_object* v___x_5288_; 
lean_inc(v_decl_4449_);
v___x_5284_ = l_Lean_Declaration_getNames(v_decl_4449_);
v___x_5285_ = l_List_foldl___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__1(v_env_5272_, v___x_5284_);
v___x_5286_ = lean_obj_once(&l_Lean_snapshotEnvLinterOptions___closed__2, &l_Lean_snapshotEnvLinterOptions___closed__2_once, _init_l_Lean_snapshotEnvLinterOptions___closed__2);
if (v_isShared_5283_ == 0)
{
lean_ctor_set(v___x_5282_, 5, v___x_5286_);
lean_ctor_set(v___x_5282_, 0, v___x_5285_);
v___x_5288_ = v___x_5282_;
goto v_reusejp_5287_;
}
else
{
lean_object* v_reuseFailAlloc_5495_; 
v_reuseFailAlloc_5495_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_5495_, 0, v___x_5285_);
lean_ctor_set(v_reuseFailAlloc_5495_, 1, v_nextMacroScope_5273_);
lean_ctor_set(v_reuseFailAlloc_5495_, 2, v_ngen_5274_);
lean_ctor_set(v_reuseFailAlloc_5495_, 3, v_auxDeclNGen_5275_);
lean_ctor_set(v_reuseFailAlloc_5495_, 4, v_traceState_5276_);
lean_ctor_set(v_reuseFailAlloc_5495_, 5, v___x_5286_);
lean_ctor_set(v_reuseFailAlloc_5495_, 6, v_recordedDeps_5277_);
lean_ctor_set(v_reuseFailAlloc_5495_, 7, v_messages_5278_);
lean_ctor_set(v_reuseFailAlloc_5495_, 8, v_infoState_5279_);
lean_ctor_set(v_reuseFailAlloc_5495_, 9, v_snapshotTasks_5280_);
v___x_5288_ = v_reuseFailAlloc_5495_;
goto v_reusejp_5287_;
}
v_reusejp_5287_:
{
lean_object* v___x_5289_; lean_object* v___x_5290_; lean_object* v___y_5292_; lean_object* v___y_5293_; uint8_t v___y_5294_; lean_object* v___y_5295_; lean_object* v___y_5296_; lean_object* v___y_5297_; lean_object* v_fst_5353_; lean_object* v_fst_5354_; uint8_t v_snd_5355_; lean_object* v_exportedInfo_x3f_5356_; lean_object* v___y_5357_; lean_object* v___y_5358_; lean_object* v___y_5368_; lean_object* v_exportedInfo_x3f_5369_; lean_object* v___y_5370_; lean_object* v___y_5371_; lean_object* v___y_5377_; lean_object* v___y_5378_; lean_object* v___y_5379_; lean_object* v___y_5380_; uint8_t v___y_5381_; lean_object* v___y_5386_; lean_object* v_toConstantVal_5387_; uint8_t v_safety_5388_; uint8_t v___y_5389_; lean_object* v___y_5390_; lean_object* v___y_5391_; lean_object* v___y_5395_; uint8_t v___y_5396_; lean_object* v___y_5397_; lean_object* v___y_5398_; lean_object* v_defn_5402_; lean_object* v___y_5403_; lean_object* v___y_5404_; 
v___x_5289_ = lean_st_ref_put(v_a_4452_, v___x_5288_);
v___x_5290_ = lean_box(0);
switch(lean_obj_tag(v_decl_4449_))
{
case 2:
{
lean_object* v_val_5426_; lean_object* v_exportedInfo_x3f_5428_; lean_object* v___y_5429_; lean_object* v___y_5430_; lean_object* v___y_5436_; lean_object* v___y_5437_; lean_object* v___x_5442_; 
v_val_5426_ = lean_ctor_get(v_decl_4449_, 0);
v___x_5442_ = lean_st_ref_get(v_a_4452_);
if (v_forceExpose_4450_ == 0)
{
lean_object* v_env_5443_; lean_object* v___x_5444_; uint8_t v_isModule_5445_; 
v_env_5443_ = lean_ctor_get(v___x_5442_, 0);
lean_inc_ref(v_env_5443_);
lean_dec(v___x_5442_);
v___x_5444_ = l_Lean_Environment_header(v_env_5443_);
lean_dec_ref(v_env_5443_);
v_isModule_5445_ = lean_ctor_get_uint8(v___x_5444_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_5444_);
if (v_isModule_5445_ == 0)
{
v_exportedInfo_x3f_5428_ = v___x_5290_;
v___y_5429_ = v_a_4451_;
v___y_5430_ = v_a_4452_;
goto v___jp_5427_;
}
else
{
if (v___x_4853_ == 0)
{
v___y_5436_ = v_a_4451_;
v___y_5437_ = v_a_4452_;
goto v___jp_5435_;
}
else
{
lean_object* v_toConstantVal_5446_; lean_object* v_name_5447_; lean_object* v___x_5448_; lean_object* v___x_5449_; lean_object* v___x_5450_; lean_object* v___x_5451_; lean_object* v___x_5452_; lean_object* v___x_5453_; 
v_toConstantVal_5446_ = lean_ctor_get(v_val_5426_, 0);
v_name_5447_ = lean_ctor_get(v_toConstantVal_5446_, 0);
v___x_5448_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__2, &l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__2_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__2);
lean_inc(v_name_5447_);
v___x_5449_ = l_Lean_MessageData_ofName(v_name_5447_);
v___x_5450_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5450_, 0, v___x_5448_);
lean_ctor_set(v___x_5450_, 1, v___x_5449_);
v___x_5451_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3);
v___x_5452_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5452_, 0, v___x_5450_);
lean_ctor_set(v___x_5452_, 1, v___x_5451_);
v___x_5453_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4626_, v___x_5452_, v_a_4451_, v_a_4452_);
if (lean_obj_tag(v___x_5453_) == 0)
{
lean_dec_ref_known(v___x_5453_, 1);
v___y_5436_ = v_a_4451_;
v___y_5437_ = v_a_4452_;
goto v___jp_5435_;
}
else
{
lean_dec_ref_known(v_decl_4449_, 1);
return v___x_5453_;
}
}
}
}
else
{
lean_dec(v___x_5442_);
v_exportedInfo_x3f_5428_ = v___x_5290_;
v___y_5429_ = v_a_4451_;
v___y_5430_ = v_a_4452_;
goto v___jp_5427_;
}
v___jp_5427_:
{
lean_object* v_toConstantVal_5431_; lean_object* v_name_5432_; lean_object* v___x_5433_; uint8_t v___x_5434_; 
v_toConstantVal_5431_ = lean_ctor_get(v_val_5426_, 0);
v_name_5432_ = lean_ctor_get(v_toConstantVal_5431_, 0);
lean_inc_ref(v_val_5426_);
v___x_5433_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_5433_, 0, v_val_5426_);
v___x_5434_ = 1;
lean_inc(v_name_5432_);
v_fst_5353_ = v_name_5432_;
v_fst_5354_ = v___x_5433_;
v_snd_5355_ = v___x_5434_;
v_exportedInfo_x3f_5356_ = v_exportedInfo_x3f_5428_;
v___y_5357_ = v___y_5429_;
v___y_5358_ = v___y_5430_;
goto v___jp_5352_;
}
v___jp_5435_:
{
lean_object* v_toConstantVal_5438_; lean_object* v___x_5439_; lean_object* v___x_5440_; lean_object* v___x_5441_; 
v_toConstantVal_5438_ = lean_ctor_get(v_val_5426_, 0);
lean_inc_ref(v_toConstantVal_5438_);
v___x_5439_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5439_, 0, v_toConstantVal_5438_);
lean_ctor_set_uint8(v___x_5439_, sizeof(void*)*1, v___x_5130_);
v___x_5440_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5440_, 0, v___x_5439_);
v___x_5441_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5441_, 0, v___x_5440_);
v_exportedInfo_x3f_5428_ = v___x_5441_;
v___y_5429_ = v___y_5436_;
v___y_5430_ = v___y_5437_;
goto v___jp_5427_;
}
}
case 1:
{
lean_object* v_val_5454_; 
v_val_5454_ = lean_ctor_get(v_decl_4449_, 0);
lean_inc_ref(v_val_5454_);
v_defn_5402_ = v_val_5454_;
v___y_5403_ = v_a_4451_;
v___y_5404_ = v_a_4452_;
goto v___jp_5401_;
}
case 5:
{
lean_object* v_defns_5455_; 
v_defns_5455_ = lean_ctor_get(v_decl_4449_, 0);
if (lean_obj_tag(v_defns_5455_) == 1)
{
lean_object* v_tail_5456_; 
v_tail_5456_ = lean_ctor_get(v_defns_5455_, 1);
if (lean_obj_tag(v_tail_5456_) == 0)
{
lean_object* v_head_5457_; 
v_head_5457_ = lean_ctor_get(v_defns_5455_, 0);
lean_inc(v_head_5457_);
v_defn_5402_ = v_head_5457_;
v___y_5403_ = v_a_4451_;
v___y_5404_ = v_a_4452_;
goto v___jp_5401_;
}
else
{
v___y_4628_ = v_a_4451_;
v_options_4629_ = v_options_4481_;
v_inheritedTraceOptions_4630_ = v_inheritedTraceOptions_4482_;
v___y_4631_ = v_a_4452_;
goto v___jp_4627_;
}
}
else
{
v___y_4628_ = v_a_4451_;
v_options_4629_ = v_options_4481_;
v_inheritedTraceOptions_4630_ = v_inheritedTraceOptions_4482_;
v___y_4631_ = v_a_4452_;
goto v___jp_4627_;
}
}
case 3:
{
lean_object* v_val_5458_; lean_object* v_exportedInfo_x3f_5460_; lean_object* v___y_5461_; lean_object* v___y_5462_; lean_object* v___y_5468_; lean_object* v___y_5469_; lean_object* v___x_5475_; lean_object* v_env_5476_; lean_object* v___x_5477_; 
v_val_5458_ = lean_ctor_get(v_decl_4449_, 0);
v___x_5475_ = lean_st_ref_get(v_a_4452_);
v_env_5476_ = lean_ctor_get(v___x_5475_, 0);
lean_inc_ref(v_env_5476_);
lean_dec(v___x_5475_);
v___x_5477_ = lean_st_ref_get(v_a_4452_);
if (v_forceExpose_4450_ == 0)
{
lean_object* v_env_5478_; lean_object* v___x_5479_; uint8_t v_isModule_5480_; 
v_env_5478_ = lean_ctor_get(v___x_5477_, 0);
lean_inc_ref(v_env_5478_);
lean_dec(v___x_5477_);
v___x_5479_ = l_Lean_Environment_header(v_env_5476_);
lean_dec_ref(v_env_5476_);
v_isModule_5480_ = lean_ctor_get_uint8(v___x_5479_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_5479_);
if (v_isModule_5480_ == 0)
{
lean_dec_ref(v_env_5478_);
v_exportedInfo_x3f_5460_ = v___x_5290_;
v___y_5461_ = v_a_4451_;
v___y_5462_ = v_a_4452_;
goto v___jp_5459_;
}
else
{
uint8_t v_isExporting_5481_; 
v_isExporting_5481_ = lean_ctor_get_uint8(v_env_5478_, sizeof(void*)*13);
lean_dec_ref(v_env_5478_);
if (v_isExporting_5481_ == 0)
{
if (v___x_4853_ == 0)
{
v___y_5468_ = v_a_4451_;
v___y_5469_ = v_a_4452_;
goto v___jp_5467_;
}
else
{
lean_object* v_toConstantVal_5482_; lean_object* v_name_5483_; lean_object* v___x_5484_; lean_object* v___x_5485_; lean_object* v___x_5486_; lean_object* v___x_5487_; lean_object* v___x_5488_; lean_object* v___x_5489_; 
v_toConstantVal_5482_ = lean_ctor_get(v_val_5458_, 0);
v_name_5483_ = lean_ctor_get(v_toConstantVal_5482_, 0);
v___x_5484_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__4, &l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__4_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__4);
lean_inc(v_name_5483_);
v___x_5485_ = l_Lean_MessageData_ofName(v_name_5483_);
v___x_5486_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5486_, 0, v___x_5484_);
lean_ctor_set(v___x_5486_, 1, v___x_5485_);
v___x_5487_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3);
v___x_5488_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5488_, 0, v___x_5486_);
lean_ctor_set(v___x_5488_, 1, v___x_5487_);
v___x_5489_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4626_, v___x_5488_, v_a_4451_, v_a_4452_);
if (lean_obj_tag(v___x_5489_) == 0)
{
lean_dec_ref_known(v___x_5489_, 1);
v___y_5468_ = v_a_4451_;
v___y_5469_ = v_a_4452_;
goto v___jp_5467_;
}
else
{
lean_dec_ref_known(v_decl_4449_, 1);
return v___x_5489_;
}
}
}
else
{
v_exportedInfo_x3f_5460_ = v___x_5290_;
v___y_5461_ = v_a_4451_;
v___y_5462_ = v_a_4452_;
goto v___jp_5459_;
}
}
}
else
{
lean_dec(v___x_5477_);
lean_dec_ref(v_env_5476_);
v_exportedInfo_x3f_5460_ = v___x_5290_;
v___y_5461_ = v_a_4451_;
v___y_5462_ = v_a_4452_;
goto v___jp_5459_;
}
v___jp_5459_:
{
lean_object* v_toConstantVal_5463_; lean_object* v_name_5464_; lean_object* v___x_5465_; uint8_t v___x_5466_; 
v_toConstantVal_5463_ = lean_ctor_get(v_val_5458_, 0);
v_name_5464_ = lean_ctor_get(v_toConstantVal_5463_, 0);
lean_inc_ref(v_val_5458_);
v___x_5465_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_5465_, 0, v_val_5458_);
v___x_5466_ = 3;
lean_inc(v_name_5464_);
v_fst_5353_ = v_name_5464_;
v_fst_5354_ = v___x_5465_;
v_snd_5355_ = v___x_5466_;
v_exportedInfo_x3f_5356_ = v_exportedInfo_x3f_5460_;
v___y_5357_ = v___y_5461_;
v___y_5358_ = v___y_5462_;
goto v___jp_5352_;
}
v___jp_5467_:
{
lean_object* v_toConstantVal_5470_; uint8_t v_isUnsafe_5471_; lean_object* v___x_5472_; lean_object* v___x_5473_; lean_object* v___x_5474_; 
v_toConstantVal_5470_ = lean_ctor_get(v_val_5458_, 0);
v_isUnsafe_5471_ = lean_ctor_get_uint8(v_val_5458_, sizeof(void*)*3);
lean_inc_ref(v_toConstantVal_5470_);
v___x_5472_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5472_, 0, v_toConstantVal_5470_);
lean_ctor_set_uint8(v___x_5472_, sizeof(void*)*1, v_isUnsafe_5471_);
v___x_5473_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5473_, 0, v___x_5472_);
v___x_5474_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5474_, 0, v___x_5473_);
v_exportedInfo_x3f_5460_ = v___x_5474_;
v___y_5461_ = v___y_5468_;
v___y_5462_ = v___y_5469_;
goto v___jp_5459_;
}
}
case 0:
{
lean_object* v_val_5490_; lean_object* v_toConstantVal_5491_; lean_object* v_name_5492_; lean_object* v___x_5493_; uint8_t v___x_5494_; 
v_val_5490_ = lean_ctor_get(v_decl_4449_, 0);
v_toConstantVal_5491_ = lean_ctor_get(v_val_5490_, 0);
v_name_5492_ = lean_ctor_get(v_toConstantVal_5491_, 0);
lean_inc_ref(v_val_5490_);
v___x_5493_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5493_, 0, v_val_5490_);
v___x_5494_ = 2;
lean_inc(v_name_5492_);
v_fst_5353_ = v_name_5492_;
v_fst_5354_ = v___x_5493_;
v_snd_5355_ = v___x_5494_;
v_exportedInfo_x3f_5356_ = v___x_5290_;
v___y_5357_ = v_a_4451_;
v___y_5358_ = v_a_4452_;
goto v___jp_5352_;
}
default: 
{
v___y_4628_ = v_a_4451_;
v_options_4629_ = v_options_4481_;
v_inheritedTraceOptions_4630_ = v_inheritedTraceOptions_4482_;
v___y_4631_ = v_a_4452_;
goto v___jp_4627_;
}
}
v___jp_5291_:
{
lean_object* v___x_5298_; uint8_t v___x_5299_; 
lean_inc(v_decl_4449_);
v___x_5298_ = l_Lean_Declaration_getTopLevelNames(v_decl_4449_);
v___x_5299_ = l_List_all___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__2(v___x_5298_);
lean_dec(v___x_5298_);
if (v___x_5299_ == 0)
{
if (lean_obj_tag(v___y_5295_) == 0)
{
lean_object* v_toCold_5300_; lean_object* v_options_5301_; uint8_t v_hasTrace_5302_; 
v_toCold_5300_ = lean_ctor_get(v___y_5296_, 0);
v_options_5301_ = lean_ctor_get(v_toCold_5300_, 2);
v_hasTrace_5302_ = lean_ctor_get_uint8(v_options_5301_, sizeof(void*)*1);
if (v_hasTrace_5302_ == 0)
{
v___y_5265_ = v___y_5292_;
v___y_5266_ = v___y_5293_;
v___y_5267_ = v___y_5294_;
v___y_5268_ = v___y_5296_;
v___y_5269_ = v___y_5297_;
goto v___jp_5264_;
}
else
{
lean_object* v_inheritedTraceOptions_5303_; uint8_t v___x_5304_; 
v_inheritedTraceOptions_5303_ = lean_ctor_get(v_toCold_5300_, 11);
v___x_5304_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_5303_, v_options_5301_, v___x_4852_);
if (v___x_5304_ == 0)
{
v___y_5265_ = v___y_5292_;
v___y_5266_ = v___y_5293_;
v___y_5267_ = v___y_5294_;
v___y_5268_ = v___y_5296_;
v___y_5269_ = v___y_5297_;
goto v___jp_5264_;
}
else
{
lean_object* v___x_5305_; lean_object* v___x_5306_; 
v___x_5305_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3);
v___x_5306_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4626_, v___x_5305_, v___y_5296_, v___y_5297_);
if (lean_obj_tag(v___x_5306_) == 0)
{
lean_dec_ref_known(v___x_5306_, 1);
v___y_5265_ = v___y_5292_;
v___y_5266_ = v___y_5293_;
v___y_5267_ = v___y_5294_;
v___y_5268_ = v___y_5296_;
v___y_5269_ = v___y_5297_;
goto v___jp_5264_;
}
else
{
lean_dec_ref(v___y_5293_);
lean_dec(v___y_5292_);
lean_dec(v_decl_4449_);
return v___x_5306_;
}
}
}
}
else
{
lean_object* v___x_5307_; lean_object* v_env_5308_; lean_object* v___x_5309_; lean_object* v___x_5310_; uint8_t v___x_5311_; lean_object* v___x_5312_; 
v___x_5307_ = lean_st_ref_get(v___y_5297_);
v_env_5308_ = lean_ctor_get(v___x_5307_, 0);
lean_inc_ref(v_env_5308_);
lean_dec(v___x_5307_);
v___x_5309_ = l___private_Lean_OriginalConstKind_0__Lean_privateConstKindsExt;
v___x_5310_ = lean_box(1);
v___x_5311_ = 0;
lean_inc(v___y_5292_);
v___x_5312_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v___x_5309_, v_env_5308_, v___y_5292_, v___x_5310_, v___x_5311_);
lean_dec_ref(v_env_5308_);
if (lean_obj_tag(v___x_5312_) == 0)
{
lean_object* v___x_5313_; lean_object* v_env_5314_; lean_object* v_nextMacroScope_5315_; lean_object* v_ngen_5316_; lean_object* v_auxDeclNGen_5317_; lean_object* v_traceState_5318_; lean_object* v_recordedDeps_5319_; lean_object* v_messages_5320_; lean_object* v_infoState_5321_; lean_object* v_snapshotTasks_5322_; lean_object* v___x_5324_; uint8_t v_isShared_5325_; uint8_t v_isSharedCheck_5332_; 
v___x_5313_ = lean_st_ref_take(v___y_5297_);
v_env_5314_ = lean_ctor_get(v___x_5313_, 0);
v_nextMacroScope_5315_ = lean_ctor_get(v___x_5313_, 1);
v_ngen_5316_ = lean_ctor_get(v___x_5313_, 2);
v_auxDeclNGen_5317_ = lean_ctor_get(v___x_5313_, 3);
v_traceState_5318_ = lean_ctor_get(v___x_5313_, 4);
v_recordedDeps_5319_ = lean_ctor_get(v___x_5313_, 6);
v_messages_5320_ = lean_ctor_get(v___x_5313_, 7);
v_infoState_5321_ = lean_ctor_get(v___x_5313_, 8);
v_snapshotTasks_5322_ = lean_ctor_get(v___x_5313_, 9);
v_isSharedCheck_5332_ = !lean_is_exclusive(v___x_5313_);
if (v_isSharedCheck_5332_ == 0)
{
lean_object* v_unused_5333_; 
v_unused_5333_ = lean_ctor_get(v___x_5313_, 5);
lean_dec(v_unused_5333_);
v___x_5324_ = v___x_5313_;
v_isShared_5325_ = v_isSharedCheck_5332_;
goto v_resetjp_5323_;
}
else
{
lean_inc(v_snapshotTasks_5322_);
lean_inc(v_infoState_5321_);
lean_inc(v_messages_5320_);
lean_inc(v_recordedDeps_5319_);
lean_inc(v_traceState_5318_);
lean_inc(v_auxDeclNGen_5317_);
lean_inc(v_ngen_5316_);
lean_inc(v_nextMacroScope_5315_);
lean_inc(v_env_5314_);
lean_dec(v___x_5313_);
v___x_5324_ = lean_box(0);
v_isShared_5325_ = v_isSharedCheck_5332_;
goto v_resetjp_5323_;
}
v_resetjp_5323_:
{
lean_object* v___x_5326_; lean_object* v___x_5327_; lean_object* v___x_5329_; 
v___x_5326_ = lean_box(v___y_5294_);
lean_inc(v___y_5292_);
v___x_5327_ = l_Lean_MapDeclarationExtension_insert___redArg(v___x_5309_, v_env_5314_, v___y_5292_, v___x_5326_, v___x_5299_);
if (v_isShared_5325_ == 0)
{
lean_ctor_set(v___x_5324_, 5, v___x_5286_);
lean_ctor_set(v___x_5324_, 0, v___x_5327_);
v___x_5329_ = v___x_5324_;
goto v_reusejp_5328_;
}
else
{
lean_object* v_reuseFailAlloc_5331_; 
v_reuseFailAlloc_5331_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_5331_, 0, v___x_5327_);
lean_ctor_set(v_reuseFailAlloc_5331_, 1, v_nextMacroScope_5315_);
lean_ctor_set(v_reuseFailAlloc_5331_, 2, v_ngen_5316_);
lean_ctor_set(v_reuseFailAlloc_5331_, 3, v_auxDeclNGen_5317_);
lean_ctor_set(v_reuseFailAlloc_5331_, 4, v_traceState_5318_);
lean_ctor_set(v_reuseFailAlloc_5331_, 5, v___x_5286_);
lean_ctor_set(v_reuseFailAlloc_5331_, 6, v_recordedDeps_5319_);
lean_ctor_set(v_reuseFailAlloc_5331_, 7, v_messages_5320_);
lean_ctor_set(v_reuseFailAlloc_5331_, 8, v_infoState_5321_);
lean_ctor_set(v_reuseFailAlloc_5331_, 9, v_snapshotTasks_5322_);
v___x_5329_ = v_reuseFailAlloc_5331_;
goto v_reusejp_5328_;
}
v_reusejp_5328_:
{
lean_object* v___x_5330_; 
v___x_5330_ = lean_st_ref_put(v___y_5297_, v___x_5329_);
v___y_5243_ = v___y_5292_;
v___y_5244_ = v___y_5293_;
v___y_5245_ = v___y_5294_;
v_exportedInfo_x3f_5246_ = v___y_5295_;
v___y_5247_ = v___y_5296_;
v___y_5248_ = v___y_5297_;
goto v___jp_5242_;
}
}
}
else
{
lean_dec_ref_known(v___x_5312_, 1);
v___y_5243_ = v___y_5292_;
v___y_5244_ = v___y_5293_;
v___y_5245_ = v___y_5294_;
v_exportedInfo_x3f_5246_ = v___y_5295_;
v___y_5247_ = v___y_5296_;
v___y_5248_ = v___y_5297_;
goto v___jp_5242_;
}
}
}
else
{
lean_object* v___x_5334_; lean_object* v___x_5335_; lean_object* v_a_5336_; uint8_t v___x_5337_; 
lean_dec(v___y_5295_);
v___x_5334_ = l_Lean_ResolveName_backward_privateInPublic;
v___x_5335_ = l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3___redArg(v___x_5334_, v___y_5296_);
v_a_5336_ = lean_ctor_get(v___x_5335_, 0);
lean_inc(v_a_5336_);
lean_dec_ref(v___x_5335_);
v___x_5337_ = lean_unbox(v_a_5336_);
lean_dec(v_a_5336_);
if (v___x_5337_ == 0)
{
lean_object* v_toCold_5338_; lean_object* v_options_5339_; uint8_t v_hasTrace_5340_; 
v_toCold_5338_ = lean_ctor_get(v___y_5296_, 0);
v_options_5339_ = lean_ctor_get(v_toCold_5338_, 2);
v_hasTrace_5340_ = lean_ctor_get_uint8(v_options_5339_, sizeof(void*)*1);
if (v_hasTrace_5340_ == 0)
{
v___y_5243_ = v___y_5292_;
v___y_5244_ = v___y_5293_;
v___y_5245_ = v___y_5294_;
v_exportedInfo_x3f_5246_ = v___x_5290_;
v___y_5247_ = v___y_5296_;
v___y_5248_ = v___y_5297_;
goto v___jp_5242_;
}
else
{
lean_object* v_inheritedTraceOptions_5341_; uint8_t v___x_5342_; 
v_inheritedTraceOptions_5341_ = lean_ctor_get(v_toCold_5338_, 11);
v___x_5342_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_5341_, v_options_5339_, v___x_4852_);
if (v___x_5342_ == 0)
{
v___y_5243_ = v___y_5292_;
v___y_5244_ = v___y_5293_;
v___y_5245_ = v___y_5294_;
v_exportedInfo_x3f_5246_ = v___x_5290_;
v___y_5247_ = v___y_5296_;
v___y_5248_ = v___y_5297_;
goto v___jp_5242_;
}
else
{
lean_object* v___x_5343_; lean_object* v___x_5344_; 
v___x_5343_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5);
v___x_5344_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4626_, v___x_5343_, v___y_5296_, v___y_5297_);
if (lean_obj_tag(v___x_5344_) == 0)
{
lean_dec_ref_known(v___x_5344_, 1);
v___y_5243_ = v___y_5292_;
v___y_5244_ = v___y_5293_;
v___y_5245_ = v___y_5294_;
v_exportedInfo_x3f_5246_ = v___x_5290_;
v___y_5247_ = v___y_5296_;
v___y_5248_ = v___y_5297_;
goto v___jp_5242_;
}
else
{
lean_dec_ref(v___y_5293_);
lean_dec(v___y_5292_);
lean_dec(v_decl_4449_);
return v___x_5344_;
}
}
}
}
else
{
lean_object* v_toCold_5345_; lean_object* v_options_5346_; uint8_t v_hasTrace_5347_; 
v_toCold_5345_ = lean_ctor_get(v___y_5296_, 0);
v_options_5346_ = lean_ctor_get(v_toCold_5345_, 2);
v_hasTrace_5347_ = lean_ctor_get_uint8(v_options_5346_, sizeof(void*)*1);
if (v_hasTrace_5347_ == 0)
{
v___y_5258_ = v___y_5292_;
v___y_5259_ = v___y_5293_;
v___y_5260_ = v___y_5294_;
v___y_5261_ = v___y_5296_;
v___y_5262_ = v___y_5297_;
goto v___jp_5257_;
}
else
{
lean_object* v_inheritedTraceOptions_5348_; uint8_t v___x_5349_; 
v_inheritedTraceOptions_5348_ = lean_ctor_get(v_toCold_5345_, 11);
v___x_5349_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_5348_, v_options_5346_, v___x_4852_);
if (v___x_5349_ == 0)
{
v___y_5258_ = v___y_5292_;
v___y_5259_ = v___y_5293_;
v___y_5260_ = v___y_5294_;
v___y_5261_ = v___y_5296_;
v___y_5262_ = v___y_5297_;
goto v___jp_5257_;
}
else
{
lean_object* v___x_5350_; lean_object* v___x_5351_; 
v___x_5350_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7);
v___x_5351_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4626_, v___x_5350_, v___y_5296_, v___y_5297_);
if (lean_obj_tag(v___x_5351_) == 0)
{
lean_dec_ref_known(v___x_5351_, 1);
v___y_5258_ = v___y_5292_;
v___y_5259_ = v___y_5293_;
v___y_5260_ = v___y_5294_;
v___y_5261_ = v___y_5296_;
v___y_5262_ = v___y_5297_;
goto v___jp_5257_;
}
else
{
lean_dec_ref(v___y_5293_);
lean_dec(v___y_5292_);
lean_dec(v_decl_4449_);
return v___x_5351_;
}
}
}
}
}
}
v___jp_5352_:
{
lean_object* v___x_5359_; lean_object* v_env_5360_; uint8_t v___x_5361_; 
v___x_5359_ = lean_st_ref_get(v___y_5358_);
v_env_5360_ = lean_ctor_get(v___x_5359_, 0);
lean_inc_ref(v_env_5360_);
lean_dec(v___x_5359_);
v___x_5361_ = l_Lean_Environment_containsOnBranch(v_env_5360_, v_fst_5353_);
lean_dec_ref(v_env_5360_);
if (v___x_5361_ == 0)
{
v___y_5292_ = v_fst_5353_;
v___y_5293_ = v_fst_5354_;
v___y_5294_ = v_snd_5355_;
v___y_5295_ = v_exportedInfo_x3f_5356_;
v___y_5296_ = v___y_5357_;
v___y_5297_ = v___y_5358_;
goto v___jp_5291_;
}
else
{
lean_object* v___x_5362_; lean_object* v_env_5363_; lean_object* v___x_5364_; lean_object* v___x_5365_; lean_object* v___x_5366_; 
lean_dec(v_exportedInfo_x3f_5356_);
lean_dec_ref(v_fst_5354_);
lean_dec(v_decl_4449_);
v___x_5362_ = lean_st_ref_get(v___y_5358_);
v_env_5363_ = lean_ctor_get(v___x_5362_, 0);
lean_inc_ref(v_env_5363_);
lean_dec(v___x_5362_);
v___x_5364_ = lean_elab_environment_to_kernel_env(v_env_5363_);
lean_dec_ref(v_env_5363_);
v___x_5365_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5365_, 0, v___x_5364_);
lean_ctor_set(v___x_5365_, 1, v_fst_5353_);
v___x_5366_ = l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0___redArg(v___x_5365_, v___y_5357_, v___y_5358_);
return v___x_5366_;
}
}
v___jp_5367_:
{
lean_object* v_toConstantVal_5372_; lean_object* v_name_5373_; lean_object* v___x_5374_; uint8_t v___x_5375_; 
v_toConstantVal_5372_ = lean_ctor_get(v___y_5368_, 0);
v_name_5373_ = lean_ctor_get(v_toConstantVal_5372_, 0);
lean_inc(v_name_5373_);
v___x_5374_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5374_, 0, v___y_5368_);
v___x_5375_ = 0;
v_fst_5353_ = v_name_5373_;
v_fst_5354_ = v___x_5374_;
v_snd_5355_ = v___x_5375_;
v_exportedInfo_x3f_5356_ = v_exportedInfo_x3f_5369_;
v___y_5357_ = v___y_5370_;
v___y_5358_ = v___y_5371_;
goto v___jp_5352_;
}
v___jp_5376_:
{
lean_object* v___x_5382_; lean_object* v___x_5383_; lean_object* v___x_5384_; 
v___x_5382_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5382_, 0, v___y_5380_);
lean_ctor_set_uint8(v___x_5382_, sizeof(void*)*1, v___y_5381_);
v___x_5383_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5383_, 0, v___x_5382_);
v___x_5384_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5384_, 0, v___x_5383_);
v___y_5368_ = v___y_5378_;
v_exportedInfo_x3f_5369_ = v___x_5384_;
v___y_5370_ = v___y_5379_;
v___y_5371_ = v___y_5377_;
goto v___jp_5367_;
}
v___jp_5385_:
{
uint8_t v___x_5392_; uint8_t v___x_5393_; 
v___x_5392_ = 1;
v___x_5393_ = l_Lean_instBEqDefinitionSafety_beq(v_safety_5388_, v___x_5392_);
if (v___x_5393_ == 0)
{
v___y_5377_ = v___y_5391_;
v___y_5378_ = v___y_5386_;
v___y_5379_ = v___y_5390_;
v___y_5380_ = v_toConstantVal_5387_;
v___y_5381_ = v___y_5389_;
goto v___jp_5376_;
}
else
{
v___y_5377_ = v___y_5391_;
v___y_5378_ = v___y_5386_;
v___y_5379_ = v___y_5390_;
v___y_5380_ = v_toConstantVal_5387_;
v___y_5381_ = v___x_5130_;
goto v___jp_5376_;
}
}
v___jp_5394_:
{
lean_object* v_toConstantVal_5399_; uint8_t v_safety_5400_; 
v_toConstantVal_5399_ = lean_ctor_get(v___y_5395_, 0);
lean_inc_ref(v_toConstantVal_5399_);
v_safety_5400_ = lean_ctor_get_uint8(v___y_5395_, sizeof(void*)*4);
v___y_5386_ = v___y_5395_;
v_toConstantVal_5387_ = v_toConstantVal_5399_;
v_safety_5388_ = v_safety_5400_;
v___y_5389_ = v___y_5396_;
v___y_5390_ = v___y_5397_;
v___y_5391_ = v___y_5398_;
goto v___jp_5385_;
}
v___jp_5401_:
{
lean_object* v___x_5405_; lean_object* v_env_5406_; lean_object* v___x_5407_; 
v___x_5405_ = lean_st_ref_get(v___y_5404_);
v_env_5406_ = lean_ctor_get(v___x_5405_, 0);
lean_inc_ref(v_env_5406_);
lean_dec(v___x_5405_);
v___x_5407_ = lean_st_ref_get(v___y_5404_);
if (v_forceExpose_4450_ == 0)
{
lean_object* v_env_5408_; lean_object* v___x_5409_; uint8_t v_isModule_5410_; 
v_env_5408_ = lean_ctor_get(v___x_5407_, 0);
lean_inc_ref(v_env_5408_);
lean_dec(v___x_5407_);
v___x_5409_ = l_Lean_Environment_header(v_env_5406_);
lean_dec_ref(v_env_5406_);
v_isModule_5410_ = lean_ctor_get_uint8(v___x_5409_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_5409_);
if (v_isModule_5410_ == 0)
{
lean_dec_ref(v_env_5408_);
v___y_5368_ = v_defn_5402_;
v_exportedInfo_x3f_5369_ = v___x_5290_;
v___y_5370_ = v___y_5403_;
v___y_5371_ = v___y_5404_;
goto v___jp_5367_;
}
else
{
uint8_t v_isExporting_5411_; 
v_isExporting_5411_ = lean_ctor_get_uint8(v_env_5408_, sizeof(void*)*13);
lean_dec_ref(v_env_5408_);
if (v_isExporting_5411_ == 0)
{
lean_object* v_toCold_5412_; lean_object* v_options_5413_; uint8_t v_hasTrace_5414_; 
v_toCold_5412_ = lean_ctor_get(v___y_5403_, 0);
v_options_5413_ = lean_ctor_get(v_toCold_5412_, 2);
v_hasTrace_5414_ = lean_ctor_get_uint8(v_options_5413_, sizeof(void*)*1);
if (v_hasTrace_5414_ == 0)
{
v___y_5395_ = v_defn_5402_;
v___y_5396_ = v_isModule_5410_;
v___y_5397_ = v___y_5403_;
v___y_5398_ = v___y_5404_;
goto v___jp_5394_;
}
else
{
lean_object* v_inheritedTraceOptions_5415_; uint8_t v___x_5416_; 
v_inheritedTraceOptions_5415_ = lean_ctor_get(v_toCold_5412_, 11);
v___x_5416_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_5415_, v_options_5413_, v___x_4852_);
if (v___x_5416_ == 0)
{
v___y_5395_ = v_defn_5402_;
v___y_5396_ = v_isModule_5410_;
v___y_5397_ = v___y_5403_;
v___y_5398_ = v___y_5404_;
goto v___jp_5394_;
}
else
{
lean_object* v_toConstantVal_5417_; uint8_t v_safety_5418_; lean_object* v_name_5419_; lean_object* v___x_5420_; lean_object* v___x_5421_; lean_object* v___x_5422_; lean_object* v___x_5423_; lean_object* v___x_5424_; lean_object* v___x_5425_; 
v_toConstantVal_5417_ = lean_ctor_get(v_defn_5402_, 0);
lean_inc_ref(v_toConstantVal_5417_);
v_safety_5418_ = lean_ctor_get_uint8(v_defn_5402_, sizeof(void*)*4);
v_name_5419_ = lean_ctor_get(v_toConstantVal_5417_, 0);
v___x_5420_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1);
lean_inc(v_name_5419_);
v___x_5421_ = l_Lean_MessageData_ofName(v_name_5419_);
v___x_5422_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5422_, 0, v___x_5420_);
lean_ctor_set(v___x_5422_, 1, v___x_5421_);
v___x_5423_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3);
v___x_5424_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5424_, 0, v___x_5422_);
lean_ctor_set(v___x_5424_, 1, v___x_5423_);
v___x_5425_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4626_, v___x_5424_, v___y_5403_, v___y_5404_);
if (lean_obj_tag(v___x_5425_) == 0)
{
lean_dec_ref_known(v___x_5425_, 1);
v___y_5386_ = v_defn_5402_;
v_toConstantVal_5387_ = v_toConstantVal_5417_;
v_safety_5388_ = v_safety_5418_;
v___y_5389_ = v_isModule_5410_;
v___y_5390_ = v___y_5403_;
v___y_5391_ = v___y_5404_;
goto v___jp_5385_;
}
else
{
lean_dec_ref(v_toConstantVal_5417_);
lean_dec_ref(v_defn_5402_);
lean_dec(v_decl_4449_);
return v___x_5425_;
}
}
}
}
else
{
v___y_5368_ = v_defn_5402_;
v_exportedInfo_x3f_5369_ = v___x_5290_;
v___y_5370_ = v___y_5403_;
v___y_5371_ = v___y_5404_;
goto v___jp_5367_;
}
}
}
else
{
lean_dec(v___x_5407_);
lean_dec_ref(v_env_5406_);
v___y_5368_ = v_defn_5402_;
v_exportedInfo_x3f_5369_ = v___x_5290_;
v___y_5370_ = v___y_5403_;
v___y_5371_ = v___y_5404_;
goto v___jp_5367_;
}
}
}
}
}
else
{
goto v___jp_4945_;
}
v___jp_5131_:
{
lean_object* v___x_5143_; 
lean_inc_ref(v___y_5134_);
v___x_5143_ = l_Lean_Environment_AddConstAsyncResult_commitConst(v___y_5133_, v___y_5134_, v___y_5141_, v___y_5142_);
if (lean_obj_tag(v___x_5143_) == 0)
{
lean_object* v___x_5144_; lean_object* v___x_5146_; uint8_t v_isShared_5147_; uint8_t v_isSharedCheck_5199_; 
lean_dec_ref_known(v___x_5143_, 1);
lean_dec(v___y_5136_);
lean_inc_ref(v___y_5132_);
v___x_5144_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_5132_, v___y_5135_);
v_isSharedCheck_5199_ = !lean_is_exclusive(v___x_5144_);
if (v_isSharedCheck_5199_ == 0)
{
lean_object* v_unused_5200_; 
v_unused_5200_ = lean_ctor_get(v___x_5144_, 0);
lean_dec(v_unused_5200_);
v___x_5146_ = v___x_5144_;
v_isShared_5147_ = v_isSharedCheck_5199_;
goto v_resetjp_5145_;
}
else
{
lean_dec(v___x_5144_);
v___x_5146_ = lean_box(0);
v_isShared_5147_ = v_isSharedCheck_5199_;
goto v_resetjp_5145_;
}
v_resetjp_5145_:
{
lean_object* v___x_5148_; lean_object* v___x_5149_; uint8_t v___x_5150_; 
v___x_5148_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_5139_);
v___x_5149_ = l_Lean_Elab_async;
v___x_5150_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v___x_5148_, v___x_5149_);
lean_dec_ref(v___x_5148_);
if (v___x_5150_ == 0)
{
lean_object* v___x_5151_; lean_object* v_r_5152_; 
lean_del_object(v___x_5146_);
lean_dec_ref(v___y_5138_);
lean_dec_ref(v___y_5137_);
v___x_5151_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_5134_, v___y_5135_);
lean_dec_ref(v___x_5151_);
v_r_5152_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_4449_, v___y_5139_, v___y_5135_);
if (lean_obj_tag(v_r_5152_) == 0)
{
lean_object* v_a_5153_; lean_object* v___x_5155_; uint8_t v_isShared_5156_; uint8_t v_isSharedCheck_5171_; 
v_a_5153_ = lean_ctor_get(v_r_5152_, 0);
v_isSharedCheck_5171_ = !lean_is_exclusive(v_r_5152_);
if (v_isSharedCheck_5171_ == 0)
{
v___x_5155_ = v_r_5152_;
v_isShared_5156_ = v_isSharedCheck_5171_;
goto v_resetjp_5154_;
}
else
{
lean_inc(v_a_5153_);
lean_dec(v_r_5152_);
v___x_5155_ = lean_box(0);
v_isShared_5156_ = v_isSharedCheck_5171_;
goto v_resetjp_5154_;
}
v_resetjp_5154_:
{
lean_object* v___x_5158_; 
lean_inc(v_a_5153_);
if (v_isShared_5156_ == 0)
{
lean_ctor_set_tag(v___x_5155_, 1);
v___x_5158_ = v___x_5155_;
goto v_reusejp_5157_;
}
else
{
lean_object* v_reuseFailAlloc_5170_; 
v_reuseFailAlloc_5170_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5170_, 0, v_a_5153_);
v___x_5158_ = v_reuseFailAlloc_5170_;
goto v_reusejp_5157_;
}
v_reusejp_5157_:
{
lean_object* v___x_5159_; 
v___x_5159_ = lean_apply_2(v___y_5140_, v___x_5158_, lean_box(0));
if (lean_obj_tag(v___x_5159_) == 0)
{
lean_object* v___x_5160_; lean_object* v___x_5162_; uint8_t v_isShared_5163_; uint8_t v_isSharedCheck_5167_; 
lean_dec_ref_known(v___x_5159_, 1);
v___x_5160_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_5132_, v___y_5135_);
v_isSharedCheck_5167_ = !lean_is_exclusive(v___x_5160_);
if (v_isSharedCheck_5167_ == 0)
{
lean_object* v_unused_5168_; 
v_unused_5168_ = lean_ctor_get(v___x_5160_, 0);
lean_dec(v_unused_5168_);
v___x_5162_ = v___x_5160_;
v_isShared_5163_ = v_isSharedCheck_5167_;
goto v_resetjp_5161_;
}
else
{
lean_dec(v___x_5160_);
v___x_5162_ = lean_box(0);
v_isShared_5163_ = v_isSharedCheck_5167_;
goto v_resetjp_5161_;
}
v_resetjp_5161_:
{
lean_object* v___x_5165_; 
if (v_isShared_5163_ == 0)
{
lean_ctor_set(v___x_5162_, 0, v_a_5153_);
v___x_5165_ = v___x_5162_;
goto v_reusejp_5164_;
}
else
{
lean_object* v_reuseFailAlloc_5166_; 
v_reuseFailAlloc_5166_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5166_, 0, v_a_5153_);
v___x_5165_ = v_reuseFailAlloc_5166_;
goto v_reusejp_5164_;
}
v_reusejp_5164_:
{
return v___x_5165_;
}
}
}
else
{
lean_object* v_a_5169_; 
lean_dec(v_a_5153_);
v_a_5169_ = lean_ctor_get(v___x_5159_, 0);
lean_inc(v_a_5169_);
lean_dec_ref_known(v___x_5159_, 1);
v___y_4455_ = v___y_5132_;
v___y_4456_ = v___y_5135_;
v_a_4457_ = v_a_5169_;
goto v___jp_4454_;
}
}
}
}
else
{
lean_object* v_a_5172_; lean_object* v___x_5173_; lean_object* v___x_5174_; 
v_a_5172_ = lean_ctor_get(v_r_5152_, 0);
lean_inc(v_a_5172_);
lean_dec_ref_known(v_r_5152_, 1);
v___x_5173_ = lean_box(0);
v___x_5174_ = lean_apply_2(v___y_5140_, v___x_5173_, lean_box(0));
if (lean_obj_tag(v___x_5174_) == 0)
{
lean_dec_ref_known(v___x_5174_, 1);
v___y_4455_ = v___y_5132_;
v___y_4456_ = v___y_5135_;
v_a_4457_ = v_a_5172_;
goto v___jp_4454_;
}
else
{
lean_object* v_a_5175_; 
lean_dec(v_a_5172_);
v_a_5175_ = lean_ctor_get(v___x_5174_, 0);
lean_inc(v_a_5175_);
lean_dec_ref_known(v___x_5174_, 1);
v___y_4455_ = v___y_5132_;
v___y_4456_ = v___y_5135_;
v_a_4457_ = v_a_5175_;
goto v___jp_4454_;
}
}
}
else
{
lean_object* v___x_5176_; lean_object* v___x_5178_; 
lean_dec_ref(v___y_5140_);
lean_dec_ref(v___y_5134_);
lean_dec_ref(v___y_5132_);
lean_dec(v_decl_4449_);
v___x_5176_ = l_IO_CancelToken_new();
if (v_isShared_5147_ == 0)
{
lean_ctor_set_tag(v___x_5146_, 1);
lean_ctor_set(v___x_5146_, 0, v___x_5176_);
v___x_5178_ = v___x_5146_;
goto v_reusejp_5177_;
}
else
{
lean_object* v_reuseFailAlloc_5198_; 
v_reuseFailAlloc_5198_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5198_, 0, v___x_5176_);
v___x_5178_ = v_reuseFailAlloc_5198_;
goto v_reusejp_5177_;
}
v_reusejp_5177_:
{
lean_object* v___x_5179_; lean_object* v___x_5180_; lean_object* v___x_5181_; lean_object* v___x_5182_; 
v___x_5179_ = lean_unsigned_to_nat(0u);
v___x_5180_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__1));
v___x_5181_ = l_Lean_Name_toString(v___x_5180_, v_hasTrace_4483_);
lean_inc_ref(v___x_5178_);
v___x_5182_ = l_Lean_Core_wrapAsyncAsSnapshot___redArg(v___y_5138_, v___x_5178_, v___x_5181_, v___y_5139_, v___y_5135_);
if (lean_obj_tag(v___x_5182_) == 0)
{
lean_object* v_a_5183_; lean_object* v_checked_5184_; lean_object* v___x_5185_; lean_object* v___x_5186_; lean_object* v___x_5187_; lean_object* v___x_5188_; lean_object* v___x_5189_; 
v_a_5183_ = lean_ctor_get(v___x_5182_, 0);
lean_inc(v_a_5183_);
lean_dec_ref_known(v___x_5182_, 1);
v_checked_5184_ = lean_ctor_get(v___y_5137_, 2);
lean_inc_ref(v_checked_5184_);
lean_dec_ref(v___y_5137_);
v___x_5185_ = lean_io_map_task(v_a_5183_, v_checked_5184_, v___x_5179_, v___x_5130_);
v___x_5186_ = lean_box(0);
v___x_5187_ = lean_box(2);
v___x_5188_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_5188_, 0, v___x_5186_);
lean_ctor_set(v___x_5188_, 1, v___x_5187_);
lean_ctor_set(v___x_5188_, 2, v___x_5178_);
lean_ctor_set(v___x_5188_, 3, v___x_5185_);
v___x_5189_ = l_Lean_Core_logSnapshotTask___redArg(v___x_5188_, v___y_5135_);
return v___x_5189_;
}
else
{
lean_object* v_a_5190_; lean_object* v___x_5192_; uint8_t v_isShared_5193_; uint8_t v_isSharedCheck_5197_; 
lean_dec_ref(v___x_5178_);
lean_dec_ref(v___y_5137_);
v_a_5190_ = lean_ctor_get(v___x_5182_, 0);
v_isSharedCheck_5197_ = !lean_is_exclusive(v___x_5182_);
if (v_isSharedCheck_5197_ == 0)
{
v___x_5192_ = v___x_5182_;
v_isShared_5193_ = v_isSharedCheck_5197_;
goto v_resetjp_5191_;
}
else
{
lean_inc(v_a_5190_);
lean_dec(v___x_5182_);
v___x_5192_ = lean_box(0);
v_isShared_5193_ = v_isSharedCheck_5197_;
goto v_resetjp_5191_;
}
v_resetjp_5191_:
{
lean_object* v___x_5195_; 
if (v_isShared_5193_ == 0)
{
v___x_5195_ = v___x_5192_;
goto v_reusejp_5194_;
}
else
{
lean_object* v_reuseFailAlloc_5196_; 
v_reuseFailAlloc_5196_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5196_, 0, v_a_5190_);
v___x_5195_ = v_reuseFailAlloc_5196_;
goto v_reusejp_5194_;
}
v_reusejp_5194_:
{
return v___x_5195_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_5201_; lean_object* v___x_5203_; uint8_t v_isShared_5204_; uint8_t v_isSharedCheck_5212_; 
lean_dec_ref(v___y_5140_);
lean_dec_ref(v___y_5138_);
lean_dec_ref(v___y_5137_);
lean_dec_ref(v___y_5134_);
lean_dec_ref(v___y_5132_);
lean_dec(v_decl_4449_);
v_a_5201_ = lean_ctor_get(v___x_5143_, 0);
v_isSharedCheck_5212_ = !lean_is_exclusive(v___x_5143_);
if (v_isSharedCheck_5212_ == 0)
{
v___x_5203_ = v___x_5143_;
v_isShared_5204_ = v_isSharedCheck_5212_;
goto v_resetjp_5202_;
}
else
{
lean_inc(v_a_5201_);
lean_dec(v___x_5143_);
v___x_5203_ = lean_box(0);
v_isShared_5204_ = v_isSharedCheck_5212_;
goto v_resetjp_5202_;
}
v_resetjp_5202_:
{
lean_object* v___x_5205_; lean_object* v___x_5206_; lean_object* v___x_5207_; lean_object* v___x_5208_; lean_object* v___x_5210_; 
v___x_5205_ = lean_io_error_to_string(v_a_5201_);
v___x_5206_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_5206_, 0, v___x_5205_);
v___x_5207_ = l_Lean_MessageData_ofFormat(v___x_5206_);
v___x_5208_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5208_, 0, v___y_5136_);
lean_ctor_set(v___x_5208_, 1, v___x_5207_);
if (v_isShared_5204_ == 0)
{
lean_ctor_set(v___x_5203_, 0, v___x_5208_);
v___x_5210_ = v___x_5203_;
goto v_reusejp_5209_;
}
else
{
lean_object* v_reuseFailAlloc_5211_; 
v_reuseFailAlloc_5211_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5211_, 0, v___x_5208_);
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
v___jp_5213_:
{
lean_object* v_ref_5222_; lean_object* v___x_5223_; 
v_ref_5222_ = lean_ctor_get(v___y_5217_, 2);
lean_inc_ref(v___y_5220_);
v___x_5223_ = l_Lean_Environment_addConstAsync(v___y_5220_, v___y_5219_, v___y_5215_, v___y_5221_, v___x_5130_, v_hasTrace_4483_);
if (lean_obj_tag(v___x_5223_) == 0)
{
lean_object* v_a_5224_; lean_object* v_mainEnv_5225_; lean_object* v_asyncEnv_5226_; lean_object* v___f_5227_; lean_object* v___f_5228_; lean_object* v___x_5229_; 
v_a_5224_ = lean_ctor_get(v___x_5223_, 0);
lean_inc_n(v_a_5224_, 3);
lean_dec_ref_known(v___x_5223_, 1);
v_mainEnv_5225_ = lean_ctor_get(v_a_5224_, 0);
lean_inc_ref(v_mainEnv_5225_);
v_asyncEnv_5226_ = lean_ctor_get(v_a_5224_, 1);
lean_inc_ref_n(v_asyncEnv_5226_, 2);
lean_inc(v_ref_5222_);
lean_inc(v___y_5216_);
v___f_5227_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__0___boxed), 5, 3);
lean_closure_set(v___f_5227_, 0, v___y_5216_);
lean_closure_set(v___f_5227_, 1, v_a_5224_);
lean_closure_set(v___f_5227_, 2, v_ref_5222_);
lean_inc(v_decl_4449_);
v___f_5228_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__2___boxed), 7, 3);
lean_closure_set(v___f_5228_, 0, v_a_5224_);
lean_closure_set(v___f_5228_, 1, v_asyncEnv_5226_);
lean_closure_set(v___f_5228_, 2, v_decl_4449_);
v___x_5229_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5229_, 0, v___y_5218_);
if (lean_obj_tag(v___y_5214_) == 0)
{
lean_inc_ref(v___x_5229_);
lean_inc(v_ref_5222_);
v___y_5132_ = v_mainEnv_5225_;
v___y_5133_ = v_a_5224_;
v___y_5134_ = v_asyncEnv_5226_;
v___y_5135_ = v___y_5216_;
v___y_5136_ = v_ref_5222_;
v___y_5137_ = v___y_5220_;
v___y_5138_ = v___f_5228_;
v___y_5139_ = v___y_5217_;
v___y_5140_ = v___f_5227_;
v___y_5141_ = v___x_5229_;
v___y_5142_ = v___x_5229_;
goto v___jp_5131_;
}
else
{
lean_inc(v_ref_5222_);
v___y_5132_ = v_mainEnv_5225_;
v___y_5133_ = v_a_5224_;
v___y_5134_ = v_asyncEnv_5226_;
v___y_5135_ = v___y_5216_;
v___y_5136_ = v_ref_5222_;
v___y_5137_ = v___y_5220_;
v___y_5138_ = v___f_5228_;
v___y_5139_ = v___y_5217_;
v___y_5140_ = v___f_5227_;
v___y_5141_ = v___x_5229_;
v___y_5142_ = v___y_5214_;
goto v___jp_5131_;
}
}
else
{
lean_object* v_a_5230_; lean_object* v___x_5232_; uint8_t v_isShared_5233_; uint8_t v_isSharedCheck_5241_; 
lean_dec_ref(v___y_5220_);
lean_dec_ref(v___y_5218_);
lean_dec(v___y_5214_);
lean_dec(v_decl_4449_);
v_a_5230_ = lean_ctor_get(v___x_5223_, 0);
v_isSharedCheck_5241_ = !lean_is_exclusive(v___x_5223_);
if (v_isSharedCheck_5241_ == 0)
{
v___x_5232_ = v___x_5223_;
v_isShared_5233_ = v_isSharedCheck_5241_;
goto v_resetjp_5231_;
}
else
{
lean_inc(v_a_5230_);
lean_dec(v___x_5223_);
v___x_5232_ = lean_box(0);
v_isShared_5233_ = v_isSharedCheck_5241_;
goto v_resetjp_5231_;
}
v_resetjp_5231_:
{
lean_object* v___x_5234_; lean_object* v___x_5235_; lean_object* v___x_5236_; lean_object* v___x_5237_; lean_object* v___x_5239_; 
v___x_5234_ = lean_io_error_to_string(v_a_5230_);
v___x_5235_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_5235_, 0, v___x_5234_);
v___x_5236_ = l_Lean_MessageData_ofFormat(v___x_5235_);
lean_inc(v_ref_5222_);
v___x_5237_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5237_, 0, v_ref_5222_);
lean_ctor_set(v___x_5237_, 1, v___x_5236_);
if (v_isShared_5233_ == 0)
{
lean_ctor_set(v___x_5232_, 0, v___x_5237_);
v___x_5239_ = v___x_5232_;
goto v_reusejp_5238_;
}
else
{
lean_object* v_reuseFailAlloc_5240_; 
v_reuseFailAlloc_5240_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5240_, 0, v___x_5237_);
v___x_5239_ = v_reuseFailAlloc_5240_;
goto v_reusejp_5238_;
}
v_reusejp_5238_:
{
return v___x_5239_;
}
}
}
}
v___jp_5242_:
{
lean_object* v___x_5249_; 
v___x_5249_ = lean_st_ref_get(v___y_5248_);
if (lean_obj_tag(v_exportedInfo_x3f_5246_) == 0)
{
lean_object* v_env_5250_; lean_object* v___x_5251_; 
v_env_5250_ = lean_ctor_get(v___x_5249_, 0);
lean_inc_ref(v_env_5250_);
lean_dec(v___x_5249_);
v___x_5251_ = lean_box(0);
v___y_5214_ = v_exportedInfo_x3f_5246_;
v___y_5215_ = v___y_5245_;
v___y_5216_ = v___y_5248_;
v___y_5217_ = v___y_5247_;
v___y_5218_ = v___y_5244_;
v___y_5219_ = v___y_5243_;
v___y_5220_ = v_env_5250_;
v___y_5221_ = v___x_5251_;
goto v___jp_5213_;
}
else
{
lean_object* v_env_5252_; lean_object* v_val_5253_; uint8_t v___x_5254_; lean_object* v___x_5255_; lean_object* v___x_5256_; 
v_env_5252_ = lean_ctor_get(v___x_5249_, 0);
lean_inc_ref(v_env_5252_);
lean_dec(v___x_5249_);
v_val_5253_ = lean_ctor_get(v_exportedInfo_x3f_5246_, 0);
v___x_5254_ = l_Lean_ConstantKind_ofConstantInfo(v_val_5253_);
v___x_5255_ = lean_box(v___x_5254_);
v___x_5256_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5256_, 0, v___x_5255_);
v___y_5214_ = v_exportedInfo_x3f_5246_;
v___y_5215_ = v___y_5245_;
v___y_5216_ = v___y_5248_;
v___y_5217_ = v___y_5247_;
v___y_5218_ = v___y_5244_;
v___y_5219_ = v___y_5243_;
v___y_5220_ = v_env_5252_;
v___y_5221_ = v___x_5256_;
goto v___jp_5213_;
}
}
v___jp_5257_:
{
lean_object* v___x_5263_; 
lean_inc_ref(v___y_5259_);
v___x_5263_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5263_, 0, v___y_5259_);
v___y_5243_ = v___y_5258_;
v___y_5244_ = v___y_5259_;
v___y_5245_ = v___y_5260_;
v_exportedInfo_x3f_5246_ = v___x_5263_;
v___y_5247_ = v___y_5261_;
v___y_5248_ = v___y_5262_;
goto v___jp_5242_;
}
v___jp_5264_:
{
lean_object* v___x_5270_; 
lean_inc_ref(v___y_5266_);
v___x_5270_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5270_, 0, v___y_5266_);
v___y_5243_ = v___y_5265_;
v___y_5244_ = v___y_5266_;
v___y_5245_ = v___y_5267_;
v_exportedInfo_x3f_5246_ = v___x_5270_;
v___y_5247_ = v___y_5268_;
v___y_5248_ = v___y_5269_;
goto v___jp_5242_;
}
}
else
{
goto v___jp_4945_;
}
v___jp_4854_:
{
lean_object* v___x_4858_; double v___x_4859_; double v___x_4860_; double v___x_4861_; double v___x_4862_; double v___x_4863_; lean_object* v___x_4864_; lean_object* v___x_4865_; lean_object* v___x_4866_; lean_object* v___x_4867_; lean_object* v___x_4868_; 
v___x_4858_ = lean_io_mono_nanos_now();
v___x_4859_ = lean_float_of_nat(v___y_4856_);
lean_dec(v___y_4856_);
v___x_4860_ = lean_float_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__1, &l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__1_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__1);
v___x_4861_ = lean_float_div(v___x_4859_, v___x_4860_);
v___x_4862_ = lean_float_of_nat(v___x_4858_);
lean_dec(v___x_4858_);
v___x_4863_ = lean_float_div(v___x_4862_, v___x_4860_);
v___x_4864_ = lean_box_float(v___x_4861_);
v___x_4865_ = lean_box_float(v___x_4863_);
v___x_4866_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4866_, 0, v___x_4864_);
lean_ctor_set(v___x_4866_, 1, v___x_4865_);
v___x_4867_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4867_, 0, v_a_4857_);
lean_ctor_set(v___x_4867_, 1, v___x_4866_);
v___x_4868_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2(v_cls_4626_, v_hasTrace_4483_, v___x_4851_, v_options_4481_, v___x_4853_, v___y_4855_, v___f_4850_, v___x_4867_, v_a_4451_, v_a_4452_);
return v___x_4868_;
}
v___jp_4869_:
{
lean_object* v___x_4873_; 
v___x_4873_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4873_, 0, v_a_4872_);
v___y_4855_ = v___y_4871_;
v___y_4856_ = v___y_4870_;
v_a_4857_ = v___x_4873_;
goto v___jp_4854_;
}
v___jp_4874_:
{
if (lean_obj_tag(v___y_4877_) == 0)
{
lean_object* v_a_4878_; lean_object* v___x_4880_; uint8_t v_isShared_4881_; uint8_t v_isSharedCheck_4885_; 
v_a_4878_ = lean_ctor_get(v___y_4877_, 0);
v_isSharedCheck_4885_ = !lean_is_exclusive(v___y_4877_);
if (v_isSharedCheck_4885_ == 0)
{
v___x_4880_ = v___y_4877_;
v_isShared_4881_ = v_isSharedCheck_4885_;
goto v_resetjp_4879_;
}
else
{
lean_inc(v_a_4878_);
lean_dec(v___y_4877_);
v___x_4880_ = lean_box(0);
v_isShared_4881_ = v_isSharedCheck_4885_;
goto v_resetjp_4879_;
}
v_resetjp_4879_:
{
lean_object* v___x_4883_; 
if (v_isShared_4881_ == 0)
{
lean_ctor_set_tag(v___x_4880_, 1);
v___x_4883_ = v___x_4880_;
goto v_reusejp_4882_;
}
else
{
lean_object* v_reuseFailAlloc_4884_; 
v_reuseFailAlloc_4884_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4884_, 0, v_a_4878_);
v___x_4883_ = v_reuseFailAlloc_4884_;
goto v_reusejp_4882_;
}
v_reusejp_4882_:
{
v___y_4855_ = v___y_4876_;
v___y_4856_ = v___y_4875_;
v_a_4857_ = v___x_4883_;
goto v___jp_4854_;
}
}
}
else
{
lean_object* v_a_4886_; 
v_a_4886_ = lean_ctor_get(v___y_4877_, 0);
lean_inc(v_a_4886_);
lean_dec_ref_known(v___y_4877_, 1);
v___y_4870_ = v___y_4875_;
v___y_4871_ = v___y_4876_;
v_a_4872_ = v_a_4886_;
goto v___jp_4869_;
}
}
v___jp_4887_:
{
lean_object* v___x_4892_; lean_object* v___x_4893_; 
v___x_4892_ = lean_box(0);
lean_inc(v_a_4452_);
lean_inc_ref(v_a_4451_);
v___x_4893_ = lean_apply_5(v___y_4891_, v___x_4892_, v___y_4888_, v_a_4451_, v_a_4452_, lean_box(0));
v___y_4875_ = v___y_4890_;
v___y_4876_ = v___y_4889_;
v___y_4877_ = v___x_4893_;
goto v___jp_4874_;
}
v___jp_4894_:
{
lean_object* v___x_4899_; lean_object* v___x_4900_; 
v___x_4899_ = lean_box(0);
lean_inc(v_a_4452_);
lean_inc_ref(v_a_4451_);
v___x_4900_ = lean_apply_5(v___y_4896_, v___x_4899_, v___y_4895_, v_a_4451_, v_a_4452_, lean_box(0));
v___y_4875_ = v___y_4898_;
v___y_4876_ = v___y_4897_;
v___y_4877_ = v___x_4900_;
goto v___jp_4874_;
}
v___jp_4901_:
{
lean_object* v___x_4905_; double v___x_4906_; double v___x_4907_; lean_object* v___x_4908_; lean_object* v___x_4909_; lean_object* v___x_4910_; lean_object* v___x_4911_; lean_object* v___x_4912_; 
v___x_4905_ = lean_io_get_num_heartbeats();
v___x_4906_ = lean_float_of_nat(v___y_4902_);
lean_dec(v___y_4902_);
v___x_4907_ = lean_float_of_nat(v___x_4905_);
lean_dec(v___x_4905_);
v___x_4908_ = lean_box_float(v___x_4906_);
v___x_4909_ = lean_box_float(v___x_4907_);
v___x_4910_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4910_, 0, v___x_4908_);
lean_ctor_set(v___x_4910_, 1, v___x_4909_);
v___x_4911_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4911_, 0, v_a_4904_);
lean_ctor_set(v___x_4911_, 1, v___x_4910_);
v___x_4912_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2(v_cls_4626_, v_hasTrace_4483_, v___x_4851_, v_options_4481_, v___x_4853_, v___y_4903_, v___f_4850_, v___x_4911_, v_a_4451_, v_a_4452_);
return v___x_4912_;
}
v___jp_4913_:
{
lean_object* v___x_4917_; 
v___x_4917_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4917_, 0, v_a_4916_);
v___y_4902_ = v___y_4914_;
v___y_4903_ = v___y_4915_;
v_a_4904_ = v___x_4917_;
goto v___jp_4901_;
}
v___jp_4918_:
{
if (lean_obj_tag(v___y_4921_) == 0)
{
lean_object* v_a_4922_; lean_object* v___x_4924_; uint8_t v_isShared_4925_; uint8_t v_isSharedCheck_4929_; 
v_a_4922_ = lean_ctor_get(v___y_4921_, 0);
v_isSharedCheck_4929_ = !lean_is_exclusive(v___y_4921_);
if (v_isSharedCheck_4929_ == 0)
{
v___x_4924_ = v___y_4921_;
v_isShared_4925_ = v_isSharedCheck_4929_;
goto v_resetjp_4923_;
}
else
{
lean_inc(v_a_4922_);
lean_dec(v___y_4921_);
v___x_4924_ = lean_box(0);
v_isShared_4925_ = v_isSharedCheck_4929_;
goto v_resetjp_4923_;
}
v_resetjp_4923_:
{
lean_object* v___x_4927_; 
if (v_isShared_4925_ == 0)
{
lean_ctor_set_tag(v___x_4924_, 1);
v___x_4927_ = v___x_4924_;
goto v_reusejp_4926_;
}
else
{
lean_object* v_reuseFailAlloc_4928_; 
v_reuseFailAlloc_4928_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4928_, 0, v_a_4922_);
v___x_4927_ = v_reuseFailAlloc_4928_;
goto v_reusejp_4926_;
}
v_reusejp_4926_:
{
v___y_4902_ = v___y_4919_;
v___y_4903_ = v___y_4920_;
v_a_4904_ = v___x_4927_;
goto v___jp_4901_;
}
}
}
else
{
lean_object* v_a_4930_; 
v_a_4930_ = lean_ctor_get(v___y_4921_, 0);
lean_inc(v_a_4930_);
lean_dec_ref_known(v___y_4921_, 1);
v___y_4914_ = v___y_4919_;
v___y_4915_ = v___y_4920_;
v_a_4916_ = v_a_4930_;
goto v___jp_4913_;
}
}
v___jp_4931_:
{
lean_object* v___x_4936_; lean_object* v___x_4937_; 
v___x_4936_ = lean_box(0);
lean_inc(v_a_4452_);
lean_inc_ref(v_a_4451_);
v___x_4937_ = lean_apply_5(v___y_4932_, v___x_4936_, v___y_4935_, v_a_4451_, v_a_4452_, lean_box(0));
v___y_4919_ = v___y_4933_;
v___y_4920_ = v___y_4934_;
v___y_4921_ = v___x_4937_;
goto v___jp_4918_;
}
v___jp_4938_:
{
lean_object* v___x_4943_; lean_object* v___x_4944_; 
v___x_4943_ = lean_box(0);
lean_inc(v_a_4452_);
lean_inc_ref(v_a_4451_);
v___x_4944_ = lean_apply_5(v___y_4939_, v___x_4943_, v___y_4942_, v_a_4451_, v_a_4452_, lean_box(0));
v___y_4919_ = v___y_4940_;
v___y_4920_ = v___y_4941_;
v___y_4921_ = v___x_4944_;
goto v___jp_4918_;
}
v___jp_4945_:
{
lean_object* v___x_4946_; lean_object* v_a_4947_; lean_object* v___x_4949_; uint8_t v_isShared_4950_; uint8_t v_isSharedCheck_5128_; 
v___x_4946_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg(v_a_4452_);
v_a_4947_ = lean_ctor_get(v___x_4946_, 0);
v_isSharedCheck_5128_ = !lean_is_exclusive(v___x_4946_);
if (v_isSharedCheck_5128_ == 0)
{
v___x_4949_ = v___x_4946_;
v_isShared_4950_ = v_isSharedCheck_5128_;
goto v_resetjp_4948_;
}
else
{
lean_inc(v_a_4947_);
lean_dec(v___x_4946_);
v___x_4949_ = lean_box(0);
v_isShared_4950_ = v_isSharedCheck_5128_;
goto v_resetjp_4948_;
}
v_resetjp_4948_:
{
lean_object* v___x_4951_; uint8_t v___x_4952_; 
v___x_4951_ = l_Lean_trace_profiler_useHeartbeats;
v___x_4952_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v_options_4481_, v___x_4951_);
if (v___x_4952_ == 0)
{
lean_object* v___x_4953_; lean_object* v___x_4954_; lean_object* v_env_4955_; lean_object* v_nextMacroScope_4956_; lean_object* v_ngen_4957_; lean_object* v_auxDeclNGen_4958_; lean_object* v_traceState_4959_; lean_object* v_recordedDeps_4960_; lean_object* v_messages_4961_; lean_object* v_infoState_4962_; lean_object* v_snapshotTasks_4963_; lean_object* v___x_4965_; uint8_t v_isShared_4966_; uint8_t v_isSharedCheck_5039_; 
v___x_4953_ = lean_io_mono_nanos_now();
v___x_4954_ = lean_st_ref_take(v_a_4452_);
v_env_4955_ = lean_ctor_get(v___x_4954_, 0);
v_nextMacroScope_4956_ = lean_ctor_get(v___x_4954_, 1);
v_ngen_4957_ = lean_ctor_get(v___x_4954_, 2);
v_auxDeclNGen_4958_ = lean_ctor_get(v___x_4954_, 3);
v_traceState_4959_ = lean_ctor_get(v___x_4954_, 4);
v_recordedDeps_4960_ = lean_ctor_get(v___x_4954_, 6);
v_messages_4961_ = lean_ctor_get(v___x_4954_, 7);
v_infoState_4962_ = lean_ctor_get(v___x_4954_, 8);
v_snapshotTasks_4963_ = lean_ctor_get(v___x_4954_, 9);
v_isSharedCheck_5039_ = !lean_is_exclusive(v___x_4954_);
if (v_isSharedCheck_5039_ == 0)
{
lean_object* v_unused_5040_; 
v_unused_5040_ = lean_ctor_get(v___x_4954_, 5);
lean_dec(v_unused_5040_);
v___x_4965_ = v___x_4954_;
v_isShared_4966_ = v_isSharedCheck_5039_;
goto v_resetjp_4964_;
}
else
{
lean_inc(v_snapshotTasks_4963_);
lean_inc(v_infoState_4962_);
lean_inc(v_messages_4961_);
lean_inc(v_recordedDeps_4960_);
lean_inc(v_traceState_4959_);
lean_inc(v_auxDeclNGen_4958_);
lean_inc(v_ngen_4957_);
lean_inc(v_nextMacroScope_4956_);
lean_inc(v_env_4955_);
lean_dec(v___x_4954_);
v___x_4965_ = lean_box(0);
v_isShared_4966_ = v_isSharedCheck_5039_;
goto v_resetjp_4964_;
}
v_resetjp_4964_:
{
lean_object* v___x_4967_; lean_object* v___x_4968_; lean_object* v___x_4969_; lean_object* v___x_4971_; 
lean_inc(v_decl_4449_);
v___x_4967_ = l_Lean_Declaration_getNames(v_decl_4449_);
v___x_4968_ = l_List_foldl___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__1(v_env_4955_, v___x_4967_);
v___x_4969_ = lean_obj_once(&l_Lean_snapshotEnvLinterOptions___closed__2, &l_Lean_snapshotEnvLinterOptions___closed__2_once, _init_l_Lean_snapshotEnvLinterOptions___closed__2);
if (v_isShared_4966_ == 0)
{
lean_ctor_set(v___x_4965_, 5, v___x_4969_);
lean_ctor_set(v___x_4965_, 0, v___x_4968_);
v___x_4971_ = v___x_4965_;
goto v_reusejp_4970_;
}
else
{
lean_object* v_reuseFailAlloc_5038_; 
v_reuseFailAlloc_5038_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_5038_, 0, v___x_4968_);
lean_ctor_set(v_reuseFailAlloc_5038_, 1, v_nextMacroScope_4956_);
lean_ctor_set(v_reuseFailAlloc_5038_, 2, v_ngen_4957_);
lean_ctor_set(v_reuseFailAlloc_5038_, 3, v_auxDeclNGen_4958_);
lean_ctor_set(v_reuseFailAlloc_5038_, 4, v_traceState_4959_);
lean_ctor_set(v_reuseFailAlloc_5038_, 5, v___x_4969_);
lean_ctor_set(v_reuseFailAlloc_5038_, 6, v_recordedDeps_4960_);
lean_ctor_set(v_reuseFailAlloc_5038_, 7, v_messages_4961_);
lean_ctor_set(v_reuseFailAlloc_5038_, 8, v_infoState_4962_);
lean_ctor_set(v_reuseFailAlloc_5038_, 9, v_snapshotTasks_4963_);
v___x_4971_ = v_reuseFailAlloc_5038_;
goto v_reusejp_4970_;
}
v_reusejp_4970_:
{
lean_object* v___x_4972_; lean_object* v___x_4973_; lean_object* v___x_4974_; lean_object* v___x_4975_; lean_object* v___f_4976_; 
v___x_4972_ = lean_st_ref_put(v_a_4452_, v___x_4971_);
v___x_4973_ = lean_box(0);
v___x_4974_ = lean_box(v_hasTrace_4483_);
v___x_4975_ = lean_box(v___x_4952_);
lean_inc(v_decl_4449_);
v___f_4976_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___boxed), 11, 6);
lean_closure_set(v___f_4976_, 0, v_decl_4449_);
lean_closure_set(v___f_4976_, 1, v___x_4974_);
lean_closure_set(v___f_4976_, 2, v___x_4975_);
lean_closure_set(v___f_4976_, 3, v_cls_4626_);
lean_closure_set(v___f_4976_, 4, v___x_4969_);
lean_closure_set(v___f_4976_, 5, v___x_4973_);
switch(lean_obj_tag(v_decl_4449_))
{
case 2:
{
lean_object* v_val_4977_; lean_object* v___f_4978_; lean_object* v___x_4979_; 
lean_del_object(v___x_4949_);
v_val_4977_ = lean_ctor_get(v_decl_4449_, 0);
lean_inc_ref_n(v_val_4977_, 2);
lean_dec_ref_known(v_decl_4449_, 1);
v___f_4978_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__6___boxed), 7, 2);
lean_closure_set(v___f_4978_, 0, v_val_4977_);
lean_closure_set(v___f_4978_, 1, v___f_4976_);
v___x_4979_ = lean_st_ref_get(v_a_4452_);
if (v_forceExpose_4450_ == 0)
{
lean_object* v_env_4980_; lean_object* v___x_4981_; uint8_t v_isModule_4982_; 
v_env_4980_ = lean_ctor_get(v___x_4979_, 0);
lean_inc_ref(v_env_4980_);
lean_dec(v___x_4979_);
v___x_4981_ = l_Lean_Environment_header(v_env_4980_);
lean_dec_ref(v_env_4980_);
v_isModule_4982_ = lean_ctor_get_uint8(v___x_4981_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_4981_);
if (v_isModule_4982_ == 0)
{
lean_dec_ref(v_val_4977_);
v___y_4888_ = v___x_4973_;
v___y_4889_ = v_a_4947_;
v___y_4890_ = v___x_4953_;
v___y_4891_ = v___f_4978_;
goto v___jp_4887_;
}
else
{
if (v___x_4853_ == 0)
{
lean_object* v___x_4983_; lean_object* v___x_4984_; 
v___x_4983_ = lean_box(0);
v___x_4984_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__7(v_val_4977_, v___x_4952_, v___f_4978_, v___x_4983_, v_a_4451_, v_a_4452_);
lean_dec_ref(v_val_4977_);
v___y_4875_ = v___x_4953_;
v___y_4876_ = v_a_4947_;
v___y_4877_ = v___x_4984_;
goto v___jp_4874_;
}
else
{
lean_object* v_toConstantVal_4985_; lean_object* v_name_4986_; lean_object* v___x_4987_; lean_object* v___x_4988_; lean_object* v___x_4989_; lean_object* v___x_4990_; lean_object* v___x_4991_; lean_object* v___x_4992_; 
v_toConstantVal_4985_ = lean_ctor_get(v_val_4977_, 0);
v_name_4986_ = lean_ctor_get(v_toConstantVal_4985_, 0);
v___x_4987_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__2, &l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__2_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__2);
lean_inc(v_name_4986_);
v___x_4988_ = l_Lean_MessageData_ofName(v_name_4986_);
v___x_4989_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4989_, 0, v___x_4987_);
lean_ctor_set(v___x_4989_, 1, v___x_4988_);
v___x_4990_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3);
v___x_4991_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4991_, 0, v___x_4989_);
lean_ctor_set(v___x_4991_, 1, v___x_4990_);
v___x_4992_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4626_, v___x_4991_, v_a_4451_, v_a_4452_);
if (lean_obj_tag(v___x_4992_) == 0)
{
lean_object* v_a_4993_; lean_object* v___x_4994_; 
v_a_4993_ = lean_ctor_get(v___x_4992_, 0);
lean_inc(v_a_4993_);
lean_dec_ref_known(v___x_4992_, 1);
v___x_4994_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__7(v_val_4977_, v___x_4952_, v___f_4978_, v_a_4993_, v_a_4451_, v_a_4452_);
lean_dec_ref(v_val_4977_);
v___y_4875_ = v___x_4953_;
v___y_4876_ = v_a_4947_;
v___y_4877_ = v___x_4994_;
goto v___jp_4874_;
}
else
{
lean_object* v_a_4995_; 
lean_dec_ref(v___f_4978_);
lean_dec_ref(v_val_4977_);
v_a_4995_ = lean_ctor_get(v___x_4992_, 0);
lean_inc(v_a_4995_);
lean_dec_ref_known(v___x_4992_, 1);
v___y_4870_ = v___x_4953_;
v___y_4871_ = v_a_4947_;
v_a_4872_ = v_a_4995_;
goto v___jp_4869_;
}
}
}
}
else
{
lean_dec(v___x_4979_);
lean_dec_ref(v_val_4977_);
v___y_4888_ = v___x_4973_;
v___y_4889_ = v_a_4947_;
v___y_4890_ = v___x_4953_;
v___y_4891_ = v___f_4978_;
goto v___jp_4887_;
}
}
case 1:
{
lean_object* v_val_4996_; lean_object* v___x_4997_; 
lean_del_object(v___x_4949_);
v_val_4996_ = lean_ctor_get(v_decl_4449_, 0);
lean_inc_ref(v_val_4996_);
lean_dec_ref_known(v_decl_4449_, 1);
v___x_4997_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5(v___f_4976_, v___x_4952_, v_forceExpose_4450_, v___x_4973_, v_cls_4626_, v_val_4996_, v_a_4451_, v_a_4452_);
v___y_4875_ = v___x_4953_;
v___y_4876_ = v_a_4947_;
v___y_4877_ = v___x_4997_;
goto v___jp_4874_;
}
case 5:
{
lean_object* v_defns_4998_; 
lean_del_object(v___x_4949_);
v_defns_4998_ = lean_ctor_get(v_decl_4449_, 0);
if (lean_obj_tag(v_defns_4998_) == 1)
{
lean_object* v_tail_4999_; 
v_tail_4999_ = lean_ctor_get(v_defns_4998_, 1);
if (lean_obj_tag(v_tail_4999_) == 0)
{
lean_object* v_head_5000_; lean_object* v___x_5001_; 
lean_inc_ref(v_defns_4998_);
lean_dec_ref_known(v_decl_4449_, 1);
v_head_5000_ = lean_ctor_get(v_defns_4998_, 0);
lean_inc(v_head_5000_);
lean_dec_ref_known(v_defns_4998_, 2);
v___x_5001_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5(v___f_4976_, v___x_4952_, v_forceExpose_4450_, v___x_4973_, v_cls_4626_, v_head_5000_, v_a_4451_, v_a_4452_);
v___y_4875_ = v___x_4953_;
v___y_4876_ = v_a_4947_;
v___y_4877_ = v___x_5001_;
goto v___jp_4874_;
}
else
{
lean_object* v___x_5002_; 
lean_dec_ref(v___f_4976_);
lean_inc_ref(v_decl_4449_);
v___x_5002_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4(v_decl_4449_, v_cls_4626_, v_decl_4449_, v_a_4451_, v_a_4452_);
lean_dec_ref_known(v_decl_4449_, 1);
v___y_4875_ = v___x_4953_;
v___y_4876_ = v_a_4947_;
v___y_4877_ = v___x_5002_;
goto v___jp_4874_;
}
}
else
{
lean_object* v___x_5003_; 
lean_dec_ref(v___f_4976_);
lean_inc_ref(v_decl_4449_);
v___x_5003_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4(v_decl_4449_, v_cls_4626_, v_decl_4449_, v_a_4451_, v_a_4452_);
lean_dec_ref_known(v_decl_4449_, 1);
v___y_4875_ = v___x_4953_;
v___y_4876_ = v_a_4947_;
v___y_4877_ = v___x_5003_;
goto v___jp_4874_;
}
}
case 3:
{
lean_object* v_val_5004_; lean_object* v___f_5005_; lean_object* v___x_5006_; lean_object* v_env_5007_; lean_object* v___x_5008_; 
lean_del_object(v___x_4949_);
v_val_5004_ = lean_ctor_get(v_decl_4449_, 0);
lean_inc_ref_n(v_val_5004_, 2);
lean_dec_ref_known(v_decl_4449_, 1);
v___f_5005_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__8___boxed), 7, 2);
lean_closure_set(v___f_5005_, 0, v_val_5004_);
lean_closure_set(v___f_5005_, 1, v___f_4976_);
v___x_5006_ = lean_st_ref_get(v_a_4452_);
v_env_5007_ = lean_ctor_get(v___x_5006_, 0);
lean_inc_ref(v_env_5007_);
lean_dec(v___x_5006_);
v___x_5008_ = lean_st_ref_get(v_a_4452_);
if (v_forceExpose_4450_ == 0)
{
lean_object* v_env_5009_; lean_object* v___x_5010_; uint8_t v_isModule_5011_; 
v_env_5009_ = lean_ctor_get(v___x_5008_, 0);
lean_inc_ref(v_env_5009_);
lean_dec(v___x_5008_);
v___x_5010_ = l_Lean_Environment_header(v_env_5007_);
lean_dec_ref(v_env_5007_);
v_isModule_5011_ = lean_ctor_get_uint8(v___x_5010_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_5010_);
if (v_isModule_5011_ == 0)
{
lean_dec_ref(v_env_5009_);
lean_dec_ref(v_val_5004_);
v___y_4895_ = v___x_4973_;
v___y_4896_ = v___f_5005_;
v___y_4897_ = v_a_4947_;
v___y_4898_ = v___x_4953_;
goto v___jp_4894_;
}
else
{
uint8_t v_isExporting_5012_; 
v_isExporting_5012_ = lean_ctor_get_uint8(v_env_5009_, sizeof(void*)*13);
lean_dec_ref(v_env_5009_);
if (v_isExporting_5012_ == 0)
{
if (v___x_4853_ == 0)
{
lean_object* v___x_5013_; lean_object* v___x_5014_; 
v___x_5013_ = lean_box(0);
v___x_5014_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__10(v_val_5004_, v___f_5005_, v___x_5013_, v_a_4451_, v_a_4452_);
lean_dec_ref(v_val_5004_);
v___y_4875_ = v___x_4953_;
v___y_4876_ = v_a_4947_;
v___y_4877_ = v___x_5014_;
goto v___jp_4874_;
}
else
{
lean_object* v_toConstantVal_5015_; lean_object* v_name_5016_; lean_object* v___x_5017_; lean_object* v___x_5018_; lean_object* v___x_5019_; lean_object* v___x_5020_; lean_object* v___x_5021_; lean_object* v___x_5022_; 
v_toConstantVal_5015_ = lean_ctor_get(v_val_5004_, 0);
v_name_5016_ = lean_ctor_get(v_toConstantVal_5015_, 0);
v___x_5017_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__4, &l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__4_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__4);
lean_inc(v_name_5016_);
v___x_5018_ = l_Lean_MessageData_ofName(v_name_5016_);
v___x_5019_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5019_, 0, v___x_5017_);
lean_ctor_set(v___x_5019_, 1, v___x_5018_);
v___x_5020_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3);
v___x_5021_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5021_, 0, v___x_5019_);
lean_ctor_set(v___x_5021_, 1, v___x_5020_);
v___x_5022_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4626_, v___x_5021_, v_a_4451_, v_a_4452_);
if (lean_obj_tag(v___x_5022_) == 0)
{
lean_object* v_a_5023_; lean_object* v___x_5024_; 
v_a_5023_ = lean_ctor_get(v___x_5022_, 0);
lean_inc(v_a_5023_);
lean_dec_ref_known(v___x_5022_, 1);
v___x_5024_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__10(v_val_5004_, v___f_5005_, v_a_5023_, v_a_4451_, v_a_4452_);
lean_dec_ref(v_val_5004_);
v___y_4875_ = v___x_4953_;
v___y_4876_ = v_a_4947_;
v___y_4877_ = v___x_5024_;
goto v___jp_4874_;
}
else
{
lean_object* v_a_5025_; 
lean_dec_ref(v___f_5005_);
lean_dec_ref(v_val_5004_);
v_a_5025_ = lean_ctor_get(v___x_5022_, 0);
lean_inc(v_a_5025_);
lean_dec_ref_known(v___x_5022_, 1);
v___y_4870_ = v___x_4953_;
v___y_4871_ = v_a_4947_;
v_a_4872_ = v_a_5025_;
goto v___jp_4869_;
}
}
}
else
{
lean_dec_ref(v_val_5004_);
v___y_4895_ = v___x_4973_;
v___y_4896_ = v___f_5005_;
v___y_4897_ = v_a_4947_;
v___y_4898_ = v___x_4953_;
goto v___jp_4894_;
}
}
}
else
{
lean_dec(v___x_5008_);
lean_dec_ref(v_env_5007_);
lean_dec_ref(v_val_5004_);
v___y_4895_ = v___x_4973_;
v___y_4896_ = v___f_5005_;
v___y_4897_ = v_a_4947_;
v___y_4898_ = v___x_4953_;
goto v___jp_4894_;
}
}
case 0:
{
lean_object* v_val_5026_; lean_object* v_toConstantVal_5027_; lean_object* v_name_5028_; lean_object* v___x_5030_; 
lean_dec_ref(v___f_4976_);
v_val_5026_ = lean_ctor_get(v_decl_4449_, 0);
v_toConstantVal_5027_ = lean_ctor_get(v_val_5026_, 0);
v_name_5028_ = lean_ctor_get(v_toConstantVal_5027_, 0);
lean_inc_ref(v_val_5026_);
if (v_isShared_4950_ == 0)
{
lean_ctor_set(v___x_4949_, 0, v_val_5026_);
v___x_5030_ = v___x_4949_;
goto v_reusejp_5029_;
}
else
{
lean_object* v_reuseFailAlloc_5036_; 
v_reuseFailAlloc_5036_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5036_, 0, v_val_5026_);
v___x_5030_ = v_reuseFailAlloc_5036_;
goto v_reusejp_5029_;
}
v_reusejp_5029_:
{
uint8_t v___x_5031_; lean_object* v___x_5032_; lean_object* v___x_5033_; lean_object* v___x_5034_; lean_object* v___x_5035_; 
v___x_5031_ = 2;
v___x_5032_ = lean_box(v___x_5031_);
v___x_5033_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5033_, 0, v___x_5030_);
lean_ctor_set(v___x_5033_, 1, v___x_5032_);
lean_inc(v_name_5028_);
v___x_5034_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5034_, 0, v_name_5028_);
lean_ctor_set(v___x_5034_, 1, v___x_5033_);
v___x_5035_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9(v_decl_4449_, v_hasTrace_4483_, v___x_4952_, v_cls_4626_, v___x_4969_, v___x_4973_, v___x_5034_, v___x_4973_, v_a_4451_, v_a_4452_);
v___y_4875_ = v___x_4953_;
v___y_4876_ = v_a_4947_;
v___y_4877_ = v___x_5035_;
goto v___jp_4874_;
}
}
default: 
{
lean_object* v___x_5037_; 
lean_dec_ref(v___f_4976_);
lean_del_object(v___x_4949_);
lean_inc(v_decl_4449_);
v___x_5037_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4(v_decl_4449_, v_cls_4626_, v_decl_4449_, v_a_4451_, v_a_4452_);
lean_dec(v_decl_4449_);
v___y_4875_ = v___x_4953_;
v___y_4876_ = v_a_4947_;
v___y_4877_ = v___x_5037_;
goto v___jp_4874_;
}
}
}
}
}
else
{
lean_object* v___x_5041_; lean_object* v___x_5042_; lean_object* v_env_5043_; lean_object* v_nextMacroScope_5044_; lean_object* v_ngen_5045_; lean_object* v_auxDeclNGen_5046_; lean_object* v_traceState_5047_; lean_object* v_recordedDeps_5048_; lean_object* v_messages_5049_; lean_object* v_infoState_5050_; lean_object* v_snapshotTasks_5051_; lean_object* v___x_5053_; uint8_t v_isShared_5054_; uint8_t v_isSharedCheck_5126_; 
v___x_5041_ = lean_io_get_num_heartbeats();
v___x_5042_ = lean_st_ref_take(v_a_4452_);
v_env_5043_ = lean_ctor_get(v___x_5042_, 0);
v_nextMacroScope_5044_ = lean_ctor_get(v___x_5042_, 1);
v_ngen_5045_ = lean_ctor_get(v___x_5042_, 2);
v_auxDeclNGen_5046_ = lean_ctor_get(v___x_5042_, 3);
v_traceState_5047_ = lean_ctor_get(v___x_5042_, 4);
v_recordedDeps_5048_ = lean_ctor_get(v___x_5042_, 6);
v_messages_5049_ = lean_ctor_get(v___x_5042_, 7);
v_infoState_5050_ = lean_ctor_get(v___x_5042_, 8);
v_snapshotTasks_5051_ = lean_ctor_get(v___x_5042_, 9);
v_isSharedCheck_5126_ = !lean_is_exclusive(v___x_5042_);
if (v_isSharedCheck_5126_ == 0)
{
lean_object* v_unused_5127_; 
v_unused_5127_ = lean_ctor_get(v___x_5042_, 5);
lean_dec(v_unused_5127_);
v___x_5053_ = v___x_5042_;
v_isShared_5054_ = v_isSharedCheck_5126_;
goto v_resetjp_5052_;
}
else
{
lean_inc(v_snapshotTasks_5051_);
lean_inc(v_infoState_5050_);
lean_inc(v_messages_5049_);
lean_inc(v_recordedDeps_5048_);
lean_inc(v_traceState_5047_);
lean_inc(v_auxDeclNGen_5046_);
lean_inc(v_ngen_5045_);
lean_inc(v_nextMacroScope_5044_);
lean_inc(v_env_5043_);
lean_dec(v___x_5042_);
v___x_5053_ = lean_box(0);
v_isShared_5054_ = v_isSharedCheck_5126_;
goto v_resetjp_5052_;
}
v_resetjp_5052_:
{
lean_object* v___x_5055_; lean_object* v___x_5056_; lean_object* v___x_5057_; lean_object* v___x_5059_; 
lean_inc(v_decl_4449_);
v___x_5055_ = l_Lean_Declaration_getNames(v_decl_4449_);
v___x_5056_ = l_List_foldl___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__1(v_env_5043_, v___x_5055_);
v___x_5057_ = lean_obj_once(&l_Lean_snapshotEnvLinterOptions___closed__2, &l_Lean_snapshotEnvLinterOptions___closed__2_once, _init_l_Lean_snapshotEnvLinterOptions___closed__2);
if (v_isShared_5054_ == 0)
{
lean_ctor_set(v___x_5053_, 5, v___x_5057_);
lean_ctor_set(v___x_5053_, 0, v___x_5056_);
v___x_5059_ = v___x_5053_;
goto v_reusejp_5058_;
}
else
{
lean_object* v_reuseFailAlloc_5125_; 
v_reuseFailAlloc_5125_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_5125_, 0, v___x_5056_);
lean_ctor_set(v_reuseFailAlloc_5125_, 1, v_nextMacroScope_5044_);
lean_ctor_set(v_reuseFailAlloc_5125_, 2, v_ngen_5045_);
lean_ctor_set(v_reuseFailAlloc_5125_, 3, v_auxDeclNGen_5046_);
lean_ctor_set(v_reuseFailAlloc_5125_, 4, v_traceState_5047_);
lean_ctor_set(v_reuseFailAlloc_5125_, 5, v___x_5057_);
lean_ctor_set(v_reuseFailAlloc_5125_, 6, v_recordedDeps_5048_);
lean_ctor_set(v_reuseFailAlloc_5125_, 7, v_messages_5049_);
lean_ctor_set(v_reuseFailAlloc_5125_, 8, v_infoState_5050_);
lean_ctor_set(v_reuseFailAlloc_5125_, 9, v_snapshotTasks_5051_);
v___x_5059_ = v_reuseFailAlloc_5125_;
goto v_reusejp_5058_;
}
v_reusejp_5058_:
{
lean_object* v___x_5060_; lean_object* v___x_5061_; lean_object* v___x_5062_; lean_object* v___f_5063_; 
v___x_5060_ = lean_st_ref_put(v_a_4452_, v___x_5059_);
v___x_5061_ = lean_box(0);
v___x_5062_ = lean_box(v___x_4952_);
lean_inc(v_decl_4449_);
v___f_5063_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__14___boxed), 10, 5);
lean_closure_set(v___f_5063_, 0, v_decl_4449_);
lean_closure_set(v___f_5063_, 1, v___x_5062_);
lean_closure_set(v___f_5063_, 2, v_cls_4626_);
lean_closure_set(v___f_5063_, 3, v___x_5057_);
lean_closure_set(v___f_5063_, 4, v___x_5061_);
switch(lean_obj_tag(v_decl_4449_))
{
case 2:
{
lean_object* v_val_5064_; lean_object* v___f_5065_; lean_object* v___x_5066_; 
lean_del_object(v___x_4949_);
v_val_5064_ = lean_ctor_get(v_decl_4449_, 0);
lean_inc_ref_n(v_val_5064_, 2);
lean_dec_ref_known(v_decl_4449_, 1);
v___f_5065_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__6___boxed), 7, 2);
lean_closure_set(v___f_5065_, 0, v_val_5064_);
lean_closure_set(v___f_5065_, 1, v___f_5063_);
v___x_5066_ = lean_st_ref_get(v_a_4452_);
if (v_forceExpose_4450_ == 0)
{
lean_object* v_env_5067_; lean_object* v___x_5068_; uint8_t v_isModule_5069_; 
v_env_5067_ = lean_ctor_get(v___x_5066_, 0);
lean_inc_ref(v_env_5067_);
lean_dec(v___x_5066_);
v___x_5068_ = l_Lean_Environment_header(v_env_5067_);
lean_dec_ref(v_env_5067_);
v_isModule_5069_ = lean_ctor_get_uint8(v___x_5068_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_5068_);
if (v_isModule_5069_ == 0)
{
lean_dec_ref(v_val_5064_);
v___y_4939_ = v___f_5065_;
v___y_4940_ = v___x_5041_;
v___y_4941_ = v_a_4947_;
v___y_4942_ = v___x_5061_;
goto v___jp_4938_;
}
else
{
if (v___x_4853_ == 0)
{
lean_object* v___x_5070_; lean_object* v___x_5071_; 
v___x_5070_ = lean_box(0);
v___x_5071_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__13(v_val_5064_, v___f_5065_, v___x_5070_, v_a_4451_, v_a_4452_);
lean_dec_ref(v_val_5064_);
v___y_4919_ = v___x_5041_;
v___y_4920_ = v_a_4947_;
v___y_4921_ = v___x_5071_;
goto v___jp_4918_;
}
else
{
lean_object* v_toConstantVal_5072_; lean_object* v_name_5073_; lean_object* v___x_5074_; lean_object* v___x_5075_; lean_object* v___x_5076_; lean_object* v___x_5077_; lean_object* v___x_5078_; lean_object* v___x_5079_; 
v_toConstantVal_5072_ = lean_ctor_get(v_val_5064_, 0);
v_name_5073_ = lean_ctor_get(v_toConstantVal_5072_, 0);
v___x_5074_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__2, &l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__2_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__2);
lean_inc(v_name_5073_);
v___x_5075_ = l_Lean_MessageData_ofName(v_name_5073_);
v___x_5076_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5076_, 0, v___x_5074_);
lean_ctor_set(v___x_5076_, 1, v___x_5075_);
v___x_5077_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3);
v___x_5078_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5078_, 0, v___x_5076_);
lean_ctor_set(v___x_5078_, 1, v___x_5077_);
v___x_5079_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4626_, v___x_5078_, v_a_4451_, v_a_4452_);
if (lean_obj_tag(v___x_5079_) == 0)
{
lean_object* v_a_5080_; lean_object* v___x_5081_; 
v_a_5080_ = lean_ctor_get(v___x_5079_, 0);
lean_inc(v_a_5080_);
lean_dec_ref_known(v___x_5079_, 1);
v___x_5081_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__13(v_val_5064_, v___f_5065_, v_a_5080_, v_a_4451_, v_a_4452_);
lean_dec_ref(v_val_5064_);
v___y_4919_ = v___x_5041_;
v___y_4920_ = v_a_4947_;
v___y_4921_ = v___x_5081_;
goto v___jp_4918_;
}
else
{
lean_object* v_a_5082_; 
lean_dec_ref(v___f_5065_);
lean_dec_ref(v_val_5064_);
v_a_5082_ = lean_ctor_get(v___x_5079_, 0);
lean_inc(v_a_5082_);
lean_dec_ref_known(v___x_5079_, 1);
v___y_4914_ = v___x_5041_;
v___y_4915_ = v_a_4947_;
v_a_4916_ = v_a_5082_;
goto v___jp_4913_;
}
}
}
}
else
{
lean_dec(v___x_5066_);
lean_dec_ref(v_val_5064_);
v___y_4939_ = v___f_5065_;
v___y_4940_ = v___x_5041_;
v___y_4941_ = v_a_4947_;
v___y_4942_ = v___x_5061_;
goto v___jp_4938_;
}
}
case 1:
{
lean_object* v_val_5083_; lean_object* v___x_5084_; 
lean_del_object(v___x_4949_);
v_val_5083_ = lean_ctor_get(v_decl_4449_, 0);
lean_inc_ref(v_val_5083_);
lean_dec_ref_known(v_decl_4449_, 1);
v___x_5084_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__11(v___f_5063_, v_forceExpose_4450_, v___x_5061_, v_cls_4626_, v_val_5083_, v_a_4451_, v_a_4452_);
v___y_4919_ = v___x_5041_;
v___y_4920_ = v_a_4947_;
v___y_4921_ = v___x_5084_;
goto v___jp_4918_;
}
case 5:
{
lean_object* v_defns_5085_; 
lean_del_object(v___x_4949_);
v_defns_5085_ = lean_ctor_get(v_decl_4449_, 0);
if (lean_obj_tag(v_defns_5085_) == 1)
{
lean_object* v_tail_5086_; 
v_tail_5086_ = lean_ctor_get(v_defns_5085_, 1);
if (lean_obj_tag(v_tail_5086_) == 0)
{
lean_object* v_head_5087_; lean_object* v___x_5088_; 
lean_inc_ref(v_defns_5085_);
lean_dec_ref_known(v_decl_4449_, 1);
v_head_5087_ = lean_ctor_get(v_defns_5085_, 0);
lean_inc(v_head_5087_);
lean_dec_ref_known(v_defns_5085_, 2);
v___x_5088_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__11(v___f_5063_, v_forceExpose_4450_, v___x_5061_, v_cls_4626_, v_head_5087_, v_a_4451_, v_a_4452_);
v___y_4919_ = v___x_5041_;
v___y_4920_ = v_a_4947_;
v___y_4921_ = v___x_5088_;
goto v___jp_4918_;
}
else
{
lean_object* v___x_5089_; 
lean_dec_ref(v___f_5063_);
lean_inc_ref(v_decl_4449_);
v___x_5089_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4(v_decl_4449_, v_cls_4626_, v_decl_4449_, v_a_4451_, v_a_4452_);
lean_dec_ref_known(v_decl_4449_, 1);
v___y_4919_ = v___x_5041_;
v___y_4920_ = v_a_4947_;
v___y_4921_ = v___x_5089_;
goto v___jp_4918_;
}
}
else
{
lean_object* v___x_5090_; 
lean_dec_ref(v___f_5063_);
lean_inc_ref(v_decl_4449_);
v___x_5090_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4(v_decl_4449_, v_cls_4626_, v_decl_4449_, v_a_4451_, v_a_4452_);
lean_dec_ref_known(v_decl_4449_, 1);
v___y_4919_ = v___x_5041_;
v___y_4920_ = v_a_4947_;
v___y_4921_ = v___x_5090_;
goto v___jp_4918_;
}
}
case 3:
{
lean_object* v_val_5091_; lean_object* v___f_5092_; lean_object* v___x_5093_; lean_object* v_env_5094_; lean_object* v___x_5095_; 
lean_del_object(v___x_4949_);
v_val_5091_ = lean_ctor_get(v_decl_4449_, 0);
lean_inc_ref_n(v_val_5091_, 2);
lean_dec_ref_known(v_decl_4449_, 1);
v___f_5092_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__8___boxed), 7, 2);
lean_closure_set(v___f_5092_, 0, v_val_5091_);
lean_closure_set(v___f_5092_, 1, v___f_5063_);
v___x_5093_ = lean_st_ref_get(v_a_4452_);
v_env_5094_ = lean_ctor_get(v___x_5093_, 0);
lean_inc_ref(v_env_5094_);
lean_dec(v___x_5093_);
v___x_5095_ = lean_st_ref_get(v_a_4452_);
if (v_forceExpose_4450_ == 0)
{
lean_object* v_env_5096_; lean_object* v___x_5097_; uint8_t v_isModule_5098_; 
v_env_5096_ = lean_ctor_get(v___x_5095_, 0);
lean_inc_ref(v_env_5096_);
lean_dec(v___x_5095_);
v___x_5097_ = l_Lean_Environment_header(v_env_5094_);
lean_dec_ref(v_env_5094_);
v_isModule_5098_ = lean_ctor_get_uint8(v___x_5097_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_5097_);
if (v_isModule_5098_ == 0)
{
lean_dec_ref(v_env_5096_);
lean_dec_ref(v_val_5091_);
v___y_4932_ = v___f_5092_;
v___y_4933_ = v___x_5041_;
v___y_4934_ = v_a_4947_;
v___y_4935_ = v___x_5061_;
goto v___jp_4931_;
}
else
{
uint8_t v_isExporting_5099_; 
v_isExporting_5099_ = lean_ctor_get_uint8(v_env_5096_, sizeof(void*)*13);
lean_dec_ref(v_env_5096_);
if (v_isExporting_5099_ == 0)
{
if (v___x_4853_ == 0)
{
lean_object* v___x_5100_; lean_object* v___x_5101_; 
v___x_5100_ = lean_box(0);
v___x_5101_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__10(v_val_5091_, v___f_5092_, v___x_5100_, v_a_4451_, v_a_4452_);
lean_dec_ref(v_val_5091_);
v___y_4919_ = v___x_5041_;
v___y_4920_ = v_a_4947_;
v___y_4921_ = v___x_5101_;
goto v___jp_4918_;
}
else
{
lean_object* v_toConstantVal_5102_; lean_object* v_name_5103_; lean_object* v___x_5104_; lean_object* v___x_5105_; lean_object* v___x_5106_; lean_object* v___x_5107_; lean_object* v___x_5108_; lean_object* v___x_5109_; 
v_toConstantVal_5102_ = lean_ctor_get(v_val_5091_, 0);
v_name_5103_ = lean_ctor_get(v_toConstantVal_5102_, 0);
v___x_5104_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__4, &l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__4_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__4);
lean_inc(v_name_5103_);
v___x_5105_ = l_Lean_MessageData_ofName(v_name_5103_);
v___x_5106_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5106_, 0, v___x_5104_);
lean_ctor_set(v___x_5106_, 1, v___x_5105_);
v___x_5107_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3);
v___x_5108_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5108_, 0, v___x_5106_);
lean_ctor_set(v___x_5108_, 1, v___x_5107_);
v___x_5109_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4626_, v___x_5108_, v_a_4451_, v_a_4452_);
if (lean_obj_tag(v___x_5109_) == 0)
{
lean_object* v_a_5110_; lean_object* v___x_5111_; 
v_a_5110_ = lean_ctor_get(v___x_5109_, 0);
lean_inc(v_a_5110_);
lean_dec_ref_known(v___x_5109_, 1);
v___x_5111_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__10(v_val_5091_, v___f_5092_, v_a_5110_, v_a_4451_, v_a_4452_);
lean_dec_ref(v_val_5091_);
v___y_4919_ = v___x_5041_;
v___y_4920_ = v_a_4947_;
v___y_4921_ = v___x_5111_;
goto v___jp_4918_;
}
else
{
lean_object* v_a_5112_; 
lean_dec_ref(v___f_5092_);
lean_dec_ref(v_val_5091_);
v_a_5112_ = lean_ctor_get(v___x_5109_, 0);
lean_inc(v_a_5112_);
lean_dec_ref_known(v___x_5109_, 1);
v___y_4914_ = v___x_5041_;
v___y_4915_ = v_a_4947_;
v_a_4916_ = v_a_5112_;
goto v___jp_4913_;
}
}
}
else
{
lean_dec_ref(v_val_5091_);
v___y_4932_ = v___f_5092_;
v___y_4933_ = v___x_5041_;
v___y_4934_ = v_a_4947_;
v___y_4935_ = v___x_5061_;
goto v___jp_4931_;
}
}
}
else
{
lean_dec(v___x_5095_);
lean_dec_ref(v_env_5094_);
lean_dec_ref(v_val_5091_);
v___y_4932_ = v___f_5092_;
v___y_4933_ = v___x_5041_;
v___y_4934_ = v_a_4947_;
v___y_4935_ = v___x_5061_;
goto v___jp_4931_;
}
}
case 0:
{
lean_object* v_val_5113_; lean_object* v_toConstantVal_5114_; lean_object* v_name_5115_; lean_object* v___x_5117_; 
lean_dec_ref(v___f_5063_);
v_val_5113_ = lean_ctor_get(v_decl_4449_, 0);
v_toConstantVal_5114_ = lean_ctor_get(v_val_5113_, 0);
v_name_5115_ = lean_ctor_get(v_toConstantVal_5114_, 0);
lean_inc_ref(v_val_5113_);
if (v_isShared_4950_ == 0)
{
lean_ctor_set(v___x_4949_, 0, v_val_5113_);
v___x_5117_ = v___x_4949_;
goto v_reusejp_5116_;
}
else
{
lean_object* v_reuseFailAlloc_5123_; 
v_reuseFailAlloc_5123_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5123_, 0, v_val_5113_);
v___x_5117_ = v_reuseFailAlloc_5123_;
goto v_reusejp_5116_;
}
v_reusejp_5116_:
{
uint8_t v___x_5118_; lean_object* v___x_5119_; lean_object* v___x_5120_; lean_object* v___x_5121_; lean_object* v___x_5122_; 
v___x_5118_ = 2;
v___x_5119_ = lean_box(v___x_5118_);
v___x_5120_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5120_, 0, v___x_5117_);
lean_ctor_set(v___x_5120_, 1, v___x_5119_);
lean_inc(v_name_5115_);
v___x_5121_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5121_, 0, v_name_5115_);
lean_ctor_set(v___x_5121_, 1, v___x_5120_);
v___x_5122_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__14(v_decl_4449_, v___x_4952_, v_cls_4626_, v___x_5057_, v___x_5061_, v___x_5121_, v___x_5061_, v_a_4451_, v_a_4452_);
v___y_4919_ = v___x_5041_;
v___y_4920_ = v_a_4947_;
v___y_4921_ = v___x_5122_;
goto v___jp_4918_;
}
}
default: 
{
lean_object* v___x_5124_; 
lean_dec_ref(v___f_5063_);
lean_del_object(v___x_4949_);
lean_inc(v_decl_4449_);
v___x_5124_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4(v_decl_4449_, v_cls_4626_, v_decl_4449_, v_a_4451_, v_a_4452_);
lean_dec(v_decl_4449_);
v___y_4919_ = v___x_5041_;
v___y_4920_ = v_a_4947_;
v___y_4921_ = v___x_5124_;
goto v___jp_4918_;
}
}
}
}
}
}
}
}
v___jp_4454_:
{
lean_object* v___x_4458_; lean_object* v___x_4460_; uint8_t v_isShared_4461_; uint8_t v_isSharedCheck_4465_; 
v___x_4458_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_4455_, v___y_4456_);
v_isSharedCheck_4465_ = !lean_is_exclusive(v___x_4458_);
if (v_isSharedCheck_4465_ == 0)
{
lean_object* v_unused_4466_; 
v_unused_4466_ = lean_ctor_get(v___x_4458_, 0);
lean_dec(v_unused_4466_);
v___x_4460_ = v___x_4458_;
v_isShared_4461_ = v_isSharedCheck_4465_;
goto v_resetjp_4459_;
}
else
{
lean_dec(v___x_4458_);
v___x_4460_ = lean_box(0);
v_isShared_4461_ = v_isSharedCheck_4465_;
goto v_resetjp_4459_;
}
v_resetjp_4459_:
{
lean_object* v___x_4463_; 
if (v_isShared_4461_ == 0)
{
lean_ctor_set_tag(v___x_4460_, 1);
lean_ctor_set(v___x_4460_, 0, v_a_4457_);
v___x_4463_ = v___x_4460_;
goto v_reusejp_4462_;
}
else
{
lean_object* v_reuseFailAlloc_4464_; 
v_reuseFailAlloc_4464_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4464_, 0, v_a_4457_);
v___x_4463_ = v_reuseFailAlloc_4464_;
goto v_reusejp_4462_;
}
v_reusejp_4462_:
{
return v___x_4463_;
}
}
}
v___jp_4467_:
{
lean_object* v___x_4471_; lean_object* v___x_4473_; uint8_t v_isShared_4474_; uint8_t v_isSharedCheck_4478_; 
v___x_4471_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_4469_, v___y_4468_);
v_isSharedCheck_4478_ = !lean_is_exclusive(v___x_4471_);
if (v_isSharedCheck_4478_ == 0)
{
lean_object* v_unused_4479_; 
v_unused_4479_ = lean_ctor_get(v___x_4471_, 0);
lean_dec(v_unused_4479_);
v___x_4473_ = v___x_4471_;
v_isShared_4474_ = v_isSharedCheck_4478_;
goto v_resetjp_4472_;
}
else
{
lean_dec(v___x_4471_);
v___x_4473_ = lean_box(0);
v_isShared_4474_ = v_isSharedCheck_4478_;
goto v_resetjp_4472_;
}
v_resetjp_4472_:
{
lean_object* v___x_4476_; 
if (v_isShared_4474_ == 0)
{
lean_ctor_set_tag(v___x_4473_, 1);
lean_ctor_set(v___x_4473_, 0, v_a_4470_);
v___x_4476_ = v___x_4473_;
goto v_reusejp_4475_;
}
else
{
lean_object* v_reuseFailAlloc_4477_; 
v_reuseFailAlloc_4477_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4477_, 0, v_a_4470_);
v___x_4476_ = v_reuseFailAlloc_4477_;
goto v_reusejp_4475_;
}
v_reusejp_4475_:
{
return v___x_4476_;
}
}
}
v___jp_4484_:
{
lean_object* v___x_4497_; 
lean_inc_ref(v___y_4493_);
v___x_4497_ = l_Lean_Environment_AddConstAsyncResult_commitConst(v___y_4488_, v___y_4493_, v___y_4490_, v___y_4496_);
if (lean_obj_tag(v___x_4497_) == 0)
{
lean_object* v___x_4498_; lean_object* v___x_4500_; uint8_t v_isShared_4501_; uint8_t v_isSharedCheck_4553_; 
lean_dec_ref_known(v___x_4497_, 1);
lean_dec(v___y_4494_);
lean_inc_ref(v___y_4489_);
v___x_4498_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_4489_, v___y_4485_);
v_isSharedCheck_4553_ = !lean_is_exclusive(v___x_4498_);
if (v_isSharedCheck_4553_ == 0)
{
lean_object* v_unused_4554_; 
v_unused_4554_ = lean_ctor_get(v___x_4498_, 0);
lean_dec(v_unused_4554_);
v___x_4500_ = v___x_4498_;
v_isShared_4501_ = v_isSharedCheck_4553_;
goto v_resetjp_4499_;
}
else
{
lean_dec(v___x_4498_);
v___x_4500_ = lean_box(0);
v_isShared_4501_ = v_isSharedCheck_4553_;
goto v_resetjp_4499_;
}
v_resetjp_4499_:
{
lean_object* v___x_4502_; lean_object* v___x_4503_; uint8_t v___x_4504_; 
v___x_4502_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_4487_);
v___x_4503_ = l_Lean_Elab_async;
v___x_4504_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v___x_4502_, v___x_4503_);
lean_dec_ref(v___x_4502_);
if (v___x_4504_ == 0)
{
lean_object* v___x_4505_; lean_object* v_r_4506_; 
lean_del_object(v___x_4500_);
lean_dec_ref(v___y_4495_);
lean_dec_ref(v___y_4491_);
v___x_4505_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_4493_, v___y_4485_);
lean_dec_ref(v___x_4505_);
v_r_4506_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_4449_, v___y_4487_, v___y_4485_);
if (lean_obj_tag(v_r_4506_) == 0)
{
lean_object* v_a_4507_; lean_object* v___x_4509_; uint8_t v_isShared_4510_; uint8_t v_isSharedCheck_4525_; 
v_a_4507_ = lean_ctor_get(v_r_4506_, 0);
v_isSharedCheck_4525_ = !lean_is_exclusive(v_r_4506_);
if (v_isSharedCheck_4525_ == 0)
{
v___x_4509_ = v_r_4506_;
v_isShared_4510_ = v_isSharedCheck_4525_;
goto v_resetjp_4508_;
}
else
{
lean_inc(v_a_4507_);
lean_dec(v_r_4506_);
v___x_4509_ = lean_box(0);
v_isShared_4510_ = v_isSharedCheck_4525_;
goto v_resetjp_4508_;
}
v_resetjp_4508_:
{
lean_object* v___x_4512_; 
lean_inc(v_a_4507_);
if (v_isShared_4510_ == 0)
{
lean_ctor_set_tag(v___x_4509_, 1);
v___x_4512_ = v___x_4509_;
goto v_reusejp_4511_;
}
else
{
lean_object* v_reuseFailAlloc_4524_; 
v_reuseFailAlloc_4524_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4524_, 0, v_a_4507_);
v___x_4512_ = v_reuseFailAlloc_4524_;
goto v_reusejp_4511_;
}
v_reusejp_4511_:
{
lean_object* v___x_4513_; 
v___x_4513_ = lean_apply_2(v___y_4492_, v___x_4512_, lean_box(0));
if (lean_obj_tag(v___x_4513_) == 0)
{
lean_object* v___x_4514_; lean_object* v___x_4516_; uint8_t v_isShared_4517_; uint8_t v_isSharedCheck_4521_; 
lean_dec_ref_known(v___x_4513_, 1);
v___x_4514_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_4489_, v___y_4485_);
v_isSharedCheck_4521_ = !lean_is_exclusive(v___x_4514_);
if (v_isSharedCheck_4521_ == 0)
{
lean_object* v_unused_4522_; 
v_unused_4522_ = lean_ctor_get(v___x_4514_, 0);
lean_dec(v_unused_4522_);
v___x_4516_ = v___x_4514_;
v_isShared_4517_ = v_isSharedCheck_4521_;
goto v_resetjp_4515_;
}
else
{
lean_dec(v___x_4514_);
v___x_4516_ = lean_box(0);
v_isShared_4517_ = v_isSharedCheck_4521_;
goto v_resetjp_4515_;
}
v_resetjp_4515_:
{
lean_object* v___x_4519_; 
if (v_isShared_4517_ == 0)
{
lean_ctor_set(v___x_4516_, 0, v_a_4507_);
v___x_4519_ = v___x_4516_;
goto v_reusejp_4518_;
}
else
{
lean_object* v_reuseFailAlloc_4520_; 
v_reuseFailAlloc_4520_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4520_, 0, v_a_4507_);
v___x_4519_ = v_reuseFailAlloc_4520_;
goto v_reusejp_4518_;
}
v_reusejp_4518_:
{
return v___x_4519_;
}
}
}
else
{
lean_object* v_a_4523_; 
lean_dec(v_a_4507_);
v_a_4523_ = lean_ctor_get(v___x_4513_, 0);
lean_inc(v_a_4523_);
lean_dec_ref_known(v___x_4513_, 1);
v___y_4468_ = v___y_4485_;
v___y_4469_ = v___y_4489_;
v_a_4470_ = v_a_4523_;
goto v___jp_4467_;
}
}
}
}
else
{
lean_object* v_a_4526_; lean_object* v___x_4527_; lean_object* v___x_4528_; 
v_a_4526_ = lean_ctor_get(v_r_4506_, 0);
lean_inc(v_a_4526_);
lean_dec_ref_known(v_r_4506_, 1);
v___x_4527_ = lean_box(0);
v___x_4528_ = lean_apply_2(v___y_4492_, v___x_4527_, lean_box(0));
if (lean_obj_tag(v___x_4528_) == 0)
{
lean_dec_ref_known(v___x_4528_, 1);
v___y_4468_ = v___y_4485_;
v___y_4469_ = v___y_4489_;
v_a_4470_ = v_a_4526_;
goto v___jp_4467_;
}
else
{
lean_object* v_a_4529_; 
lean_dec(v_a_4526_);
v_a_4529_ = lean_ctor_get(v___x_4528_, 0);
lean_inc(v_a_4529_);
lean_dec_ref_known(v___x_4528_, 1);
v___y_4468_ = v___y_4485_;
v___y_4469_ = v___y_4489_;
v_a_4470_ = v_a_4529_;
goto v___jp_4467_;
}
}
}
else
{
lean_object* v___x_4530_; lean_object* v___x_4532_; 
lean_dec_ref(v___y_4493_);
lean_dec_ref(v___y_4492_);
lean_dec_ref(v___y_4489_);
lean_dec(v_decl_4449_);
v___x_4530_ = l_IO_CancelToken_new();
if (v_isShared_4501_ == 0)
{
lean_ctor_set_tag(v___x_4500_, 1);
lean_ctor_set(v___x_4500_, 0, v___x_4530_);
v___x_4532_ = v___x_4500_;
goto v_reusejp_4531_;
}
else
{
lean_object* v_reuseFailAlloc_4552_; 
v_reuseFailAlloc_4552_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4552_, 0, v___x_4530_);
v___x_4532_ = v_reuseFailAlloc_4552_;
goto v_reusejp_4531_;
}
v_reusejp_4531_:
{
lean_object* v___x_4533_; lean_object* v___x_4534_; lean_object* v___x_4535_; lean_object* v___x_4536_; 
v___x_4533_ = lean_unsigned_to_nat(0u);
v___x_4534_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__1));
v___x_4535_ = l_Lean_Name_toString(v___x_4534_, v___y_4486_);
lean_inc_ref(v___x_4532_);
v___x_4536_ = l_Lean_Core_wrapAsyncAsSnapshot___redArg(v___y_4491_, v___x_4532_, v___x_4535_, v___y_4487_, v___y_4485_);
if (lean_obj_tag(v___x_4536_) == 0)
{
lean_object* v_a_4537_; lean_object* v_checked_4538_; lean_object* v___x_4539_; lean_object* v___x_4540_; lean_object* v___x_4541_; lean_object* v___x_4542_; lean_object* v___x_4543_; 
v_a_4537_ = lean_ctor_get(v___x_4536_, 0);
lean_inc(v_a_4537_);
lean_dec_ref_known(v___x_4536_, 1);
v_checked_4538_ = lean_ctor_get(v___y_4495_, 2);
lean_inc_ref(v_checked_4538_);
lean_dec_ref(v___y_4495_);
v___x_4539_ = lean_io_map_task(v_a_4537_, v_checked_4538_, v___x_4533_, v_hasTrace_4483_);
v___x_4540_ = lean_box(0);
v___x_4541_ = lean_box(2);
v___x_4542_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_4542_, 0, v___x_4540_);
lean_ctor_set(v___x_4542_, 1, v___x_4541_);
lean_ctor_set(v___x_4542_, 2, v___x_4532_);
lean_ctor_set(v___x_4542_, 3, v___x_4539_);
v___x_4543_ = l_Lean_Core_logSnapshotTask___redArg(v___x_4542_, v___y_4485_);
return v___x_4543_;
}
else
{
lean_object* v_a_4544_; lean_object* v___x_4546_; uint8_t v_isShared_4547_; uint8_t v_isSharedCheck_4551_; 
lean_dec_ref(v___x_4532_);
lean_dec_ref(v___y_4495_);
v_a_4544_ = lean_ctor_get(v___x_4536_, 0);
v_isSharedCheck_4551_ = !lean_is_exclusive(v___x_4536_);
if (v_isSharedCheck_4551_ == 0)
{
v___x_4546_ = v___x_4536_;
v_isShared_4547_ = v_isSharedCheck_4551_;
goto v_resetjp_4545_;
}
else
{
lean_inc(v_a_4544_);
lean_dec(v___x_4536_);
v___x_4546_ = lean_box(0);
v_isShared_4547_ = v_isSharedCheck_4551_;
goto v_resetjp_4545_;
}
v_resetjp_4545_:
{
lean_object* v___x_4549_; 
if (v_isShared_4547_ == 0)
{
v___x_4549_ = v___x_4546_;
goto v_reusejp_4548_;
}
else
{
lean_object* v_reuseFailAlloc_4550_; 
v_reuseFailAlloc_4550_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4550_, 0, v_a_4544_);
v___x_4549_ = v_reuseFailAlloc_4550_;
goto v_reusejp_4548_;
}
v_reusejp_4548_:
{
return v___x_4549_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_4555_; lean_object* v___x_4557_; uint8_t v_isShared_4558_; uint8_t v_isSharedCheck_4566_; 
lean_dec_ref(v___y_4495_);
lean_dec_ref(v___y_4493_);
lean_dec_ref(v___y_4492_);
lean_dec_ref(v___y_4491_);
lean_dec_ref(v___y_4489_);
lean_dec(v_decl_4449_);
v_a_4555_ = lean_ctor_get(v___x_4497_, 0);
v_isSharedCheck_4566_ = !lean_is_exclusive(v___x_4497_);
if (v_isSharedCheck_4566_ == 0)
{
v___x_4557_ = v___x_4497_;
v_isShared_4558_ = v_isSharedCheck_4566_;
goto v_resetjp_4556_;
}
else
{
lean_inc(v_a_4555_);
lean_dec(v___x_4497_);
v___x_4557_ = lean_box(0);
v_isShared_4558_ = v_isSharedCheck_4566_;
goto v_resetjp_4556_;
}
v_resetjp_4556_:
{
lean_object* v___x_4559_; lean_object* v___x_4560_; lean_object* v___x_4561_; lean_object* v___x_4562_; lean_object* v___x_4564_; 
v___x_4559_ = lean_io_error_to_string(v_a_4555_);
v___x_4560_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4560_, 0, v___x_4559_);
v___x_4561_ = l_Lean_MessageData_ofFormat(v___x_4560_);
v___x_4562_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4562_, 0, v___y_4494_);
lean_ctor_set(v___x_4562_, 1, v___x_4561_);
if (v_isShared_4558_ == 0)
{
lean_ctor_set(v___x_4557_, 0, v___x_4562_);
v___x_4564_ = v___x_4557_;
goto v_reusejp_4563_;
}
else
{
lean_object* v_reuseFailAlloc_4565_; 
v_reuseFailAlloc_4565_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4565_, 0, v___x_4562_);
v___x_4564_ = v_reuseFailAlloc_4565_;
goto v_reusejp_4563_;
}
v_reusejp_4563_:
{
return v___x_4564_;
}
}
}
}
v___jp_4567_:
{
lean_object* v_ref_4576_; uint8_t v___x_4577_; lean_object* v___x_4578_; 
v_ref_4576_ = lean_ctor_get(v___y_4571_, 2);
v___x_4577_ = 1;
lean_inc_ref(v___y_4574_);
v___x_4578_ = l_Lean_Environment_addConstAsync(v___y_4574_, v___y_4572_, v___y_4573_, v___y_4575_, v_hasTrace_4483_, v___x_4577_);
if (lean_obj_tag(v___x_4578_) == 0)
{
lean_object* v_a_4579_; lean_object* v_mainEnv_4580_; lean_object* v_asyncEnv_4581_; lean_object* v___f_4582_; lean_object* v___f_4583_; lean_object* v___x_4584_; 
v_a_4579_ = lean_ctor_get(v___x_4578_, 0);
lean_inc_n(v_a_4579_, 3);
lean_dec_ref_known(v___x_4578_, 1);
v_mainEnv_4580_ = lean_ctor_get(v_a_4579_, 0);
lean_inc_ref(v_mainEnv_4580_);
v_asyncEnv_4581_ = lean_ctor_get(v_a_4579_, 1);
lean_inc_ref_n(v_asyncEnv_4581_, 2);
lean_inc(v_ref_4576_);
lean_inc(v___y_4569_);
v___f_4582_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__0___boxed), 5, 3);
lean_closure_set(v___f_4582_, 0, v___y_4569_);
lean_closure_set(v___f_4582_, 1, v_a_4579_);
lean_closure_set(v___f_4582_, 2, v_ref_4576_);
lean_inc(v_decl_4449_);
v___f_4583_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__2___boxed), 7, 3);
lean_closure_set(v___f_4583_, 0, v_a_4579_);
lean_closure_set(v___f_4583_, 1, v_asyncEnv_4581_);
lean_closure_set(v___f_4583_, 2, v_decl_4449_);
v___x_4584_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4584_, 0, v___y_4570_);
if (lean_obj_tag(v___y_4568_) == 0)
{
lean_inc(v_ref_4576_);
lean_inc_ref(v___x_4584_);
v___y_4485_ = v___y_4569_;
v___y_4486_ = v___x_4577_;
v___y_4487_ = v___y_4571_;
v___y_4488_ = v_a_4579_;
v___y_4489_ = v_mainEnv_4580_;
v___y_4490_ = v___x_4584_;
v___y_4491_ = v___f_4583_;
v___y_4492_ = v___f_4582_;
v___y_4493_ = v_asyncEnv_4581_;
v___y_4494_ = v_ref_4576_;
v___y_4495_ = v___y_4574_;
v___y_4496_ = v___x_4584_;
goto v___jp_4484_;
}
else
{
lean_inc(v_ref_4576_);
v___y_4485_ = v___y_4569_;
v___y_4486_ = v___x_4577_;
v___y_4487_ = v___y_4571_;
v___y_4488_ = v_a_4579_;
v___y_4489_ = v_mainEnv_4580_;
v___y_4490_ = v___x_4584_;
v___y_4491_ = v___f_4583_;
v___y_4492_ = v___f_4582_;
v___y_4493_ = v_asyncEnv_4581_;
v___y_4494_ = v_ref_4576_;
v___y_4495_ = v___y_4574_;
v___y_4496_ = v___y_4568_;
goto v___jp_4484_;
}
}
else
{
lean_object* v_a_4585_; lean_object* v___x_4587_; uint8_t v_isShared_4588_; uint8_t v_isSharedCheck_4596_; 
lean_dec_ref(v___y_4574_);
lean_dec_ref(v___y_4570_);
lean_dec(v___y_4568_);
lean_dec(v_decl_4449_);
v_a_4585_ = lean_ctor_get(v___x_4578_, 0);
v_isSharedCheck_4596_ = !lean_is_exclusive(v___x_4578_);
if (v_isSharedCheck_4596_ == 0)
{
v___x_4587_ = v___x_4578_;
v_isShared_4588_ = v_isSharedCheck_4596_;
goto v_resetjp_4586_;
}
else
{
lean_inc(v_a_4585_);
lean_dec(v___x_4578_);
v___x_4587_ = lean_box(0);
v_isShared_4588_ = v_isSharedCheck_4596_;
goto v_resetjp_4586_;
}
v_resetjp_4586_:
{
lean_object* v___x_4589_; lean_object* v___x_4590_; lean_object* v___x_4591_; lean_object* v___x_4592_; lean_object* v___x_4594_; 
v___x_4589_ = lean_io_error_to_string(v_a_4585_);
v___x_4590_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4590_, 0, v___x_4589_);
v___x_4591_ = l_Lean_MessageData_ofFormat(v___x_4590_);
lean_inc(v_ref_4576_);
v___x_4592_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4592_, 0, v_ref_4576_);
lean_ctor_set(v___x_4592_, 1, v___x_4591_);
if (v_isShared_4588_ == 0)
{
lean_ctor_set(v___x_4587_, 0, v___x_4592_);
v___x_4594_ = v___x_4587_;
goto v_reusejp_4593_;
}
else
{
lean_object* v_reuseFailAlloc_4595_; 
v_reuseFailAlloc_4595_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4595_, 0, v___x_4592_);
v___x_4594_ = v_reuseFailAlloc_4595_;
goto v_reusejp_4593_;
}
v_reusejp_4593_:
{
return v___x_4594_;
}
}
}
}
v___jp_4597_:
{
lean_object* v___x_4604_; 
v___x_4604_ = lean_st_ref_get(v___y_4603_);
if (lean_obj_tag(v_exportedInfo_x3f_4601_) == 0)
{
lean_object* v_env_4605_; lean_object* v___x_4606_; 
v_env_4605_ = lean_ctor_get(v___x_4604_, 0);
lean_inc_ref(v_env_4605_);
lean_dec(v___x_4604_);
v___x_4606_ = lean_box(0);
v___y_4568_ = v_exportedInfo_x3f_4601_;
v___y_4569_ = v___y_4603_;
v___y_4570_ = v___y_4598_;
v___y_4571_ = v___y_4602_;
v___y_4572_ = v___y_4599_;
v___y_4573_ = v___y_4600_;
v___y_4574_ = v_env_4605_;
v___y_4575_ = v___x_4606_;
goto v___jp_4567_;
}
else
{
lean_object* v_env_4607_; lean_object* v_val_4608_; uint8_t v___x_4609_; lean_object* v___x_4610_; lean_object* v___x_4611_; 
v_env_4607_ = lean_ctor_get(v___x_4604_, 0);
lean_inc_ref(v_env_4607_);
lean_dec(v___x_4604_);
v_val_4608_ = lean_ctor_get(v_exportedInfo_x3f_4601_, 0);
v___x_4609_ = l_Lean_ConstantKind_ofConstantInfo(v_val_4608_);
v___x_4610_ = lean_box(v___x_4609_);
v___x_4611_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4611_, 0, v___x_4610_);
v___y_4568_ = v_exportedInfo_x3f_4601_;
v___y_4569_ = v___y_4603_;
v___y_4570_ = v___y_4598_;
v___y_4571_ = v___y_4602_;
v___y_4572_ = v___y_4599_;
v___y_4573_ = v___y_4600_;
v___y_4574_ = v_env_4607_;
v___y_4575_ = v___x_4611_;
goto v___jp_4567_;
}
}
v___jp_4612_:
{
lean_object* v___x_4618_; 
lean_inc_ref(v___y_4613_);
v___x_4618_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4618_, 0, v___y_4613_);
v___y_4598_ = v___y_4613_;
v___y_4599_ = v___y_4614_;
v___y_4600_ = v___y_4615_;
v_exportedInfo_x3f_4601_ = v___x_4618_;
v___y_4602_ = v___y_4616_;
v___y_4603_ = v___y_4617_;
goto v___jp_4597_;
}
v___jp_4619_:
{
lean_object* v___x_4625_; 
lean_inc_ref(v___y_4620_);
v___x_4625_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4625_, 0, v___y_4620_);
v___y_4598_ = v___y_4620_;
v___y_4599_ = v___y_4621_;
v___y_4600_ = v___y_4622_;
v_exportedInfo_x3f_4601_ = v___x_4625_;
v___y_4602_ = v___y_4623_;
v___y_4603_ = v___y_4624_;
goto v___jp_4597_;
}
v___jp_4627_:
{
lean_object* v___x_4632_; uint8_t v___x_4633_; 
v___x_4632_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0, &l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0);
v___x_4633_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4630_, v_options_4629_, v___x_4632_);
if (v___x_4633_ == 0)
{
lean_object* v___x_4634_; 
v___x_4634_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_4449_, v___y_4628_, v___y_4631_);
return v___x_4634_;
}
else
{
lean_object* v___x_4635_; lean_object* v___x_4636_; 
v___x_4635_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4___closed__1, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4___closed__1_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4___closed__1);
v___x_4636_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4626_, v___x_4635_, v___y_4628_, v___y_4631_);
if (lean_obj_tag(v___x_4636_) == 0)
{
lean_object* v___x_4637_; 
lean_dec_ref_known(v___x_4636_, 1);
v___x_4637_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_4449_, v___y_4628_, v___y_4631_);
return v___x_4637_;
}
else
{
lean_dec(v_decl_4449_);
return v___x_4636_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___boxed(lean_object* v_decl_5498_, lean_object* v_forceExpose_5499_, lean_object* v_a_5500_, lean_object* v_a_5501_, lean_object* v_a_5502_){
_start:
{
uint8_t v_forceExpose_boxed_5503_; lean_object* v_res_5504_; 
v_forceExpose_boxed_5503_ = lean_unbox(v_forceExpose_5499_);
v_res_5504_ = l___private_Lean_AddDecl_0__Lean_addDeclCore(v_decl_5498_, v_forceExpose_boxed_5503_, v_a_5500_, v_a_5501_);
lean_dec(v_a_5501_);
lean_dec_ref(v_a_5500_);
return v_res_5504_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3(lean_object* v_opt_5505_, lean_object* v___y_5506_, lean_object* v___y_5507_){
_start:
{
lean_object* v___x_5509_; 
v___x_5509_ = l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3___redArg(v_opt_5505_, v___y_5506_);
return v___x_5509_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3___boxed(lean_object* v_opt_5510_, lean_object* v___y_5511_, lean_object* v___y_5512_, lean_object* v___y_5513_){
_start:
{
lean_object* v_res_5514_; 
v_res_5514_ = l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3(v_opt_5510_, v___y_5511_, v___y_5512_);
lean_dec(v___y_5512_);
lean_dec_ref(v___y_5511_);
lean_dec_ref(v_opt_5510_);
return v_res_5514_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_addDecl_spec__0(lean_object* v_x_5515_, lean_object* v_x_5516_, lean_object* v___y_5517_, lean_object* v___y_5518_){
_start:
{
if (lean_obj_tag(v_x_5515_) == 0)
{
lean_object* v___x_5520_; lean_object* v___x_5521_; 
v___x_5520_ = l_List_reverse___redArg(v_x_5516_);
v___x_5521_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5521_, 0, v___x_5520_);
return v___x_5521_;
}
else
{
lean_object* v_head_5522_; lean_object* v_tail_5523_; lean_object* v___x_5525_; uint8_t v_isShared_5526_; uint8_t v_isSharedCheck_5541_; 
v_head_5522_ = lean_ctor_get(v_x_5515_, 0);
v_tail_5523_ = lean_ctor_get(v_x_5515_, 1);
v_isSharedCheck_5541_ = !lean_is_exclusive(v_x_5515_);
if (v_isSharedCheck_5541_ == 0)
{
v___x_5525_ = v_x_5515_;
v_isShared_5526_ = v_isSharedCheck_5541_;
goto v_resetjp_5524_;
}
else
{
lean_inc(v_tail_5523_);
lean_inc(v_head_5522_);
lean_dec(v_x_5515_);
v___x_5525_ = lean_box(0);
v_isShared_5526_ = v_isSharedCheck_5541_;
goto v_resetjp_5524_;
}
v_resetjp_5524_:
{
lean_object* v___x_5527_; 
v___x_5527_ = l_Lean_snapshotEnvLinterOptions(v_head_5522_, v___y_5517_, v___y_5518_);
if (lean_obj_tag(v___x_5527_) == 0)
{
lean_object* v_a_5528_; lean_object* v___x_5530_; 
v_a_5528_ = lean_ctor_get(v___x_5527_, 0);
lean_inc(v_a_5528_);
lean_dec_ref_known(v___x_5527_, 1);
if (v_isShared_5526_ == 0)
{
lean_ctor_set(v___x_5525_, 1, v_x_5516_);
lean_ctor_set(v___x_5525_, 0, v_a_5528_);
v___x_5530_ = v___x_5525_;
goto v_reusejp_5529_;
}
else
{
lean_object* v_reuseFailAlloc_5532_; 
v_reuseFailAlloc_5532_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5532_, 0, v_a_5528_);
lean_ctor_set(v_reuseFailAlloc_5532_, 1, v_x_5516_);
v___x_5530_ = v_reuseFailAlloc_5532_;
goto v_reusejp_5529_;
}
v_reusejp_5529_:
{
v_x_5515_ = v_tail_5523_;
v_x_5516_ = v___x_5530_;
goto _start;
}
}
else
{
lean_object* v_a_5533_; lean_object* v___x_5535_; uint8_t v_isShared_5536_; uint8_t v_isSharedCheck_5540_; 
lean_del_object(v___x_5525_);
lean_dec(v_tail_5523_);
lean_dec(v_x_5516_);
v_a_5533_ = lean_ctor_get(v___x_5527_, 0);
v_isSharedCheck_5540_ = !lean_is_exclusive(v___x_5527_);
if (v_isSharedCheck_5540_ == 0)
{
v___x_5535_ = v___x_5527_;
v_isShared_5536_ = v_isSharedCheck_5540_;
goto v_resetjp_5534_;
}
else
{
lean_inc(v_a_5533_);
lean_dec(v___x_5527_);
v___x_5535_ = lean_box(0);
v_isShared_5536_ = v_isSharedCheck_5540_;
goto v_resetjp_5534_;
}
v_resetjp_5534_:
{
lean_object* v___x_5538_; 
if (v_isShared_5536_ == 0)
{
v___x_5538_ = v___x_5535_;
goto v_reusejp_5537_;
}
else
{
lean_object* v_reuseFailAlloc_5539_; 
v_reuseFailAlloc_5539_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5539_, 0, v_a_5533_);
v___x_5538_ = v_reuseFailAlloc_5539_;
goto v_reusejp_5537_;
}
v_reusejp_5537_:
{
return v___x_5538_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_addDecl_spec__0___boxed(lean_object* v_x_5542_, lean_object* v_x_5543_, lean_object* v___y_5544_, lean_object* v___y_5545_, lean_object* v___y_5546_){
_start:
{
lean_object* v_res_5547_; 
v_res_5547_ = l_List_mapM_loop___at___00Lean_addDecl_spec__0(v_x_5542_, v_x_5543_, v___y_5544_, v___y_5545_);
lean_dec(v___y_5545_);
lean_dec_ref(v___y_5544_);
return v_res_5547_;
}
}
LEAN_EXPORT lean_object* l_Lean_addDecl(lean_object* v_decl_5548_, uint8_t v_forceExpose_5549_, lean_object* v_a_5550_, lean_object* v_a_5551_){
_start:
{
lean_object* v___x_5553_; 
lean_inc(v_decl_5548_);
v___x_5553_ = l___private_Lean_AddDecl_0__Lean_addDeclCore(v_decl_5548_, v_forceExpose_5549_, v_a_5550_, v_a_5551_);
if (lean_obj_tag(v___x_5553_) == 0)
{
lean_object* v___x_5554_; lean_object* v___x_5555_; lean_object* v___x_5556_; lean_object* v___x_5557_; 
lean_dec_ref_known(v___x_5553_, 1);
v___x_5554_ = l_Lean_Declaration_getTopLevelNames(v_decl_5548_);
v___x_5555_ = lean_box(0);
v___x_5556_ = lean_box(0);
v___x_5557_ = l_List_mapM_loop___at___00Lean_addDecl_spec__0(v___x_5554_, v___x_5555_, v_a_5550_, v_a_5551_);
if (lean_obj_tag(v___x_5557_) == 0)
{
lean_object* v___x_5559_; uint8_t v_isShared_5560_; uint8_t v_isSharedCheck_5564_; 
v_isSharedCheck_5564_ = !lean_is_exclusive(v___x_5557_);
if (v_isSharedCheck_5564_ == 0)
{
lean_object* v_unused_5565_; 
v_unused_5565_ = lean_ctor_get(v___x_5557_, 0);
lean_dec(v_unused_5565_);
v___x_5559_ = v___x_5557_;
v_isShared_5560_ = v_isSharedCheck_5564_;
goto v_resetjp_5558_;
}
else
{
lean_dec(v___x_5557_);
v___x_5559_ = lean_box(0);
v_isShared_5560_ = v_isSharedCheck_5564_;
goto v_resetjp_5558_;
}
v_resetjp_5558_:
{
lean_object* v___x_5562_; 
if (v_isShared_5560_ == 0)
{
lean_ctor_set(v___x_5559_, 0, v___x_5556_);
v___x_5562_ = v___x_5559_;
goto v_reusejp_5561_;
}
else
{
lean_object* v_reuseFailAlloc_5563_; 
v_reuseFailAlloc_5563_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5563_, 0, v___x_5556_);
v___x_5562_ = v_reuseFailAlloc_5563_;
goto v_reusejp_5561_;
}
v_reusejp_5561_:
{
return v___x_5562_;
}
}
}
else
{
lean_object* v_a_5566_; lean_object* v___x_5568_; uint8_t v_isShared_5569_; uint8_t v_isSharedCheck_5573_; 
v_a_5566_ = lean_ctor_get(v___x_5557_, 0);
v_isSharedCheck_5573_ = !lean_is_exclusive(v___x_5557_);
if (v_isSharedCheck_5573_ == 0)
{
v___x_5568_ = v___x_5557_;
v_isShared_5569_ = v_isSharedCheck_5573_;
goto v_resetjp_5567_;
}
else
{
lean_inc(v_a_5566_);
lean_dec(v___x_5557_);
v___x_5568_ = lean_box(0);
v_isShared_5569_ = v_isSharedCheck_5573_;
goto v_resetjp_5567_;
}
v_resetjp_5567_:
{
lean_object* v___x_5571_; 
if (v_isShared_5569_ == 0)
{
v___x_5571_ = v___x_5568_;
goto v_reusejp_5570_;
}
else
{
lean_object* v_reuseFailAlloc_5572_; 
v_reuseFailAlloc_5572_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5572_, 0, v_a_5566_);
v___x_5571_ = v_reuseFailAlloc_5572_;
goto v_reusejp_5570_;
}
v_reusejp_5570_:
{
return v___x_5571_;
}
}
}
}
else
{
lean_dec(v_decl_5548_);
return v___x_5553_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_addDecl___boxed(lean_object* v_decl_5574_, lean_object* v_forceExpose_5575_, lean_object* v_a_5576_, lean_object* v_a_5577_, lean_object* v_a_5578_){
_start:
{
uint8_t v_forceExpose_boxed_5579_; lean_object* v_res_5580_; 
v_forceExpose_boxed_5579_ = lean_unbox(v_forceExpose_5575_);
v_res_5580_ = l_Lean_addDecl(v_decl_5574_, v_forceExpose_boxed_5579_, v_a_5576_, v_a_5577_);
lean_dec(v_a_5577_);
lean_dec_ref(v_a_5576_);
return v_res_5580_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_addAndCompile_spec__0___redArg(lean_object* v_as_x27_5581_, lean_object* v_b_5582_, lean_object* v___y_5583_){
_start:
{
if (lean_obj_tag(v_as_x27_5581_) == 0)
{
lean_object* v___x_5585_; 
v___x_5585_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5585_, 0, v_b_5582_);
return v___x_5585_;
}
else
{
lean_object* v_head_5586_; lean_object* v_tail_5587_; lean_object* v___x_5588_; lean_object* v___x_5589_; lean_object* v_env_5590_; lean_object* v_nextMacroScope_5591_; lean_object* v_ngen_5592_; lean_object* v_auxDeclNGen_5593_; lean_object* v_traceState_5594_; lean_object* v_recordedDeps_5595_; lean_object* v_messages_5596_; lean_object* v_infoState_5597_; lean_object* v_snapshotTasks_5598_; lean_object* v___x_5600_; uint8_t v_isShared_5601_; uint8_t v_isSharedCheck_5609_; 
v_head_5586_ = lean_ctor_get(v_as_x27_5581_, 0);
v_tail_5587_ = lean_ctor_get(v_as_x27_5581_, 1);
v___x_5588_ = lean_box(0);
v___x_5589_ = lean_st_ref_take(v___y_5583_);
v_env_5590_ = lean_ctor_get(v___x_5589_, 0);
v_nextMacroScope_5591_ = lean_ctor_get(v___x_5589_, 1);
v_ngen_5592_ = lean_ctor_get(v___x_5589_, 2);
v_auxDeclNGen_5593_ = lean_ctor_get(v___x_5589_, 3);
v_traceState_5594_ = lean_ctor_get(v___x_5589_, 4);
v_recordedDeps_5595_ = lean_ctor_get(v___x_5589_, 6);
v_messages_5596_ = lean_ctor_get(v___x_5589_, 7);
v_infoState_5597_ = lean_ctor_get(v___x_5589_, 8);
v_snapshotTasks_5598_ = lean_ctor_get(v___x_5589_, 9);
v_isSharedCheck_5609_ = !lean_is_exclusive(v___x_5589_);
if (v_isSharedCheck_5609_ == 0)
{
lean_object* v_unused_5610_; 
v_unused_5610_ = lean_ctor_get(v___x_5589_, 5);
lean_dec(v_unused_5610_);
v___x_5600_ = v___x_5589_;
v_isShared_5601_ = v_isSharedCheck_5609_;
goto v_resetjp_5599_;
}
else
{
lean_inc(v_snapshotTasks_5598_);
lean_inc(v_infoState_5597_);
lean_inc(v_messages_5596_);
lean_inc(v_recordedDeps_5595_);
lean_inc(v_traceState_5594_);
lean_inc(v_auxDeclNGen_5593_);
lean_inc(v_ngen_5592_);
lean_inc(v_nextMacroScope_5591_);
lean_inc(v_env_5590_);
lean_dec(v___x_5589_);
v___x_5600_ = lean_box(0);
v_isShared_5601_ = v_isSharedCheck_5609_;
goto v_resetjp_5599_;
}
v_resetjp_5599_:
{
lean_object* v___x_5602_; lean_object* v___x_5603_; lean_object* v___x_5605_; 
lean_inc(v_head_5586_);
v___x_5602_ = l_Lean_markMeta(v_env_5590_, v_head_5586_);
v___x_5603_ = lean_obj_once(&l_Lean_snapshotEnvLinterOptions___closed__2, &l_Lean_snapshotEnvLinterOptions___closed__2_once, _init_l_Lean_snapshotEnvLinterOptions___closed__2);
if (v_isShared_5601_ == 0)
{
lean_ctor_set(v___x_5600_, 5, v___x_5603_);
lean_ctor_set(v___x_5600_, 0, v___x_5602_);
v___x_5605_ = v___x_5600_;
goto v_reusejp_5604_;
}
else
{
lean_object* v_reuseFailAlloc_5608_; 
v_reuseFailAlloc_5608_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_5608_, 0, v___x_5602_);
lean_ctor_set(v_reuseFailAlloc_5608_, 1, v_nextMacroScope_5591_);
lean_ctor_set(v_reuseFailAlloc_5608_, 2, v_ngen_5592_);
lean_ctor_set(v_reuseFailAlloc_5608_, 3, v_auxDeclNGen_5593_);
lean_ctor_set(v_reuseFailAlloc_5608_, 4, v_traceState_5594_);
lean_ctor_set(v_reuseFailAlloc_5608_, 5, v___x_5603_);
lean_ctor_set(v_reuseFailAlloc_5608_, 6, v_recordedDeps_5595_);
lean_ctor_set(v_reuseFailAlloc_5608_, 7, v_messages_5596_);
lean_ctor_set(v_reuseFailAlloc_5608_, 8, v_infoState_5597_);
lean_ctor_set(v_reuseFailAlloc_5608_, 9, v_snapshotTasks_5598_);
v___x_5605_ = v_reuseFailAlloc_5608_;
goto v_reusejp_5604_;
}
v_reusejp_5604_:
{
lean_object* v___x_5606_; 
v___x_5606_ = lean_st_ref_put(v___y_5583_, v___x_5605_);
v_as_x27_5581_ = v_tail_5587_;
v_b_5582_ = v___x_5588_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_addAndCompile_spec__0___redArg___boxed(lean_object* v_as_x27_5611_, lean_object* v_b_5612_, lean_object* v___y_5613_, lean_object* v___y_5614_){
_start:
{
lean_object* v_res_5615_; 
v_res_5615_ = l_List_forIn_x27_loop___at___00Lean_addAndCompile_spec__0___redArg(v_as_x27_5611_, v_b_5612_, v___y_5613_);
lean_dec(v___y_5613_);
lean_dec(v_as_x27_5611_);
return v_res_5615_;
}
}
LEAN_EXPORT lean_object* l_Lean_addAndCompile(lean_object* v_decl_5616_, uint8_t v_logCompileErrors_5617_, uint8_t v_markMeta_5618_, lean_object* v_a_5619_, lean_object* v_a_5620_){
_start:
{
uint8_t v___x_5622_; lean_object* v___x_5623_; 
v___x_5622_ = 0;
lean_inc(v_decl_5616_);
v___x_5623_ = l_Lean_addDecl(v_decl_5616_, v___x_5622_, v_a_5619_, v_a_5620_);
if (lean_obj_tag(v___x_5623_) == 0)
{
lean_dec_ref_known(v___x_5623_, 1);
if (v_markMeta_5618_ == 0)
{
lean_object* v___x_5624_; 
v___x_5624_ = l_Lean_compileDecl(v_decl_5616_, v_logCompileErrors_5617_, v_a_5619_, v_a_5620_);
return v___x_5624_;
}
else
{
lean_object* v___x_5625_; lean_object* v___x_5626_; lean_object* v___x_5627_; lean_object* v___x_5628_; 
lean_inc(v_decl_5616_);
v___x_5625_ = l_Lean_Declaration_getNames(v_decl_5616_);
v___x_5626_ = lean_box(0);
v___x_5627_ = l_List_forIn_x27_loop___at___00Lean_addAndCompile_spec__0___redArg(v___x_5625_, v___x_5626_, v_a_5620_);
lean_dec(v___x_5625_);
lean_dec_ref(v___x_5627_);
v___x_5628_ = l_Lean_compileDecl(v_decl_5616_, v_logCompileErrors_5617_, v_a_5619_, v_a_5620_);
return v___x_5628_;
}
}
else
{
lean_dec(v_decl_5616_);
return v___x_5623_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_addAndCompile___boxed(lean_object* v_decl_5629_, lean_object* v_logCompileErrors_5630_, lean_object* v_markMeta_5631_, lean_object* v_a_5632_, lean_object* v_a_5633_, lean_object* v_a_5634_){
_start:
{
uint8_t v_logCompileErrors_boxed_5635_; uint8_t v_markMeta_boxed_5636_; lean_object* v_res_5637_; 
v_logCompileErrors_boxed_5635_ = lean_unbox(v_logCompileErrors_5630_);
v_markMeta_boxed_5636_ = lean_unbox(v_markMeta_5631_);
v_res_5637_ = l_Lean_addAndCompile(v_decl_5629_, v_logCompileErrors_boxed_5635_, v_markMeta_boxed_5636_, v_a_5632_, v_a_5633_);
lean_dec(v_a_5633_);
lean_dec_ref(v_a_5632_);
return v_res_5637_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_addAndCompile_spec__0(lean_object* v_as_5638_, lean_object* v_as_x27_5639_, lean_object* v_b_5640_, lean_object* v_a_5641_, lean_object* v___y_5642_, lean_object* v___y_5643_){
_start:
{
lean_object* v___x_5645_; 
v___x_5645_ = l_List_forIn_x27_loop___at___00Lean_addAndCompile_spec__0___redArg(v_as_x27_5639_, v_b_5640_, v___y_5643_);
return v___x_5645_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_addAndCompile_spec__0___boxed(lean_object* v_as_5646_, lean_object* v_as_x27_5647_, lean_object* v_b_5648_, lean_object* v_a_5649_, lean_object* v___y_5650_, lean_object* v___y_5651_, lean_object* v___y_5652_){
_start:
{
lean_object* v_res_5653_; 
v_res_5653_ = l_List_forIn_x27_loop___at___00Lean_addAndCompile_spec__0(v_as_5646_, v_as_x27_5647_, v_b_5648_, v_a_5649_, v___y_5650_, v___y_5651_);
lean_dec(v___y_5651_);
lean_dec_ref(v___y_5650_);
lean_dec(v_as_x27_5647_);
lean_dec(v_as_5646_);
return v_res_5653_;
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
