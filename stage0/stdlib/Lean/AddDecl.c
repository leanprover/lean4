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
lean_object* l_Lean_Environment_header(lean_object*);
uint8_t l_Lean_instBEqDefinitionSafety_beq(uint8_t, uint8_t);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
extern lean_object* l___private_Lean_OriginalConstKind_0__Lean_privateConstKindsExt;
lean_object* l_Lean_MapDeclarationExtension_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
extern lean_object* l_Lean_Linter_instInhabitedLinterSetsState_default;
extern lean_object* l_Lean_Linter_linterSetsExt;
lean_object* l_Lean_PersistentEnvExtension_getState___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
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
lean_object* l_String_Slice_Pos_get_x3f(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_snapshotEnvLinterOptions_spec__0_spec__0___redArg(lean_object* v_o_98_, lean_object* v___y_99_){
_start:
{
lean_object* v___x_101_; lean_object* v___x_102_; lean_object* v_env_103_; lean_object* v___x_104_; lean_object* v_toEnvExtension_105_; lean_object* v_asyncMode_106_; lean_object* v___x_107_; uint8_t v___x_108_; lean_object* v___x_109_; lean_object* v_merged_110_; lean_object* v___x_112_; uint8_t v_isShared_113_; uint8_t v_isSharedCheck_118_; 
v___x_101_ = l_Lean_Linter_instInhabitedLinterSetsState_default;
v___x_102_ = lean_st_ref_get(v___y_99_);
v_env_103_ = lean_ctor_get(v___x_102_, 0);
lean_inc_ref(v_env_103_);
lean_dec(v___x_102_);
v___x_104_ = l_Lean_Linter_linterSetsExt;
v_toEnvExtension_105_ = lean_ctor_get(v___x_104_, 0);
v_asyncMode_106_ = lean_ctor_get(v_toEnvExtension_105_, 2);
v___x_107_ = lean_box(0);
v___x_108_ = 0;
v___x_109_ = l_Lean_PersistentEnvExtension_getState___redArg(v___x_101_, v___x_104_, v_env_103_, v_asyncMode_106_, v___x_107_, v___x_108_);
v_merged_110_ = lean_ctor_get(v___x_109_, 0);
v_isSharedCheck_118_ = !lean_is_exclusive(v___x_109_);
if (v_isSharedCheck_118_ == 0)
{
lean_object* v_unused_119_; 
v_unused_119_ = lean_ctor_get(v___x_109_, 1);
lean_dec(v_unused_119_);
v___x_112_ = v___x_109_;
v_isShared_113_ = v_isSharedCheck_118_;
goto v_resetjp_111_;
}
else
{
lean_inc(v_merged_110_);
lean_dec(v___x_109_);
v___x_112_ = lean_box(0);
v_isShared_113_ = v_isSharedCheck_118_;
goto v_resetjp_111_;
}
v_resetjp_111_:
{
lean_object* v___x_115_; 
if (v_isShared_113_ == 0)
{
lean_ctor_set(v___x_112_, 1, v_merged_110_);
lean_ctor_set(v___x_112_, 0, v_o_98_);
v___x_115_ = v___x_112_;
goto v_reusejp_114_;
}
else
{
lean_object* v_reuseFailAlloc_117_; 
v_reuseFailAlloc_117_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_117_, 0, v_o_98_);
lean_ctor_set(v_reuseFailAlloc_117_, 1, v_merged_110_);
v___x_115_ = v_reuseFailAlloc_117_;
goto v_reusejp_114_;
}
v_reusejp_114_:
{
lean_object* v___x_116_; 
v___x_116_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_116_, 0, v___x_115_);
return v___x_116_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_snapshotEnvLinterOptions_spec__0_spec__0___redArg___boxed(lean_object* v_o_120_, lean_object* v___y_121_, lean_object* v___y_122_){
_start:
{
lean_object* v_res_123_; 
v_res_123_ = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_snapshotEnvLinterOptions_spec__0_spec__0___redArg(v_o_120_, v___y_121_);
lean_dec(v___y_121_);
return v_res_123_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00Lean_snapshotEnvLinterOptions_spec__0(lean_object* v___y_124_, lean_object* v___y_125_){
_start:
{
lean_object* v___x_127_; lean_object* v___x_128_; 
v___x_127_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_124_);
v___x_128_ = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_snapshotEnvLinterOptions_spec__0_spec__0___redArg(v___x_127_, v___y_125_);
return v___x_128_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00Lean_snapshotEnvLinterOptions_spec__0___boxed(lean_object* v___y_129_, lean_object* v___y_130_, lean_object* v___y_131_){
_start:
{
lean_object* v_res_132_; 
v_res_132_ = l_Lean_Linter_getLinterOptions___at___00Lean_snapshotEnvLinterOptions_spec__0(v___y_129_, v___y_130_);
lean_dec(v___y_130_);
lean_dec_ref(v___y_129_);
return v_res_132_;
}
}
static lean_object* _init_l_Lean_snapshotEnvLinterOptions___closed__0(void){
_start:
{
lean_object* v___x_133_; 
v___x_133_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_133_;
}
}
static lean_object* _init_l_Lean_snapshotEnvLinterOptions___closed__1(void){
_start:
{
lean_object* v___x_134_; lean_object* v___x_135_; 
v___x_134_ = lean_obj_once(&l_Lean_snapshotEnvLinterOptions___closed__0, &l_Lean_snapshotEnvLinterOptions___closed__0_once, _init_l_Lean_snapshotEnvLinterOptions___closed__0);
v___x_135_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_135_, 0, v___x_134_);
return v___x_135_;
}
}
static lean_object* _init_l_Lean_snapshotEnvLinterOptions___closed__2(void){
_start:
{
lean_object* v___x_136_; lean_object* v___x_137_; 
v___x_136_ = lean_obj_once(&l_Lean_snapshotEnvLinterOptions___closed__1, &l_Lean_snapshotEnvLinterOptions___closed__1_once, _init_l_Lean_snapshotEnvLinterOptions___closed__1);
v___x_137_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_137_, 0, v___x_136_);
lean_ctor_set(v___x_137_, 1, v___x_136_);
return v___x_137_;
}
}
LEAN_EXPORT lean_object* l_Lean_snapshotEnvLinterOptions(lean_object* v_declName_138_, lean_object* v_a_139_, lean_object* v_a_140_){
_start:
{
lean_object* v___x_142_; lean_object* v___x_143_; lean_object* v___x_144_; lean_object* v___x_145_; uint8_t v___x_146_; 
v___x_142_ = l_Lean_Linter_envLinterOptionsRef;
v___x_143_ = lean_st_ref_get(v___x_142_);
v___x_144_ = lean_array_get_size(v___x_143_);
v___x_145_ = lean_unsigned_to_nat(0u);
v___x_146_ = lean_nat_dec_eq(v___x_144_, v___x_145_);
if (v___x_146_ == 0)
{
lean_object* v___x_147_; lean_object* v_a_148_; lean_object* v___x_149_; 
v___x_147_ = l_Lean_Linter_getLinterOptions___at___00Lean_snapshotEnvLinterOptions_spec__0(v_a_139_, v_a_140_);
v_a_148_ = lean_ctor_get(v___x_147_, 0);
lean_inc(v_a_148_);
lean_dec_ref(v___x_147_);
lean_inc(v_declName_138_);
v___x_149_ = l_Lean_isAutoDeclOrPrivate__Internal___redArg(v_declName_138_, v_a_140_);
if (lean_obj_tag(v___x_149_) == 0)
{
lean_object* v_a_150_; lean_object* v___x_152_; uint8_t v_isShared_153_; uint8_t v_isSharedCheck_203_; 
v_a_150_ = lean_ctor_get(v___x_149_, 0);
v_isSharedCheck_203_ = !lean_is_exclusive(v___x_149_);
if (v_isSharedCheck_203_ == 0)
{
v___x_152_ = v___x_149_;
v_isShared_153_ = v_isSharedCheck_203_;
goto v_resetjp_151_;
}
else
{
lean_inc(v_a_150_);
lean_dec(v___x_149_);
v___x_152_ = lean_box(0);
v_isShared_153_ = v_isSharedCheck_203_;
goto v_resetjp_151_;
}
v_resetjp_151_:
{
uint8_t v___x_154_; 
v___x_154_ = lean_unbox(v_a_150_);
if (v___x_154_ == 0)
{
lean_object* v___x_155_; size_t v_sz_156_; size_t v___x_157_; lean_object* v___x_158_; 
lean_del_object(v___x_152_);
v___x_155_ = lean_box(1);
v_sz_156_ = lean_array_size(v___x_143_);
v___x_157_ = ((size_t)0ULL);
v___x_158_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_snapshotEnvLinterOptions_spec__1___redArg(v_a_148_, v___x_143_, v_sz_156_, v___x_157_, v___x_155_);
lean_dec(v___x_143_);
lean_dec(v_a_148_);
if (lean_obj_tag(v___x_158_) == 0)
{
lean_object* v_a_159_; lean_object* v___x_161_; uint8_t v_isShared_162_; uint8_t v_isSharedCheck_190_; 
v_a_159_ = lean_ctor_get(v___x_158_, 0);
v_isSharedCheck_190_ = !lean_is_exclusive(v___x_158_);
if (v_isSharedCheck_190_ == 0)
{
v___x_161_ = v___x_158_;
v_isShared_162_ = v_isSharedCheck_190_;
goto v_resetjp_160_;
}
else
{
lean_inc(v_a_159_);
lean_dec(v___x_158_);
v___x_161_ = lean_box(0);
v_isShared_162_ = v_isSharedCheck_190_;
goto v_resetjp_160_;
}
v_resetjp_160_:
{
lean_object* v___x_163_; lean_object* v_env_164_; lean_object* v_nextMacroScope_165_; lean_object* v_ngen_166_; lean_object* v_auxDeclNGen_167_; lean_object* v_traceState_168_; lean_object* v_recordedDeps_169_; lean_object* v_messages_170_; lean_object* v_infoState_171_; lean_object* v_snapshotTasks_172_; lean_object* v___x_174_; uint8_t v_isShared_175_; uint8_t v_isSharedCheck_188_; 
v___x_163_ = lean_st_ref_take(v_a_140_);
v_env_164_ = lean_ctor_get(v___x_163_, 0);
v_nextMacroScope_165_ = lean_ctor_get(v___x_163_, 1);
v_ngen_166_ = lean_ctor_get(v___x_163_, 2);
v_auxDeclNGen_167_ = lean_ctor_get(v___x_163_, 3);
v_traceState_168_ = lean_ctor_get(v___x_163_, 4);
v_recordedDeps_169_ = lean_ctor_get(v___x_163_, 6);
v_messages_170_ = lean_ctor_get(v___x_163_, 7);
v_infoState_171_ = lean_ctor_get(v___x_163_, 8);
v_snapshotTasks_172_ = lean_ctor_get(v___x_163_, 9);
v_isSharedCheck_188_ = !lean_is_exclusive(v___x_163_);
if (v_isSharedCheck_188_ == 0)
{
lean_object* v_unused_189_; 
v_unused_189_ = lean_ctor_get(v___x_163_, 5);
lean_dec(v_unused_189_);
v___x_174_ = v___x_163_;
v_isShared_175_ = v_isSharedCheck_188_;
goto v_resetjp_173_;
}
else
{
lean_inc(v_snapshotTasks_172_);
lean_inc(v_infoState_171_);
lean_inc(v_messages_170_);
lean_inc(v_recordedDeps_169_);
lean_inc(v_traceState_168_);
lean_inc(v_auxDeclNGen_167_);
lean_inc(v_ngen_166_);
lean_inc(v_nextMacroScope_165_);
lean_inc(v_env_164_);
lean_dec(v___x_163_);
v___x_174_ = lean_box(0);
v_isShared_175_ = v_isSharedCheck_188_;
goto v_resetjp_173_;
}
v_resetjp_173_:
{
lean_object* v___x_176_; lean_object* v___x_177_; uint8_t v___x_178_; lean_object* v___x_179_; lean_object* v___x_180_; lean_object* v___x_182_; 
v___x_176_ = lean_box(0);
v___x_177_ = l_Lean_Linter_envLinterSnapshotExt;
v___x_178_ = lean_unbox(v_a_150_);
lean_dec(v_a_150_);
v___x_179_ = l_Lean_MapDeclarationExtension_insert___redArg(v___x_177_, v_env_164_, v_declName_138_, v_a_159_, v___x_178_);
v___x_180_ = lean_obj_once(&l_Lean_snapshotEnvLinterOptions___closed__2, &l_Lean_snapshotEnvLinterOptions___closed__2_once, _init_l_Lean_snapshotEnvLinterOptions___closed__2);
if (v_isShared_175_ == 0)
{
lean_ctor_set(v___x_174_, 5, v___x_180_);
lean_ctor_set(v___x_174_, 0, v___x_179_);
v___x_182_ = v___x_174_;
goto v_reusejp_181_;
}
else
{
lean_object* v_reuseFailAlloc_187_; 
v_reuseFailAlloc_187_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_187_, 0, v___x_179_);
lean_ctor_set(v_reuseFailAlloc_187_, 1, v_nextMacroScope_165_);
lean_ctor_set(v_reuseFailAlloc_187_, 2, v_ngen_166_);
lean_ctor_set(v_reuseFailAlloc_187_, 3, v_auxDeclNGen_167_);
lean_ctor_set(v_reuseFailAlloc_187_, 4, v_traceState_168_);
lean_ctor_set(v_reuseFailAlloc_187_, 5, v___x_180_);
lean_ctor_set(v_reuseFailAlloc_187_, 6, v_recordedDeps_169_);
lean_ctor_set(v_reuseFailAlloc_187_, 7, v_messages_170_);
lean_ctor_set(v_reuseFailAlloc_187_, 8, v_infoState_171_);
lean_ctor_set(v_reuseFailAlloc_187_, 9, v_snapshotTasks_172_);
v___x_182_ = v_reuseFailAlloc_187_;
goto v_reusejp_181_;
}
v_reusejp_181_:
{
lean_object* v___x_183_; lean_object* v___x_185_; 
v___x_183_ = lean_st_ref_put(v_a_140_, v___x_182_);
if (v_isShared_162_ == 0)
{
lean_ctor_set(v___x_161_, 0, v___x_176_);
v___x_185_ = v___x_161_;
goto v_reusejp_184_;
}
else
{
lean_object* v_reuseFailAlloc_186_; 
v_reuseFailAlloc_186_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_186_, 0, v___x_176_);
v___x_185_ = v_reuseFailAlloc_186_;
goto v_reusejp_184_;
}
v_reusejp_184_:
{
return v___x_185_;
}
}
}
}
}
else
{
lean_object* v_a_191_; lean_object* v___x_193_; uint8_t v_isShared_194_; uint8_t v_isSharedCheck_198_; 
lean_dec(v_a_150_);
lean_dec(v_declName_138_);
v_a_191_ = lean_ctor_get(v___x_158_, 0);
v_isSharedCheck_198_ = !lean_is_exclusive(v___x_158_);
if (v_isSharedCheck_198_ == 0)
{
v___x_193_ = v___x_158_;
v_isShared_194_ = v_isSharedCheck_198_;
goto v_resetjp_192_;
}
else
{
lean_inc(v_a_191_);
lean_dec(v___x_158_);
v___x_193_ = lean_box(0);
v_isShared_194_ = v_isSharedCheck_198_;
goto v_resetjp_192_;
}
v_resetjp_192_:
{
lean_object* v___x_196_; 
if (v_isShared_194_ == 0)
{
v___x_196_ = v___x_193_;
goto v_reusejp_195_;
}
else
{
lean_object* v_reuseFailAlloc_197_; 
v_reuseFailAlloc_197_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_197_, 0, v_a_191_);
v___x_196_ = v_reuseFailAlloc_197_;
goto v_reusejp_195_;
}
v_reusejp_195_:
{
return v___x_196_;
}
}
}
}
else
{
lean_object* v___x_199_; lean_object* v___x_201_; 
lean_dec(v_a_150_);
lean_dec(v_a_148_);
lean_dec(v___x_143_);
lean_dec(v_declName_138_);
v___x_199_ = lean_box(0);
if (v_isShared_153_ == 0)
{
lean_ctor_set(v___x_152_, 0, v___x_199_);
v___x_201_ = v___x_152_;
goto v_reusejp_200_;
}
else
{
lean_object* v_reuseFailAlloc_202_; 
v_reuseFailAlloc_202_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_202_, 0, v___x_199_);
v___x_201_ = v_reuseFailAlloc_202_;
goto v_reusejp_200_;
}
v_reusejp_200_:
{
return v___x_201_;
}
}
}
}
else
{
lean_object* v_a_204_; lean_object* v___x_206_; uint8_t v_isShared_207_; uint8_t v_isSharedCheck_211_; 
lean_dec(v_a_148_);
lean_dec(v___x_143_);
lean_dec(v_declName_138_);
v_a_204_ = lean_ctor_get(v___x_149_, 0);
v_isSharedCheck_211_ = !lean_is_exclusive(v___x_149_);
if (v_isSharedCheck_211_ == 0)
{
v___x_206_ = v___x_149_;
v_isShared_207_ = v_isSharedCheck_211_;
goto v_resetjp_205_;
}
else
{
lean_inc(v_a_204_);
lean_dec(v___x_149_);
v___x_206_ = lean_box(0);
v_isShared_207_ = v_isSharedCheck_211_;
goto v_resetjp_205_;
}
v_resetjp_205_:
{
lean_object* v___x_209_; 
if (v_isShared_207_ == 0)
{
v___x_209_ = v___x_206_;
goto v_reusejp_208_;
}
else
{
lean_object* v_reuseFailAlloc_210_; 
v_reuseFailAlloc_210_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_210_, 0, v_a_204_);
v___x_209_ = v_reuseFailAlloc_210_;
goto v_reusejp_208_;
}
v_reusejp_208_:
{
return v___x_209_;
}
}
}
}
else
{
lean_object* v___x_212_; lean_object* v___x_213_; 
lean_dec(v___x_143_);
lean_dec(v_declName_138_);
v___x_212_ = lean_box(0);
v___x_213_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_213_, 0, v___x_212_);
return v___x_213_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_snapshotEnvLinterOptions___boxed(lean_object* v_declName_214_, lean_object* v_a_215_, lean_object* v_a_216_, lean_object* v_a_217_){
_start:
{
lean_object* v_res_218_; 
v_res_218_ = l_Lean_snapshotEnvLinterOptions(v_declName_214_, v_a_215_, v_a_216_);
lean_dec(v_a_216_);
lean_dec_ref(v_a_215_);
return v_res_218_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_snapshotEnvLinterOptions_spec__0_spec__0(lean_object* v_o_219_, lean_object* v___y_220_, lean_object* v___y_221_){
_start:
{
lean_object* v___x_223_; 
v___x_223_ = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_snapshotEnvLinterOptions_spec__0_spec__0___redArg(v_o_219_, v___y_221_);
return v___x_223_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_snapshotEnvLinterOptions_spec__0_spec__0___boxed(lean_object* v_o_224_, lean_object* v___y_225_, lean_object* v___y_226_, lean_object* v___y_227_){
_start:
{
lean_object* v_res_228_; 
v_res_228_ = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_snapshotEnvLinterOptions_spec__0_spec__0(v_o_224_, v___y_225_, v___y_226_);
lean_dec(v___y_226_);
lean_dec_ref(v___y_225_);
return v_res_228_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_snapshotEnvLinterOptions_spec__1(lean_object* v_a_229_, lean_object* v_as_230_, size_t v_sz_231_, size_t v_i_232_, lean_object* v_b_233_, lean_object* v___y_234_, lean_object* v___y_235_){
_start:
{
lean_object* v___x_237_; 
v___x_237_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_snapshotEnvLinterOptions_spec__1___redArg(v_a_229_, v_as_230_, v_sz_231_, v_i_232_, v_b_233_);
return v___x_237_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_snapshotEnvLinterOptions_spec__1___boxed(lean_object* v_a_238_, lean_object* v_as_239_, lean_object* v_sz_240_, lean_object* v_i_241_, lean_object* v_b_242_, lean_object* v___y_243_, lean_object* v___y_244_, lean_object* v___y_245_){
_start:
{
size_t v_sz_boxed_246_; size_t v_i_boxed_247_; lean_object* v_res_248_; 
v_sz_boxed_246_ = lean_unbox_usize(v_sz_240_);
lean_dec(v_sz_240_);
v_i_boxed_247_ = lean_unbox_usize(v_i_241_);
lean_dec(v_i_241_);
v_res_248_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_snapshotEnvLinterOptions_spec__1(v_a_238_, v_as_239_, v_sz_boxed_246_, v_i_boxed_247_, v_b_242_, v___y_243_, v___y_244_);
lean_dec(v___y_244_);
lean_dec_ref(v___y_243_);
lean_dec_ref(v_as_239_);
lean_dec_ref(v_a_238_);
return v_res_248_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_AddDecl_0__Lean_isNamespaceName(lean_object* v_x_249_){
_start:
{
if (lean_obj_tag(v_x_249_) == 1)
{
lean_object* v_pre_250_; 
v_pre_250_ = lean_ctor_get(v_x_249_, 0);
if (lean_obj_tag(v_pre_250_) == 0)
{
uint8_t v___x_251_; 
v___x_251_ = 1;
return v___x_251_;
}
else
{
v_x_249_ = v_pre_250_;
goto _start;
}
}
else
{
uint8_t v___x_253_; 
v___x_253_ = 0;
return v___x_253_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_isNamespaceName___boxed(lean_object* v_x_254_){
_start:
{
uint8_t v_res_255_; lean_object* v_r_256_; 
v_res_255_ = l___private_Lean_AddDecl_0__Lean_isNamespaceName(v_x_254_);
lean_dec(v_x_254_);
v_r_256_ = lean_box(v_res_255_);
return v_r_256_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_registerNamePrefixes_go(lean_object* v_env_257_, lean_object* v_x_258_){
_start:
{
if (lean_obj_tag(v_x_258_) == 1)
{
lean_object* v_pre_259_; uint8_t v___x_260_; 
v_pre_259_ = lean_ctor_get(v_x_258_, 0);
lean_inc(v_pre_259_);
lean_dec_ref_known(v_x_258_, 2);
v___x_260_ = l___private_Lean_AddDecl_0__Lean_isNamespaceName(v_pre_259_);
if (v___x_260_ == 0)
{
lean_dec(v_pre_259_);
return v_env_257_;
}
else
{
lean_object* v___x_261_; 
lean_inc(v_pre_259_);
v___x_261_ = l_Lean_Environment_registerNamespace(v_env_257_, v_pre_259_);
v_env_257_ = v___x_261_;
v_x_258_ = v_pre_259_;
goto _start;
}
}
else
{
lean_dec(v_x_258_);
return v_env_257_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_registerNamePrefixes(lean_object* v_env_263_, lean_object* v_name_264_){
_start:
{
lean_object* v_name_265_; uint32_t v___y_267_; 
v_name_265_ = l_Lean_privateToUserName(v_name_264_);
if (lean_obj_tag(v_name_265_) == 1)
{
lean_object* v_str_271_; lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v___x_274_; lean_object* v___x_275_; 
v_str_271_ = lean_ctor_get(v_name_265_, 1);
v___x_272_ = lean_unsigned_to_nat(0u);
v___x_273_ = lean_string_utf8_byte_size(v_str_271_);
lean_inc_ref(v_str_271_);
v___x_274_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_274_, 0, v_str_271_);
lean_ctor_set(v___x_274_, 1, v___x_272_);
lean_ctor_set(v___x_274_, 2, v___x_273_);
v___x_275_ = l_String_Slice_Pos_get_x3f(v___x_274_, v___x_272_);
lean_dec_ref_known(v___x_274_, 3);
if (lean_obj_tag(v___x_275_) == 0)
{
uint32_t v___x_276_; 
v___x_276_ = 65;
v___y_267_ = v___x_276_;
goto v___jp_266_;
}
else
{
lean_object* v_val_277_; uint32_t v___x_278_; 
v_val_277_ = lean_ctor_get(v___x_275_, 0);
lean_inc(v_val_277_);
lean_dec_ref_known(v___x_275_, 1);
v___x_278_ = lean_unbox_uint32(v_val_277_);
lean_dec(v_val_277_);
v___y_267_ = v___x_278_;
goto v___jp_266_;
}
}
else
{
lean_dec(v_name_265_);
return v_env_263_;
}
v___jp_266_:
{
uint32_t v___x_268_; uint8_t v___x_269_; 
v___x_268_ = 95;
v___x_269_ = lean_uint32_dec_eq(v___y_267_, v___x_268_);
if (v___x_269_ == 0)
{
lean_object* v___x_270_; 
v___x_270_ = l___private_Lean_AddDecl_0__Lean_registerNamePrefixes_go(v_env_263_, v_name_265_);
return v___x_270_;
}
else
{
lean_dec(v_name_265_);
return v_env_263_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4__spec__0(lean_object* v_name_279_, lean_object* v_decl_280_, lean_object* v_ref_281_){
_start:
{
lean_object* v_defValue_283_; lean_object* v_descr_284_; lean_object* v_deprecation_x3f_285_; lean_object* v___x_286_; uint8_t v___x_287_; lean_object* v___x_288_; lean_object* v___x_289_; 
v_defValue_283_ = lean_ctor_get(v_decl_280_, 0);
v_descr_284_ = lean_ctor_get(v_decl_280_, 1);
v_deprecation_x3f_285_ = lean_ctor_get(v_decl_280_, 2);
v___x_286_ = lean_alloc_ctor(1, 0, 1);
v___x_287_ = lean_unbox(v_defValue_283_);
lean_ctor_set_uint8(v___x_286_, 0, v___x_287_);
lean_inc(v_deprecation_x3f_285_);
lean_inc_ref(v_descr_284_);
lean_inc_n(v_name_279_, 2);
v___x_288_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_288_, 0, v_name_279_);
lean_ctor_set(v___x_288_, 1, v_ref_281_);
lean_ctor_set(v___x_288_, 2, v___x_286_);
lean_ctor_set(v___x_288_, 3, v_descr_284_);
lean_ctor_set(v___x_288_, 4, v_deprecation_x3f_285_);
v___x_289_ = lean_register_option(v_name_279_, v___x_288_);
if (lean_obj_tag(v___x_289_) == 0)
{
lean_object* v___x_291_; uint8_t v_isShared_292_; uint8_t v_isSharedCheck_297_; 
v_isSharedCheck_297_ = !lean_is_exclusive(v___x_289_);
if (v_isSharedCheck_297_ == 0)
{
lean_object* v_unused_298_; 
v_unused_298_ = lean_ctor_get(v___x_289_, 0);
lean_dec(v_unused_298_);
v___x_291_ = v___x_289_;
v_isShared_292_ = v_isSharedCheck_297_;
goto v_resetjp_290_;
}
else
{
lean_dec(v___x_289_);
v___x_291_ = lean_box(0);
v_isShared_292_ = v_isSharedCheck_297_;
goto v_resetjp_290_;
}
v_resetjp_290_:
{
lean_object* v___x_293_; lean_object* v___x_295_; 
lean_inc(v_defValue_283_);
v___x_293_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_293_, 0, v_name_279_);
lean_ctor_set(v___x_293_, 1, v_defValue_283_);
if (v_isShared_292_ == 0)
{
lean_ctor_set(v___x_291_, 0, v___x_293_);
v___x_295_ = v___x_291_;
goto v_reusejp_294_;
}
else
{
lean_object* v_reuseFailAlloc_296_; 
v_reuseFailAlloc_296_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_296_, 0, v___x_293_);
v___x_295_ = v_reuseFailAlloc_296_;
goto v_reusejp_294_;
}
v_reusejp_294_:
{
return v___x_295_;
}
}
}
else
{
lean_object* v_a_299_; lean_object* v___x_301_; uint8_t v_isShared_302_; uint8_t v_isSharedCheck_306_; 
lean_dec(v_name_279_);
v_a_299_ = lean_ctor_get(v___x_289_, 0);
v_isSharedCheck_306_ = !lean_is_exclusive(v___x_289_);
if (v_isSharedCheck_306_ == 0)
{
v___x_301_ = v___x_289_;
v_isShared_302_ = v_isSharedCheck_306_;
goto v_resetjp_300_;
}
else
{
lean_inc(v_a_299_);
lean_dec(v___x_289_);
v___x_301_ = lean_box(0);
v_isShared_302_ = v_isSharedCheck_306_;
goto v_resetjp_300_;
}
v_resetjp_300_:
{
lean_object* v___x_304_; 
if (v_isShared_302_ == 0)
{
v___x_304_ = v___x_301_;
goto v_reusejp_303_;
}
else
{
lean_object* v_reuseFailAlloc_305_; 
v_reuseFailAlloc_305_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_305_, 0, v_a_299_);
v___x_304_ = v_reuseFailAlloc_305_;
goto v_reusejp_303_;
}
v_reusejp_303_:
{
return v___x_304_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_307_, lean_object* v_decl_308_, lean_object* v_ref_309_, lean_object* v_a_310_){
_start:
{
lean_object* v_res_311_; 
v_res_311_ = l_Lean_Option_register___at___00__private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4__spec__0(v_name_307_, v_decl_308_, v_ref_309_);
lean_dec_ref(v_decl_308_);
return v_res_311_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_329_; lean_object* v___x_330_; lean_object* v___x_331_; lean_object* v___x_332_; 
v___x_329_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_initFn___closed__2_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4_));
v___x_330_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_initFn___closed__4_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4_));
v___x_331_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_initFn___closed__6_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4_));
v___x_332_ = l_Lean_Option_register___at___00__private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4__spec__0(v___x_329_, v___x_330_, v___x_331_);
return v___x_332_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4____boxed(lean_object* v_a_333_){
_start:
{
lean_object* v_res_334_; 
v_res_334_ = l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4_();
return v_res_334_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_warnIfUsesSorry_spec__0(lean_object* v_msgData_335_, lean_object* v___y_336_, lean_object* v___y_337_, lean_object* v___y_338_, lean_object* v___y_339_){
_start:
{
lean_object* v___x_341_; lean_object* v_env_342_; uint8_t v___x_343_; lean_object* v_env_344_; lean_object* v___x_345_; lean_object* v_toCold_346_; lean_object* v_mctx_347_; lean_object* v_lctx_348_; lean_object* v_options_349_; lean_object* v___x_350_; lean_object* v___x_351_; lean_object* v___x_352_; 
v___x_341_ = lean_st_ref_get(v___y_339_);
v_env_342_ = lean_ctor_get(v___x_341_, 0);
lean_inc_ref(v_env_342_);
lean_dec(v___x_341_);
v___x_343_ = 0;
v_env_344_ = l_Lean_Environment_setRecordingDeps(v_env_342_, v___x_343_);
v___x_345_ = lean_st_ref_get(v___y_337_);
v_toCold_346_ = lean_ctor_get(v___y_338_, 0);
v_mctx_347_ = lean_ctor_get(v___x_345_, 0);
lean_inc_ref(v_mctx_347_);
lean_dec(v___x_345_);
v_lctx_348_ = lean_ctor_get(v___y_336_, 2);
v_options_349_ = lean_ctor_get(v_toCold_346_, 2);
lean_inc_ref(v_options_349_);
lean_inc_ref(v_lctx_348_);
v___x_350_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_350_, 0, v_env_344_);
lean_ctor_set(v___x_350_, 1, v_mctx_347_);
lean_ctor_set(v___x_350_, 2, v_lctx_348_);
lean_ctor_set(v___x_350_, 3, v_options_349_);
v___x_351_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_351_, 0, v___x_350_);
lean_ctor_set(v___x_351_, 1, v_msgData_335_);
v___x_352_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_352_, 0, v___x_351_);
return v___x_352_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_warnIfUsesSorry_spec__0___boxed(lean_object* v_msgData_353_, lean_object* v___y_354_, lean_object* v___y_355_, lean_object* v___y_356_, lean_object* v___y_357_, lean_object* v___y_358_){
_start:
{
lean_object* v_res_359_; 
v_res_359_ = l_Lean_addMessageContextFull___at___00Lean_warnIfUsesSorry_spec__0(v_msgData_353_, v___y_354_, v___y_355_, v___y_356_, v___y_357_);
lean_dec(v___y_357_);
lean_dec_ref(v___y_356_);
lean_dec(v___y_355_);
lean_dec_ref(v___y_354_);
return v_res_359_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_360_; lean_object* v___x_361_; 
v___x_360_ = lean_obj_once(&l_Lean_snapshotEnvLinterOptions___closed__0, &l_Lean_snapshotEnvLinterOptions___closed__0_once, _init_l_Lean_snapshotEnvLinterOptions___closed__0);
v___x_361_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_361_, 0, v___x_360_);
return v___x_361_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___redArg(){
_start:
{
lean_object* v___x_363_; 
v___x_363_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___redArg___closed__0);
return v___x_363_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___redArg___boxed(lean_object* v___dummy_364_){
_start:
{
lean_object* v_res_365_; 
v_res_365_ = l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___redArg();
return v_res_365_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___closed__0(void){
_start:
{
lean_object* v___x_366_; 
v___x_366_ = l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___redArg();
return v___x_366_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2(lean_object* v_00_u03b2_367_){
_start:
{
lean_object* v___x_368_; 
v___x_368_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___closed__0);
return v___x_368_;
}
}
LEAN_EXPORT lean_object* l_Lean_warnIfUsesSorry___lam__0(lean_object* v_s_369_, lean_object* v___y_370_, lean_object* v___y_371_, lean_object* v___y_372_, lean_object* v___y_373_, lean_object* v___y_374_){
_start:
{
lean_object* v___x_376_; lean_object* v___x_377_; lean_object* v_a_378_; lean_object* v___x_380_; uint8_t v_isShared_381_; uint8_t v_isSharedCheck_392_; 
lean_inc_ref(v_s_369_);
v___x_376_ = l_Lean_MessageData_ofExpr(v_s_369_);
v___x_377_ = l_Lean_addMessageContextFull___at___00Lean_warnIfUsesSorry_spec__0(v___x_376_, v___y_371_, v___y_372_, v___y_373_, v___y_374_);
v_a_378_ = lean_ctor_get(v___x_377_, 0);
v_isSharedCheck_392_ = !lean_is_exclusive(v___x_377_);
if (v_isSharedCheck_392_ == 0)
{
v___x_380_ = v___x_377_;
v_isShared_381_ = v_isSharedCheck_392_;
goto v_resetjp_379_;
}
else
{
lean_inc(v_a_378_);
lean_dec(v___x_377_);
v___x_380_ = lean_box(0);
v_isShared_381_ = v_isSharedCheck_392_;
goto v_resetjp_379_;
}
v_resetjp_379_:
{
lean_object* v___x_382_; lean_object* v___x_383_; uint8_t v___x_384_; lean_object* v___x_385_; lean_object* v___x_386_; lean_object* v___x_387_; lean_object* v___x_388_; lean_object* v___x_390_; 
v___x_382_ = lean_st_ref_take(v___y_370_);
v___x_383_ = lean_box(0);
v___x_384_ = l_Lean_Expr_isSyntheticSorry(v_s_369_);
lean_dec_ref(v_s_369_);
v___x_385_ = lean_box(v___x_384_);
v___x_386_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_386_, 0, v___x_385_);
lean_ctor_set(v___x_386_, 1, v_a_378_);
v___x_387_ = lean_array_push(v___x_382_, v___x_386_);
v___x_388_ = lean_st_ref_put(v___y_370_, v___x_387_);
if (v_isShared_381_ == 0)
{
lean_ctor_set(v___x_380_, 0, v___x_383_);
v___x_390_ = v___x_380_;
goto v_reusejp_389_;
}
else
{
lean_object* v_reuseFailAlloc_391_; 
v_reuseFailAlloc_391_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_391_, 0, v___x_383_);
v___x_390_ = v_reuseFailAlloc_391_;
goto v_reusejp_389_;
}
v_reusejp_389_:
{
return v___x_390_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_warnIfUsesSorry___lam__0___boxed(lean_object* v_s_393_, lean_object* v___y_394_, lean_object* v___y_395_, lean_object* v___y_396_, lean_object* v___y_397_, lean_object* v___y_398_, lean_object* v___y_399_){
_start:
{
lean_object* v_res_400_; 
v_res_400_ = l_Lean_warnIfUsesSorry___lam__0(v_s_393_, v___y_394_, v___y_395_, v___y_396_, v___y_397_, v___y_398_);
lean_dec(v___y_398_);
lean_dec_ref(v___y_397_);
lean_dec(v___y_396_);
lean_dec_ref(v___y_395_);
lean_dec(v___y_394_);
return v_res_400_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_401_; lean_object* v___x_402_; 
v___x_401_ = lean_obj_once(&l_Lean_snapshotEnvLinterOptions___closed__0, &l_Lean_snapshotEnvLinterOptions___closed__0_once, _init_l_Lean_snapshotEnvLinterOptions___closed__0);
v___x_402_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_402_, 0, v___x_401_);
return v___x_402_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1_spec__1___redArg(){
_start:
{
lean_object* v___x_404_; 
v___x_404_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1_spec__1___redArg___closed__0);
return v___x_404_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1_spec__1___redArg___boxed(lean_object* v___dummy_405_){
_start:
{
lean_object* v_res_406_; 
v_res_406_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1_spec__1___redArg();
return v_res_406_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__0(void){
_start:
{
lean_object* v___x_407_; lean_object* v___x_408_; 
v___x_407_ = lean_obj_once(&l_Lean_snapshotEnvLinterOptions___closed__0, &l_Lean_snapshotEnvLinterOptions___closed__0_once, _init_l_Lean_snapshotEnvLinterOptions___closed__0);
v___x_408_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_408_, 0, v___x_407_);
return v___x_408_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__1(void){
_start:
{
lean_object* v___x_409_; lean_object* v___x_410_; lean_object* v___x_411_; 
v___x_409_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__0);
v___x_410_ = lean_unsigned_to_nat(0u);
v___x_411_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_411_, 0, v___x_410_);
lean_ctor_set(v___x_411_, 1, v___x_410_);
lean_ctor_set(v___x_411_, 2, v___x_410_);
lean_ctor_set(v___x_411_, 3, v___x_410_);
lean_ctor_set(v___x_411_, 4, v___x_409_);
lean_ctor_set(v___x_411_, 5, v___x_409_);
lean_ctor_set(v___x_411_, 6, v___x_409_);
lean_ctor_set(v___x_411_, 7, v___x_409_);
lean_ctor_set(v___x_411_, 8, v___x_409_);
lean_ctor_set(v___x_411_, 9, v___x_409_);
lean_ctor_set(v___x_411_, 10, v___x_409_);
return v___x_411_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__2(void){
_start:
{
lean_object* v___x_412_; lean_object* v___x_413_; lean_object* v___x_414_; 
v___x_412_ = lean_unsigned_to_nat(32u);
v___x_413_ = lean_mk_empty_array_with_capacity(v___x_412_);
v___x_414_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_414_, 0, v___x_413_);
return v___x_414_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__3(void){
_start:
{
size_t v___x_415_; lean_object* v___x_416_; lean_object* v___x_417_; lean_object* v___x_418_; lean_object* v___x_419_; lean_object* v___x_420_; 
v___x_415_ = ((size_t)5ULL);
v___x_416_ = lean_unsigned_to_nat(0u);
v___x_417_ = lean_unsigned_to_nat(32u);
v___x_418_ = lean_mk_empty_array_with_capacity(v___x_417_);
v___x_419_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__2);
v___x_420_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_420_, 0, v___x_419_);
lean_ctor_set(v___x_420_, 1, v___x_418_);
lean_ctor_set(v___x_420_, 2, v___x_416_);
lean_ctor_set(v___x_420_, 3, v___x_416_);
lean_ctor_set_usize(v___x_420_, 4, v___x_415_);
return v___x_420_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__4(void){
_start:
{
lean_object* v___x_421_; lean_object* v___x_422_; lean_object* v___x_423_; lean_object* v___x_424_; 
v___x_421_ = lean_box(1);
v___x_422_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__3);
v___x_423_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__0);
v___x_424_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_424_, 0, v___x_423_);
lean_ctor_set(v___x_424_, 1, v___x_422_);
lean_ctor_set(v___x_424_, 2, v___x_421_);
return v___x_424_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15(lean_object* v_msgData_425_, lean_object* v___y_426_, lean_object* v___y_427_){
_start:
{
lean_object* v___x_429_; lean_object* v_toCold_430_; lean_object* v_env_431_; lean_object* v_options_432_; uint8_t v___x_433_; lean_object* v_env_434_; lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; 
v___x_429_ = lean_st_ref_get(v___y_427_);
v_toCold_430_ = lean_ctor_get(v___y_426_, 0);
v_env_431_ = lean_ctor_get(v___x_429_, 0);
lean_inc_ref(v_env_431_);
lean_dec(v___x_429_);
v_options_432_ = lean_ctor_get(v_toCold_430_, 2);
v___x_433_ = 0;
v_env_434_ = l_Lean_Environment_setRecordingDeps(v_env_431_, v___x_433_);
v___x_435_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__1);
v___x_436_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__4);
lean_inc_ref(v_options_432_);
v___x_437_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_437_, 0, v_env_434_);
lean_ctor_set(v___x_437_, 1, v___x_435_);
lean_ctor_set(v___x_437_, 2, v___x_436_);
lean_ctor_set(v___x_437_, 3, v_options_432_);
v___x_438_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_438_, 0, v___x_437_);
lean_ctor_set(v___x_438_, 1, v_msgData_425_);
v___x_439_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_439_, 0, v___x_438_);
return v___x_439_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___boxed(lean_object* v_msgData_440_, lean_object* v___y_441_, lean_object* v___y_442_, lean_object* v___y_443_){
_start:
{
lean_object* v_res_444_; 
v_res_444_ = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15(v_msgData_440_, v___y_441_, v___y_442_);
lean_dec(v___y_442_);
lean_dec_ref(v___y_441_);
return v_res_444_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0(uint8_t v_suppressElabErrors_453_, lean_object* v_x_454_){
_start:
{
if (lean_obj_tag(v_x_454_) == 1)
{
lean_object* v_pre_455_; 
v_pre_455_ = lean_ctor_get(v_x_454_, 0);
switch(lean_obj_tag(v_pre_455_))
{
case 1:
{
lean_object* v_pre_456_; 
v_pre_456_ = lean_ctor_get(v_pre_455_, 0);
switch(lean_obj_tag(v_pre_456_))
{
case 0:
{
lean_object* v_str_457_; lean_object* v_str_458_; lean_object* v___x_459_; uint8_t v___x_460_; 
v_str_457_ = lean_ctor_get(v_x_454_, 1);
v_str_458_ = lean_ctor_get(v_pre_455_, 1);
v___x_459_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0___closed__0));
v___x_460_ = lean_string_dec_eq(v_str_458_, v___x_459_);
if (v___x_460_ == 0)
{
lean_object* v___x_461_; uint8_t v___x_462_; 
v___x_461_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0___closed__1));
v___x_462_ = lean_string_dec_eq(v_str_458_, v___x_461_);
if (v___x_462_ == 0)
{
return v___x_462_;
}
else
{
lean_object* v___x_463_; uint8_t v___x_464_; 
v___x_463_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0___closed__2));
v___x_464_ = lean_string_dec_eq(v_str_457_, v___x_463_);
if (v___x_464_ == 0)
{
return v___x_464_;
}
else
{
return v_suppressElabErrors_453_;
}
}
}
else
{
lean_object* v___x_465_; uint8_t v___x_466_; 
v___x_465_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0___closed__3));
v___x_466_ = lean_string_dec_eq(v_str_457_, v___x_465_);
if (v___x_466_ == 0)
{
return v___x_466_;
}
else
{
return v_suppressElabErrors_453_;
}
}
}
case 1:
{
lean_object* v_pre_467_; 
v_pre_467_ = lean_ctor_get(v_pre_456_, 0);
if (lean_obj_tag(v_pre_467_) == 0)
{
lean_object* v_str_468_; lean_object* v_str_469_; lean_object* v_str_470_; lean_object* v___x_471_; uint8_t v___x_472_; 
v_str_468_ = lean_ctor_get(v_x_454_, 1);
v_str_469_ = lean_ctor_get(v_pre_455_, 1);
v_str_470_ = lean_ctor_get(v_pre_456_, 1);
v___x_471_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0___closed__4));
v___x_472_ = lean_string_dec_eq(v_str_470_, v___x_471_);
if (v___x_472_ == 0)
{
return v___x_472_;
}
else
{
lean_object* v___x_473_; uint8_t v___x_474_; 
v___x_473_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0___closed__5));
v___x_474_ = lean_string_dec_eq(v_str_469_, v___x_473_);
if (v___x_474_ == 0)
{
return v___x_474_;
}
else
{
lean_object* v___x_475_; uint8_t v___x_476_; 
v___x_475_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0___closed__6));
v___x_476_ = lean_string_dec_eq(v_str_468_, v___x_475_);
if (v___x_476_ == 0)
{
return v___x_476_;
}
else
{
return v_suppressElabErrors_453_;
}
}
}
}
else
{
uint8_t v___x_477_; 
v___x_477_ = 0;
return v___x_477_;
}
}
default: 
{
uint8_t v___x_478_; 
v___x_478_ = 0;
return v___x_478_;
}
}
}
case 0:
{
lean_object* v_str_479_; lean_object* v___x_480_; uint8_t v___x_481_; 
v_str_479_ = lean_ctor_get(v_x_454_, 1);
v___x_480_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0___closed__7));
v___x_481_ = lean_string_dec_eq(v_str_479_, v___x_480_);
if (v___x_481_ == 0)
{
return v___x_481_;
}
else
{
return v_suppressElabErrors_453_;
}
}
default: 
{
uint8_t v___x_482_; 
v___x_482_ = 0;
return v___x_482_;
}
}
}
else
{
uint8_t v___x_483_; 
v___x_483_ = 0;
return v___x_483_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0___boxed(lean_object* v_suppressElabErrors_484_, lean_object* v_x_485_){
_start:
{
uint8_t v_suppressElabErrors_boxed_486_; uint8_t v_res_487_; lean_object* v_r_488_; 
v_suppressElabErrors_boxed_486_ = lean_unbox(v_suppressElabErrors_484_);
v_res_487_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0(v_suppressElabErrors_boxed_486_, v_x_485_);
lean_dec(v_x_485_);
v_r_488_ = lean_box(v_res_487_);
return v_r_488_;
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12(lean_object* v_ref_490_, lean_object* v_msgData_491_, uint8_t v_severity_492_, uint8_t v_isSilent_493_, lean_object* v___y_494_, lean_object* v___y_495_){
_start:
{
lean_object* v___y_498_; uint8_t v___y_499_; lean_object* v___y_500_; lean_object* v___y_501_; lean_object* v___y_502_; uint8_t v___y_503_; lean_object* v___y_504_; lean_object* v_toCold_505_; lean_object* v___y_506_; lean_object* v___y_535_; lean_object* v___y_536_; uint8_t v___y_537_; lean_object* v___y_538_; uint8_t v___y_539_; uint8_t v___y_540_; lean_object* v___y_541_; lean_object* v___y_542_; lean_object* v___y_562_; lean_object* v___y_563_; uint8_t v___y_564_; uint8_t v___y_565_; lean_object* v___y_566_; uint8_t v___y_567_; lean_object* v___y_568_; uint8_t v___y_572_; uint8_t v___y_573_; uint8_t v___x_583_; uint8_t v___y_585_; uint8_t v___x_591_; 
v___x_583_ = 2;
v___x_591_ = l_Lean_instBEqMessageSeverity_beq(v_severity_492_, v___x_583_);
if (v___x_591_ == 0)
{
v___y_585_ = v___x_591_;
goto v___jp_584_;
}
else
{
uint8_t v___x_592_; 
lean_inc_ref(v_msgData_491_);
v___x_592_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_491_);
if (v___x_592_ == 0)
{
v___y_585_ = v___x_592_;
goto v___jp_584_;
}
else
{
lean_object* v___x_593_; lean_object* v___x_594_; 
lean_dec_ref(v_msgData_491_);
v___x_593_ = lean_box(0);
v___x_594_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_594_, 0, v___x_593_);
return v___x_594_;
}
}
v___jp_497_:
{
lean_object* v_currNamespace_507_; lean_object* v_openDecls_508_; lean_object* v___x_509_; lean_object* v___x_510_; lean_object* v___x_511_; lean_object* v___x_512_; lean_object* v_env_513_; lean_object* v_nextMacroScope_514_; lean_object* v_ngen_515_; lean_object* v_auxDeclNGen_516_; lean_object* v_traceState_517_; lean_object* v_cache_518_; lean_object* v_recordedDeps_519_; lean_object* v_messages_520_; lean_object* v_infoState_521_; lean_object* v_snapshotTasks_522_; lean_object* v___x_524_; uint8_t v_isShared_525_; uint8_t v_isSharedCheck_533_; 
v_currNamespace_507_ = lean_ctor_get(v_toCold_505_, 4);
v_openDecls_508_ = lean_ctor_get(v_toCold_505_, 5);
lean_inc(v_openDecls_508_);
lean_inc(v_currNamespace_507_);
v___x_509_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_509_, 0, v_currNamespace_507_);
lean_ctor_set(v___x_509_, 1, v_openDecls_508_);
v___x_510_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_510_, 0, v___x_509_);
lean_ctor_set(v___x_510_, 1, v___y_498_);
lean_inc_ref(v___y_500_);
lean_inc_ref(v___y_502_);
v___x_511_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_511_, 0, v___y_502_);
lean_ctor_set(v___x_511_, 1, v___y_501_);
lean_ctor_set(v___x_511_, 2, v___y_504_);
lean_ctor_set(v___x_511_, 3, v___y_500_);
lean_ctor_set(v___x_511_, 4, v___x_510_);
lean_ctor_set_uint8(v___x_511_, sizeof(void*)*5, v___y_503_);
lean_ctor_set_uint8(v___x_511_, sizeof(void*)*5 + 1, v___y_499_);
lean_ctor_set_uint8(v___x_511_, sizeof(void*)*5 + 2, v_isSilent_493_);
v___x_512_ = lean_st_ref_take(v___y_506_);
v_env_513_ = lean_ctor_get(v___x_512_, 0);
v_nextMacroScope_514_ = lean_ctor_get(v___x_512_, 1);
v_ngen_515_ = lean_ctor_get(v___x_512_, 2);
v_auxDeclNGen_516_ = lean_ctor_get(v___x_512_, 3);
v_traceState_517_ = lean_ctor_get(v___x_512_, 4);
v_cache_518_ = lean_ctor_get(v___x_512_, 5);
v_recordedDeps_519_ = lean_ctor_get(v___x_512_, 6);
v_messages_520_ = lean_ctor_get(v___x_512_, 7);
v_infoState_521_ = lean_ctor_get(v___x_512_, 8);
v_snapshotTasks_522_ = lean_ctor_get(v___x_512_, 9);
v_isSharedCheck_533_ = !lean_is_exclusive(v___x_512_);
if (v_isSharedCheck_533_ == 0)
{
v___x_524_ = v___x_512_;
v_isShared_525_ = v_isSharedCheck_533_;
goto v_resetjp_523_;
}
else
{
lean_inc(v_snapshotTasks_522_);
lean_inc(v_infoState_521_);
lean_inc(v_messages_520_);
lean_inc(v_recordedDeps_519_);
lean_inc(v_cache_518_);
lean_inc(v_traceState_517_);
lean_inc(v_auxDeclNGen_516_);
lean_inc(v_ngen_515_);
lean_inc(v_nextMacroScope_514_);
lean_inc(v_env_513_);
lean_dec(v___x_512_);
v___x_524_ = lean_box(0);
v_isShared_525_ = v_isSharedCheck_533_;
goto v_resetjp_523_;
}
v_resetjp_523_:
{
lean_object* v___x_526_; lean_object* v___x_527_; lean_object* v___x_529_; 
v___x_526_ = lean_box(0);
v___x_527_ = l_Lean_MessageLog_add(v___x_511_, v_messages_520_);
if (v_isShared_525_ == 0)
{
lean_ctor_set(v___x_524_, 7, v___x_527_);
v___x_529_ = v___x_524_;
goto v_reusejp_528_;
}
else
{
lean_object* v_reuseFailAlloc_532_; 
v_reuseFailAlloc_532_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_532_, 0, v_env_513_);
lean_ctor_set(v_reuseFailAlloc_532_, 1, v_nextMacroScope_514_);
lean_ctor_set(v_reuseFailAlloc_532_, 2, v_ngen_515_);
lean_ctor_set(v_reuseFailAlloc_532_, 3, v_auxDeclNGen_516_);
lean_ctor_set(v_reuseFailAlloc_532_, 4, v_traceState_517_);
lean_ctor_set(v_reuseFailAlloc_532_, 5, v_cache_518_);
lean_ctor_set(v_reuseFailAlloc_532_, 6, v_recordedDeps_519_);
lean_ctor_set(v_reuseFailAlloc_532_, 7, v___x_527_);
lean_ctor_set(v_reuseFailAlloc_532_, 8, v_infoState_521_);
lean_ctor_set(v_reuseFailAlloc_532_, 9, v_snapshotTasks_522_);
v___x_529_ = v_reuseFailAlloc_532_;
goto v_reusejp_528_;
}
v_reusejp_528_:
{
lean_object* v___x_530_; lean_object* v___x_531_; 
v___x_530_ = lean_st_ref_put(v___y_506_, v___x_529_);
v___x_531_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_531_, 0, v___x_526_);
return v___x_531_;
}
}
}
v___jp_534_:
{
lean_object* v_fileName_543_; lean_object* v_fileMap_544_; lean_object* v___x_545_; lean_object* v___x_546_; lean_object* v_a_547_; lean_object* v___x_549_; uint8_t v_isShared_550_; uint8_t v_isSharedCheck_560_; 
v_fileName_543_ = lean_ctor_get(v___y_538_, 0);
v_fileMap_544_ = lean_ctor_get(v___y_538_, 1);
v___x_545_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_491_);
v___x_546_ = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15(v___x_545_, v___y_494_, v___y_495_);
v_a_547_ = lean_ctor_get(v___x_546_, 0);
v_isSharedCheck_560_ = !lean_is_exclusive(v___x_546_);
if (v_isSharedCheck_560_ == 0)
{
v___x_549_ = v___x_546_;
v_isShared_550_ = v_isSharedCheck_560_;
goto v_resetjp_548_;
}
else
{
lean_inc(v_a_547_);
lean_dec(v___x_546_);
v___x_549_ = lean_box(0);
v_isShared_550_ = v_isSharedCheck_560_;
goto v_resetjp_548_;
}
v_resetjp_548_:
{
lean_object* v___x_551_; lean_object* v___x_552_; lean_object* v___x_553_; lean_object* v___x_554_; 
lean_inc_ref_n(v_fileMap_544_, 2);
v___x_551_ = l_Lean_FileMap_toPosition(v_fileMap_544_, v___y_541_);
lean_dec(v___y_541_);
v___x_552_ = l_Lean_FileMap_toPosition(v_fileMap_544_, v___y_542_);
lean_dec(v___y_542_);
v___x_553_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_553_, 0, v___x_552_);
v___x_554_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___closed__0));
if (v___y_539_ == 0)
{
lean_del_object(v___x_549_);
lean_dec_ref(v___y_535_);
v___y_498_ = v_a_547_;
v___y_499_ = v___y_537_;
v___y_500_ = v___x_554_;
v___y_501_ = v___x_551_;
v___y_502_ = v_fileName_543_;
v___y_503_ = v___y_540_;
v___y_504_ = v___x_553_;
v_toCold_505_ = v___y_536_;
v___y_506_ = v___y_495_;
goto v___jp_497_;
}
else
{
uint8_t v___x_555_; 
lean_inc(v_a_547_);
v___x_555_ = l_Lean_MessageData_hasTag(v___y_535_, v_a_547_);
if (v___x_555_ == 0)
{
lean_object* v___x_556_; lean_object* v___x_558_; 
lean_dec_ref_known(v___x_553_, 1);
lean_dec_ref(v___x_551_);
lean_dec(v_a_547_);
v___x_556_ = lean_box(0);
if (v_isShared_550_ == 0)
{
lean_ctor_set(v___x_549_, 0, v___x_556_);
v___x_558_ = v___x_549_;
goto v_reusejp_557_;
}
else
{
lean_object* v_reuseFailAlloc_559_; 
v_reuseFailAlloc_559_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_559_, 0, v___x_556_);
v___x_558_ = v_reuseFailAlloc_559_;
goto v_reusejp_557_;
}
v_reusejp_557_:
{
return v___x_558_;
}
}
else
{
lean_del_object(v___x_549_);
v___y_498_ = v_a_547_;
v___y_499_ = v___y_537_;
v___y_500_ = v___x_554_;
v___y_501_ = v___x_551_;
v___y_502_ = v_fileName_543_;
v___y_503_ = v___y_540_;
v___y_504_ = v___x_553_;
v_toCold_505_ = v___y_536_;
v___y_506_ = v___y_495_;
goto v___jp_497_;
}
}
}
}
v___jp_561_:
{
lean_object* v___x_569_; 
v___x_569_ = l_Lean_Syntax_getTailPos_x3f(v___y_566_, v___y_567_);
lean_dec(v___y_566_);
if (lean_obj_tag(v___x_569_) == 0)
{
lean_inc(v___y_568_);
v___y_535_ = v___y_562_;
v___y_536_ = v___y_563_;
v___y_537_ = v___y_565_;
v___y_538_ = v___y_563_;
v___y_539_ = v___y_564_;
v___y_540_ = v___y_567_;
v___y_541_ = v___y_568_;
v___y_542_ = v___y_568_;
goto v___jp_534_;
}
else
{
lean_object* v_val_570_; 
v_val_570_ = lean_ctor_get(v___x_569_, 0);
lean_inc(v_val_570_);
lean_dec_ref_known(v___x_569_, 1);
v___y_535_ = v___y_562_;
v___y_536_ = v___y_563_;
v___y_537_ = v___y_565_;
v___y_538_ = v___y_563_;
v___y_539_ = v___y_564_;
v___y_540_ = v___y_567_;
v___y_541_ = v___y_568_;
v___y_542_ = v_val_570_;
goto v___jp_534_;
}
}
v___jp_571_:
{
lean_object* v_toCold_574_; lean_object* v_ref_575_; uint8_t v_suppressElabErrors_576_; lean_object* v___x_577_; lean_object* v___f_578_; lean_object* v_ref_579_; lean_object* v___x_580_; 
v_toCold_574_ = lean_ctor_get(v___y_494_, 0);
v_ref_575_ = lean_ctor_get(v___y_494_, 2);
v_suppressElabErrors_576_ = lean_ctor_get_uint8(v___y_494_, sizeof(void*)*3 + 2);
v___x_577_ = lean_box(v_suppressElabErrors_576_);
v___f_578_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___lam__0___boxed), 2, 1);
lean_closure_set(v___f_578_, 0, v___x_577_);
v_ref_579_ = l_Lean_replaceRef(v_ref_490_, v_ref_575_);
v___x_580_ = l_Lean_Syntax_getPos_x3f(v_ref_579_, v___y_572_);
if (lean_obj_tag(v___x_580_) == 0)
{
lean_object* v___x_581_; 
v___x_581_ = lean_unsigned_to_nat(0u);
v___y_562_ = v___f_578_;
v___y_563_ = v_toCold_574_;
v___y_564_ = v_suppressElabErrors_576_;
v___y_565_ = v___y_573_;
v___y_566_ = v_ref_579_;
v___y_567_ = v___y_572_;
v___y_568_ = v___x_581_;
goto v___jp_561_;
}
else
{
lean_object* v_val_582_; 
v_val_582_ = lean_ctor_get(v___x_580_, 0);
lean_inc(v_val_582_);
lean_dec_ref_known(v___x_580_, 1);
v___y_562_ = v___f_578_;
v___y_563_ = v_toCold_574_;
v___y_564_ = v_suppressElabErrors_576_;
v___y_565_ = v___y_573_;
v___y_566_ = v_ref_579_;
v___y_567_ = v___y_572_;
v___y_568_ = v_val_582_;
goto v___jp_561_;
}
}
v___jp_584_:
{
uint8_t v___x_586_; uint8_t v___x_587_; 
v___x_586_ = 1;
v___x_587_ = l_Lean_instBEqMessageSeverity_beq(v_severity_492_, v___x_586_);
if (v___x_587_ == 0)
{
v___y_572_ = v___y_585_;
v___y_573_ = v_severity_492_;
goto v___jp_571_;
}
else
{
lean_object* v___x_588_; lean_object* v___x_589_; uint8_t v___x_590_; 
v___x_588_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_494_);
v___x_589_ = l_Lean_warningAsError;
v___x_590_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v___x_588_, v___x_589_);
lean_dec_ref(v___x_588_);
if (v___x_590_ == 0)
{
v___y_572_ = v___y_585_;
v___y_573_ = v_severity_492_;
goto v___jp_571_;
}
else
{
v___y_572_ = v___y_585_;
v___y_573_ = v___x_583_;
goto v___jp_571_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___boxed(lean_object* v_ref_595_, lean_object* v_msgData_596_, lean_object* v_severity_597_, lean_object* v_isSilent_598_, lean_object* v___y_599_, lean_object* v___y_600_, lean_object* v___y_601_){
_start:
{
uint8_t v_severity_boxed_602_; uint8_t v_isSilent_boxed_603_; lean_object* v_res_604_; 
v_severity_boxed_602_ = lean_unbox(v_severity_597_);
v_isSilent_boxed_603_ = lean_unbox(v_isSilent_598_);
v_res_604_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12(v_ref_595_, v_msgData_596_, v_severity_boxed_602_, v_isSilent_boxed_603_, v___y_599_, v___y_600_);
lean_dec(v___y_600_);
lean_dec_ref(v___y_599_);
lean_dec(v_ref_595_);
return v_res_604_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7(lean_object* v_msgData_605_, uint8_t v_severity_606_, uint8_t v_isSilent_607_, lean_object* v___y_608_, lean_object* v___y_609_){
_start:
{
lean_object* v_ref_611_; lean_object* v___x_612_; 
v_ref_611_ = lean_ctor_get(v___y_608_, 2);
v___x_612_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12(v_ref_611_, v_msgData_605_, v_severity_606_, v_isSilent_607_, v___y_608_, v___y_609_);
return v___x_612_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7___boxed(lean_object* v_msgData_613_, lean_object* v_severity_614_, lean_object* v_isSilent_615_, lean_object* v___y_616_, lean_object* v___y_617_, lean_object* v___y_618_){
_start:
{
uint8_t v_severity_boxed_619_; uint8_t v_isSilent_boxed_620_; lean_object* v_res_621_; 
v_severity_boxed_619_ = lean_unbox(v_severity_614_);
v_isSilent_boxed_620_ = lean_unbox(v_isSilent_615_);
v_res_621_ = l_Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7(v_msgData_613_, v_severity_boxed_619_, v_isSilent_boxed_620_, v___y_616_, v___y_617_);
lean_dec(v___y_617_);
lean_dec_ref(v___y_616_);
return v_res_621_;
}
}
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4(lean_object* v_msgData_622_, lean_object* v___y_623_, lean_object* v___y_624_){
_start:
{
uint8_t v___x_626_; uint8_t v___x_627_; lean_object* v___x_628_; 
v___x_626_ = 1;
v___x_627_ = 0;
v___x_628_ = l_Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7(v_msgData_622_, v___x_626_, v___x_627_, v___y_623_, v___y_624_);
return v___x_628_;
}
}
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4___boxed(lean_object* v_msgData_629_, lean_object* v___y_630_, lean_object* v___y_631_, lean_object* v___y_632_){
_start:
{
lean_object* v_res_633_; 
v_res_633_ = l_Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4(v_msgData_629_, v___y_630_, v___y_631_);
lean_dec(v___y_631_);
lean_dec_ref(v___y_630_);
return v_res_633_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_warnIfUsesSorry_spec__5(lean_object* v_as_637_, size_t v_sz_638_, size_t v_i_639_, lean_object* v_b_640_){
_start:
{
uint8_t v___x_641_; 
v___x_641_ = lean_usize_dec_lt(v_i_639_, v_sz_638_);
if (v___x_641_ == 0)
{
lean_inc_ref(v_b_640_);
return v_b_640_;
}
else
{
lean_object* v_a_642_; lean_object* v_fst_643_; lean_object* v___x_644_; uint8_t v___x_645_; 
v_a_642_ = lean_array_uget_borrowed(v_as_637_, v_i_639_);
v_fst_643_ = lean_ctor_get(v_a_642_, 0);
v___x_644_ = lean_box(0);
v___x_645_ = lean_unbox(v_fst_643_);
if (v___x_645_ == 0)
{
lean_object* v___x_646_; size_t v___x_647_; size_t v___x_648_; 
v___x_646_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_warnIfUsesSorry_spec__5___closed__0));
v___x_647_ = ((size_t)1ULL);
v___x_648_ = lean_usize_add(v_i_639_, v___x_647_);
v_i_639_ = v___x_648_;
v_b_640_ = v___x_646_;
goto _start;
}
else
{
lean_object* v___x_650_; lean_object* v___x_651_; lean_object* v___x_652_; 
lean_inc(v_a_642_);
v___x_650_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_650_, 0, v_a_642_);
v___x_651_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_651_, 0, v___x_650_);
v___x_652_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_652_, 0, v___x_651_);
lean_ctor_set(v___x_652_, 1, v___x_644_);
return v___x_652_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_warnIfUsesSorry_spec__5___boxed(lean_object* v_as_653_, lean_object* v_sz_654_, lean_object* v_i_655_, lean_object* v_b_656_){
_start:
{
size_t v_sz_boxed_657_; size_t v_i_boxed_658_; lean_object* v_res_659_; 
v_sz_boxed_657_ = lean_unbox_usize(v_sz_654_);
lean_dec(v_sz_654_);
v_i_boxed_658_ = lean_unbox_usize(v_i_655_);
lean_dec(v_i_655_);
v_res_659_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_warnIfUsesSorry_spec__5(v_as_653_, v_sz_boxed_657_, v_i_boxed_658_, v_b_656_);
lean_dec_ref(v_b_656_);
lean_dec_ref(v_as_653_);
return v_res_659_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4___lam__0(lean_object* v_fn_660_, lean_object* v_e_661_, lean_object* v___y_662_, lean_object* v___y_663_, lean_object* v___y_664_, lean_object* v___y_665_, lean_object* v___y_666_){
_start:
{
lean_object* v___x_668_; 
v___x_668_ = l_Lean_Expr_getSorry_x3f(v_e_661_);
if (lean_obj_tag(v___x_668_) == 1)
{
lean_object* v_val_669_; lean_object* v___x_670_; 
v_val_669_ = lean_ctor_get(v___x_668_, 0);
lean_inc(v_val_669_);
lean_dec_ref_known(v___x_668_, 1);
lean_inc(v___y_666_);
lean_inc_ref(v___y_665_);
lean_inc(v___y_664_);
lean_inc_ref(v___y_663_);
lean_inc(v___y_662_);
v___x_670_ = lean_apply_7(v_fn_660_, v_val_669_, v___y_662_, v___y_663_, v___y_664_, v___y_665_, v___y_666_, lean_box(0));
if (lean_obj_tag(v___x_670_) == 0)
{
lean_object* v___x_672_; uint8_t v_isShared_673_; uint8_t v_isSharedCheck_679_; 
v_isSharedCheck_679_ = !lean_is_exclusive(v___x_670_);
if (v_isSharedCheck_679_ == 0)
{
lean_object* v_unused_680_; 
v_unused_680_ = lean_ctor_get(v___x_670_, 0);
lean_dec(v_unused_680_);
v___x_672_ = v___x_670_;
v_isShared_673_ = v_isSharedCheck_679_;
goto v_resetjp_671_;
}
else
{
lean_dec(v___x_670_);
v___x_672_ = lean_box(0);
v_isShared_673_ = v_isSharedCheck_679_;
goto v_resetjp_671_;
}
v_resetjp_671_:
{
uint8_t v___x_674_; lean_object* v___x_675_; lean_object* v___x_677_; 
v___x_674_ = 0;
v___x_675_ = lean_box(v___x_674_);
if (v_isShared_673_ == 0)
{
lean_ctor_set(v___x_672_, 0, v___x_675_);
v___x_677_ = v___x_672_;
goto v_reusejp_676_;
}
else
{
lean_object* v_reuseFailAlloc_678_; 
v_reuseFailAlloc_678_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_678_, 0, v___x_675_);
v___x_677_ = v_reuseFailAlloc_678_;
goto v_reusejp_676_;
}
v_reusejp_676_:
{
return v___x_677_;
}
}
}
else
{
lean_object* v_a_681_; lean_object* v___x_683_; uint8_t v_isShared_684_; uint8_t v_isSharedCheck_688_; 
v_a_681_ = lean_ctor_get(v___x_670_, 0);
v_isSharedCheck_688_ = !lean_is_exclusive(v___x_670_);
if (v_isSharedCheck_688_ == 0)
{
v___x_683_ = v___x_670_;
v_isShared_684_ = v_isSharedCheck_688_;
goto v_resetjp_682_;
}
else
{
lean_inc(v_a_681_);
lean_dec(v___x_670_);
v___x_683_ = lean_box(0);
v_isShared_684_ = v_isSharedCheck_688_;
goto v_resetjp_682_;
}
v_resetjp_682_:
{
lean_object* v___x_686_; 
if (v_isShared_684_ == 0)
{
v___x_686_ = v___x_683_;
goto v_reusejp_685_;
}
else
{
lean_object* v_reuseFailAlloc_687_; 
v_reuseFailAlloc_687_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_687_, 0, v_a_681_);
v___x_686_ = v_reuseFailAlloc_687_;
goto v_reusejp_685_;
}
v_reusejp_685_:
{
return v___x_686_;
}
}
}
}
else
{
uint8_t v___x_689_; lean_object* v___x_690_; lean_object* v___x_691_; 
lean_dec(v___x_668_);
lean_dec_ref(v_fn_660_);
v___x_689_ = 1;
v___x_690_ = lean_box(v___x_689_);
v___x_691_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_691_, 0, v___x_690_);
return v___x_691_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4___lam__0___boxed(lean_object* v_fn_692_, lean_object* v_e_693_, lean_object* v___y_694_, lean_object* v___y_695_, lean_object* v___y_696_, lean_object* v___y_697_, lean_object* v___y_698_, lean_object* v___y_699_){
_start:
{
lean_object* v_res_700_; 
v_res_700_ = l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4___lam__0(v_fn_692_, v_e_693_, v___y_694_, v___y_695_, v___y_696_, v___y_697_, v___y_698_);
lean_dec(v___y_698_);
lean_dec_ref(v___y_697_);
lean_dec(v___y_696_);
lean_dec_ref(v___y_695_);
lean_dec(v___y_694_);
lean_dec_ref(v_e_693_);
return v_res_700_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8___lam__0(lean_object* v_00_u03b1_701_, lean_object* v_x_702_, lean_object* v___y_703_, lean_object* v___y_704_, lean_object* v___y_705_, lean_object* v___y_706_, lean_object* v___y_707_){
_start:
{
lean_object* v___x_709_; lean_object* v___x_710_; 
v___x_709_ = lean_apply_1(v_x_702_, lean_box(0));
v___x_710_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_710_, 0, v___x_709_);
return v___x_710_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8___lam__0___boxed(lean_object* v_00_u03b1_711_, lean_object* v_x_712_, lean_object* v___y_713_, lean_object* v___y_714_, lean_object* v___y_715_, lean_object* v___y_716_, lean_object* v___y_717_, lean_object* v___y_718_){
_start:
{
lean_object* v_res_719_; 
v_res_719_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8___lam__0(v_00_u03b1_711_, v_x_712_, v___y_713_, v___y_714_, v___y_715_, v___y_716_, v___y_717_);
lean_dec(v___y_717_);
lean_dec_ref(v___y_716_);
lean_dec(v___y_715_);
lean_dec_ref(v___y_714_);
lean_dec(v___y_713_);
return v_res_719_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11_spec__17___redArg(lean_object* v_a_720_, lean_object* v_x_721_){
_start:
{
if (lean_obj_tag(v_x_721_) == 0)
{
lean_object* v___x_722_; 
v___x_722_ = lean_box(0);
return v___x_722_;
}
else
{
lean_object* v_key_723_; lean_object* v_value_724_; lean_object* v_tail_725_; uint8_t v___x_726_; 
v_key_723_ = lean_ctor_get(v_x_721_, 0);
v_value_724_ = lean_ctor_get(v_x_721_, 1);
v_tail_725_ = lean_ctor_get(v_x_721_, 2);
v___x_726_ = lean_expr_eqv(v_key_723_, v_a_720_);
if (v___x_726_ == 0)
{
v_x_721_ = v_tail_725_;
goto _start;
}
else
{
lean_object* v___x_728_; 
lean_inc(v_value_724_);
v___x_728_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_728_, 0, v_value_724_);
return v___x_728_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11_spec__17___redArg___boxed(lean_object* v_a_729_, lean_object* v_x_730_){
_start:
{
lean_object* v_res_731_; 
v_res_731_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11_spec__17___redArg(v_a_729_, v_x_730_);
lean_dec(v_x_730_);
lean_dec_ref(v_a_729_);
return v_res_731_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11___redArg(lean_object* v_m_732_, lean_object* v_a_733_){
_start:
{
lean_object* v_buckets_734_; lean_object* v___x_735_; uint64_t v___x_736_; uint64_t v___x_737_; uint64_t v___x_738_; uint64_t v_fold_739_; uint64_t v___x_740_; uint64_t v___x_741_; uint64_t v___x_742_; size_t v___x_743_; size_t v___x_744_; size_t v___x_745_; size_t v___x_746_; size_t v___x_747_; lean_object* v___x_748_; lean_object* v___x_749_; 
v_buckets_734_ = lean_ctor_get(v_m_732_, 1);
v___x_735_ = lean_array_get_size(v_buckets_734_);
v___x_736_ = l_Lean_Expr_hash(v_a_733_);
v___x_737_ = 32ULL;
v___x_738_ = lean_uint64_shift_right(v___x_736_, v___x_737_);
v_fold_739_ = lean_uint64_xor(v___x_736_, v___x_738_);
v___x_740_ = 16ULL;
v___x_741_ = lean_uint64_shift_right(v_fold_739_, v___x_740_);
v___x_742_ = lean_uint64_xor(v_fold_739_, v___x_741_);
v___x_743_ = lean_uint64_to_usize(v___x_742_);
v___x_744_ = lean_usize_of_nat(v___x_735_);
v___x_745_ = ((size_t)1ULL);
v___x_746_ = lean_usize_sub(v___x_744_, v___x_745_);
v___x_747_ = lean_usize_land(v___x_743_, v___x_746_);
v___x_748_ = lean_array_uget_borrowed(v_buckets_734_, v___x_747_);
v___x_749_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11_spec__17___redArg(v_a_733_, v___x_748_);
return v___x_749_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11___redArg___boxed(lean_object* v_m_750_, lean_object* v_a_751_){
_start:
{
lean_object* v_res_752_; 
v_res_752_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11___redArg(v_m_750_, v_a_751_);
lean_dec_ref(v_a_751_);
lean_dec_ref(v_m_750_);
return v_res_752_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23_spec__25___redArg___lam__0(lean_object* v_k_753_, lean_object* v___y_754_, lean_object* v___y_755_, lean_object* v_b_756_, lean_object* v___y_757_, lean_object* v___y_758_, lean_object* v___y_759_, lean_object* v___y_760_){
_start:
{
lean_object* v___x_762_; 
lean_inc(v___y_760_);
lean_inc_ref(v___y_759_);
lean_inc(v___y_758_);
lean_inc_ref(v___y_757_);
lean_inc(v___y_755_);
lean_inc(v___y_754_);
v___x_762_ = lean_apply_8(v_k_753_, v_b_756_, v___y_754_, v___y_755_, v___y_757_, v___y_758_, v___y_759_, v___y_760_, lean_box(0));
return v___x_762_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23_spec__25___redArg___lam__0___boxed(lean_object* v_k_763_, lean_object* v___y_764_, lean_object* v___y_765_, lean_object* v_b_766_, lean_object* v___y_767_, lean_object* v___y_768_, lean_object* v___y_769_, lean_object* v___y_770_, lean_object* v___y_771_){
_start:
{
lean_object* v_res_772_; 
v_res_772_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23_spec__25___redArg___lam__0(v_k_763_, v___y_764_, v___y_765_, v_b_766_, v___y_767_, v___y_768_, v___y_769_, v___y_770_);
lean_dec(v___y_770_);
lean_dec_ref(v___y_769_);
lean_dec(v___y_768_);
lean_dec_ref(v___y_767_);
lean_dec(v___y_765_);
lean_dec(v___y_764_);
return v_res_772_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23_spec__25___redArg(lean_object* v_name_773_, uint8_t v_bi_774_, lean_object* v_type_775_, lean_object* v_k_776_, uint8_t v_kind_777_, lean_object* v___y_778_, lean_object* v___y_779_, lean_object* v___y_780_, lean_object* v___y_781_, lean_object* v___y_782_, lean_object* v___y_783_){
_start:
{
lean_object* v___f_785_; lean_object* v___x_786_; 
lean_inc(v___y_779_);
lean_inc(v___y_778_);
v___f_785_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23_spec__25___redArg___lam__0___boxed), 9, 3);
lean_closure_set(v___f_785_, 0, v_k_776_);
lean_closure_set(v___f_785_, 1, v___y_778_);
lean_closure_set(v___f_785_, 2, v___y_779_);
v___x_786_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_773_, v_bi_774_, v_type_775_, v___f_785_, v_kind_777_, v___y_780_, v___y_781_, v___y_782_, v___y_783_);
if (lean_obj_tag(v___x_786_) == 0)
{
return v___x_786_;
}
else
{
lean_object* v_a_787_; lean_object* v___x_789_; uint8_t v_isShared_790_; uint8_t v_isSharedCheck_794_; 
v_a_787_ = lean_ctor_get(v___x_786_, 0);
v_isSharedCheck_794_ = !lean_is_exclusive(v___x_786_);
if (v_isSharedCheck_794_ == 0)
{
v___x_789_ = v___x_786_;
v_isShared_790_ = v_isSharedCheck_794_;
goto v_resetjp_788_;
}
else
{
lean_inc(v_a_787_);
lean_dec(v___x_786_);
v___x_789_ = lean_box(0);
v_isShared_790_ = v_isSharedCheck_794_;
goto v_resetjp_788_;
}
v_resetjp_788_:
{
lean_object* v___x_792_; 
if (v_isShared_790_ == 0)
{
v___x_792_ = v___x_789_;
goto v_reusejp_791_;
}
else
{
lean_object* v_reuseFailAlloc_793_; 
v_reuseFailAlloc_793_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_793_, 0, v_a_787_);
v___x_792_ = v_reuseFailAlloc_793_;
goto v_reusejp_791_;
}
v_reusejp_791_:
{
return v___x_792_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23_spec__25___redArg___boxed(lean_object* v_name_795_, lean_object* v_bi_796_, lean_object* v_type_797_, lean_object* v_k_798_, lean_object* v_kind_799_, lean_object* v___y_800_, lean_object* v___y_801_, lean_object* v___y_802_, lean_object* v___y_803_, lean_object* v___y_804_, lean_object* v___y_805_, lean_object* v___y_806_){
_start:
{
uint8_t v_bi_boxed_807_; uint8_t v_kind_boxed_808_; lean_object* v_res_809_; 
v_bi_boxed_807_ = lean_unbox(v_bi_796_);
v_kind_boxed_808_ = lean_unbox(v_kind_799_);
v_res_809_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23_spec__25___redArg(v_name_795_, v_bi_boxed_807_, v_type_797_, v_k_798_, v_kind_boxed_808_, v___y_800_, v___y_801_, v___y_802_, v___y_803_, v___y_804_, v___y_805_);
lean_dec(v___y_805_);
lean_dec_ref(v___y_804_);
lean_dec(v___y_803_);
lean_dec_ref(v___y_802_);
lean_dec(v___y_801_);
lean_dec(v___y_800_);
return v_res_809_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27_spec__30___redArg(lean_object* v_name_810_, lean_object* v_type_811_, lean_object* v_val_812_, lean_object* v_k_813_, uint8_t v_nondep_814_, uint8_t v_kind_815_, lean_object* v___y_816_, lean_object* v___y_817_, lean_object* v___y_818_, lean_object* v___y_819_, lean_object* v___y_820_, lean_object* v___y_821_){
_start:
{
lean_object* v___f_823_; lean_object* v___x_824_; 
lean_inc(v___y_817_);
lean_inc(v___y_816_);
v___f_823_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23_spec__25___redArg___lam__0___boxed), 9, 3);
lean_closure_set(v___f_823_, 0, v_k_813_);
lean_closure_set(v___f_823_, 1, v___y_816_);
lean_closure_set(v___f_823_, 2, v___y_817_);
v___x_824_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_box(0), v_name_810_, v_type_811_, v_val_812_, v___f_823_, v_nondep_814_, v_kind_815_, v___y_818_, v___y_819_, v___y_820_, v___y_821_);
if (lean_obj_tag(v___x_824_) == 0)
{
return v___x_824_;
}
else
{
lean_object* v_a_825_; lean_object* v___x_827_; uint8_t v_isShared_828_; uint8_t v_isSharedCheck_832_; 
v_a_825_ = lean_ctor_get(v___x_824_, 0);
v_isSharedCheck_832_ = !lean_is_exclusive(v___x_824_);
if (v_isSharedCheck_832_ == 0)
{
v___x_827_ = v___x_824_;
v_isShared_828_ = v_isSharedCheck_832_;
goto v_resetjp_826_;
}
else
{
lean_inc(v_a_825_);
lean_dec(v___x_824_);
v___x_827_ = lean_box(0);
v_isShared_828_ = v_isSharedCheck_832_;
goto v_resetjp_826_;
}
v_resetjp_826_:
{
lean_object* v___x_830_; 
if (v_isShared_828_ == 0)
{
v___x_830_ = v___x_827_;
goto v_reusejp_829_;
}
else
{
lean_object* v_reuseFailAlloc_831_; 
v_reuseFailAlloc_831_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_831_, 0, v_a_825_);
v___x_830_ = v_reuseFailAlloc_831_;
goto v_reusejp_829_;
}
v_reusejp_829_:
{
return v___x_830_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27_spec__30___redArg___boxed(lean_object* v_name_833_, lean_object* v_type_834_, lean_object* v_val_835_, lean_object* v_k_836_, lean_object* v_nondep_837_, lean_object* v_kind_838_, lean_object* v___y_839_, lean_object* v___y_840_, lean_object* v___y_841_, lean_object* v___y_842_, lean_object* v___y_843_, lean_object* v___y_844_, lean_object* v___y_845_){
_start:
{
uint8_t v_nondep_boxed_846_; uint8_t v_kind_boxed_847_; lean_object* v_res_848_; 
v_nondep_boxed_846_ = lean_unbox(v_nondep_837_);
v_kind_boxed_847_ = lean_unbox(v_kind_838_);
v_res_848_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27_spec__30___redArg(v_name_833_, v_type_834_, v_val_835_, v_k_836_, v_nondep_boxed_846_, v_kind_boxed_847_, v___y_839_, v___y_840_, v___y_841_, v___y_842_, v___y_843_, v___y_844_);
lean_dec(v___y_844_);
lean_dec_ref(v___y_843_);
lean_dec(v___y_842_);
lean_dec_ref(v___y_841_);
lean_dec(v___y_840_);
lean_dec(v___y_839_);
return v_res_848_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__21___redArg(lean_object* v_a_849_, lean_object* v_b_850_, lean_object* v_x_851_){
_start:
{
if (lean_obj_tag(v_x_851_) == 0)
{
lean_dec(v_b_850_);
lean_dec_ref(v_a_849_);
return v_x_851_;
}
else
{
lean_object* v_key_852_; lean_object* v_value_853_; lean_object* v_tail_854_; lean_object* v___x_856_; uint8_t v_isShared_857_; uint8_t v_isSharedCheck_866_; 
v_key_852_ = lean_ctor_get(v_x_851_, 0);
v_value_853_ = lean_ctor_get(v_x_851_, 1);
v_tail_854_ = lean_ctor_get(v_x_851_, 2);
v_isSharedCheck_866_ = !lean_is_exclusive(v_x_851_);
if (v_isSharedCheck_866_ == 0)
{
v___x_856_ = v_x_851_;
v_isShared_857_ = v_isSharedCheck_866_;
goto v_resetjp_855_;
}
else
{
lean_inc(v_tail_854_);
lean_inc(v_value_853_);
lean_inc(v_key_852_);
lean_dec(v_x_851_);
v___x_856_ = lean_box(0);
v_isShared_857_ = v_isSharedCheck_866_;
goto v_resetjp_855_;
}
v_resetjp_855_:
{
uint8_t v___x_858_; 
v___x_858_ = lean_expr_eqv(v_key_852_, v_a_849_);
if (v___x_858_ == 0)
{
lean_object* v___x_859_; lean_object* v___x_861_; 
v___x_859_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__21___redArg(v_a_849_, v_b_850_, v_tail_854_);
if (v_isShared_857_ == 0)
{
lean_ctor_set(v___x_856_, 2, v___x_859_);
v___x_861_ = v___x_856_;
goto v_reusejp_860_;
}
else
{
lean_object* v_reuseFailAlloc_862_; 
v_reuseFailAlloc_862_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_862_, 0, v_key_852_);
lean_ctor_set(v_reuseFailAlloc_862_, 1, v_value_853_);
lean_ctor_set(v_reuseFailAlloc_862_, 2, v___x_859_);
v___x_861_ = v_reuseFailAlloc_862_;
goto v_reusejp_860_;
}
v_reusejp_860_:
{
return v___x_861_;
}
}
else
{
lean_object* v___x_864_; 
lean_dec(v_value_853_);
lean_dec(v_key_852_);
if (v_isShared_857_ == 0)
{
lean_ctor_set(v___x_856_, 1, v_b_850_);
lean_ctor_set(v___x_856_, 0, v_a_849_);
v___x_864_ = v___x_856_;
goto v_reusejp_863_;
}
else
{
lean_object* v_reuseFailAlloc_865_; 
v_reuseFailAlloc_865_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_865_, 0, v_a_849_);
lean_ctor_set(v_reuseFailAlloc_865_, 1, v_b_850_);
lean_ctor_set(v_reuseFailAlloc_865_, 2, v_tail_854_);
v___x_864_ = v_reuseFailAlloc_865_;
goto v_reusejp_863_;
}
v_reusejp_863_:
{
return v___x_864_;
}
}
}
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__19___redArg(lean_object* v_a_867_, lean_object* v_x_868_){
_start:
{
if (lean_obj_tag(v_x_868_) == 0)
{
uint8_t v___x_869_; 
v___x_869_ = 0;
return v___x_869_;
}
else
{
lean_object* v_key_870_; lean_object* v_tail_871_; uint8_t v___x_872_; 
v_key_870_ = lean_ctor_get(v_x_868_, 0);
v_tail_871_ = lean_ctor_get(v_x_868_, 2);
v___x_872_ = lean_expr_eqv(v_key_870_, v_a_867_);
if (v___x_872_ == 0)
{
v_x_868_ = v_tail_871_;
goto _start;
}
else
{
return v___x_872_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__19___redArg___boxed(lean_object* v_a_874_, lean_object* v_x_875_){
_start:
{
uint8_t v_res_876_; lean_object* v_r_877_; 
v_res_876_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__19___redArg(v_a_874_, v_x_875_);
lean_dec(v_x_875_);
lean_dec_ref(v_a_874_);
v_r_877_ = lean_box(v_res_876_);
return v_r_877_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__20_spec__21_spec__25___redArg(lean_object* v_x_878_, lean_object* v_x_879_){
_start:
{
if (lean_obj_tag(v_x_879_) == 0)
{
return v_x_878_;
}
else
{
lean_object* v_key_880_; lean_object* v_value_881_; lean_object* v_tail_882_; lean_object* v___x_884_; uint8_t v_isShared_885_; uint8_t v_isSharedCheck_905_; 
v_key_880_ = lean_ctor_get(v_x_879_, 0);
v_value_881_ = lean_ctor_get(v_x_879_, 1);
v_tail_882_ = lean_ctor_get(v_x_879_, 2);
v_isSharedCheck_905_ = !lean_is_exclusive(v_x_879_);
if (v_isSharedCheck_905_ == 0)
{
v___x_884_ = v_x_879_;
v_isShared_885_ = v_isSharedCheck_905_;
goto v_resetjp_883_;
}
else
{
lean_inc(v_tail_882_);
lean_inc(v_value_881_);
lean_inc(v_key_880_);
lean_dec(v_x_879_);
v___x_884_ = lean_box(0);
v_isShared_885_ = v_isSharedCheck_905_;
goto v_resetjp_883_;
}
v_resetjp_883_:
{
lean_object* v___x_886_; uint64_t v___x_887_; uint64_t v___x_888_; uint64_t v___x_889_; uint64_t v_fold_890_; uint64_t v___x_891_; uint64_t v___x_892_; uint64_t v___x_893_; size_t v___x_894_; size_t v___x_895_; size_t v___x_896_; size_t v___x_897_; size_t v___x_898_; lean_object* v___x_899_; lean_object* v___x_901_; 
v___x_886_ = lean_array_get_size(v_x_878_);
v___x_887_ = l_Lean_Expr_hash(v_key_880_);
v___x_888_ = 32ULL;
v___x_889_ = lean_uint64_shift_right(v___x_887_, v___x_888_);
v_fold_890_ = lean_uint64_xor(v___x_887_, v___x_889_);
v___x_891_ = 16ULL;
v___x_892_ = lean_uint64_shift_right(v_fold_890_, v___x_891_);
v___x_893_ = lean_uint64_xor(v_fold_890_, v___x_892_);
v___x_894_ = lean_uint64_to_usize(v___x_893_);
v___x_895_ = lean_usize_of_nat(v___x_886_);
v___x_896_ = ((size_t)1ULL);
v___x_897_ = lean_usize_sub(v___x_895_, v___x_896_);
v___x_898_ = lean_usize_land(v___x_894_, v___x_897_);
v___x_899_ = lean_array_uget_borrowed(v_x_878_, v___x_898_);
lean_inc(v___x_899_);
if (v_isShared_885_ == 0)
{
lean_ctor_set(v___x_884_, 2, v___x_899_);
v___x_901_ = v___x_884_;
goto v_reusejp_900_;
}
else
{
lean_object* v_reuseFailAlloc_904_; 
v_reuseFailAlloc_904_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_904_, 0, v_key_880_);
lean_ctor_set(v_reuseFailAlloc_904_, 1, v_value_881_);
lean_ctor_set(v_reuseFailAlloc_904_, 2, v___x_899_);
v___x_901_ = v_reuseFailAlloc_904_;
goto v_reusejp_900_;
}
v_reusejp_900_:
{
lean_object* v___x_902_; 
v___x_902_ = lean_array_uset(v_x_878_, v___x_898_, v___x_901_);
v_x_878_ = v___x_902_;
v_x_879_ = v_tail_882_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__20_spec__21___redArg(lean_object* v_i_906_, lean_object* v_source_907_, lean_object* v_target_908_){
_start:
{
lean_object* v___x_909_; uint8_t v___x_910_; 
v___x_909_ = lean_array_get_size(v_source_907_);
v___x_910_ = lean_nat_dec_lt(v_i_906_, v___x_909_);
if (v___x_910_ == 0)
{
lean_dec_ref(v_source_907_);
lean_dec(v_i_906_);
return v_target_908_;
}
else
{
lean_object* v_es_911_; lean_object* v___x_912_; lean_object* v_source_913_; lean_object* v_target_914_; lean_object* v___x_915_; lean_object* v___x_916_; 
v_es_911_ = lean_array_fget(v_source_907_, v_i_906_);
v___x_912_ = lean_box(0);
v_source_913_ = lean_array_fset(v_source_907_, v_i_906_, v___x_912_);
v_target_914_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__20_spec__21_spec__25___redArg(v_target_908_, v_es_911_);
v___x_915_ = lean_unsigned_to_nat(1u);
v___x_916_ = lean_nat_add(v_i_906_, v___x_915_);
lean_dec(v_i_906_);
v_i_906_ = v___x_916_;
v_source_907_ = v_source_913_;
v_target_908_ = v_target_914_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__20___redArg(lean_object* v_data_918_){
_start:
{
lean_object* v___x_919_; lean_object* v___x_920_; lean_object* v_nbuckets_921_; lean_object* v___x_922_; lean_object* v___x_923_; lean_object* v___x_924_; lean_object* v___x_925_; lean_object* v___x_926_; 
v___x_919_ = lean_array_get_size(v_data_918_);
v___x_920_ = lean_unsigned_to_nat(2u);
v_nbuckets_921_ = lean_nat_mul(v___x_919_, v___x_920_);
v___x_922_ = lean_unsigned_to_nat(0u);
v___x_923_ = lean_box(0);
v___x_924_ = lean_mk_array(v_nbuckets_921_, v___x_923_);
v___x_925_ = lean_array_propagate_mark(v_data_918_, v___x_924_);
v___x_926_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__20_spec__21___redArg(v___x_922_, v_data_918_, v___x_925_);
return v___x_926_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12___redArg(lean_object* v_m_927_, lean_object* v_a_928_, lean_object* v_b_929_){
_start:
{
lean_object* v_size_930_; lean_object* v_buckets_931_; lean_object* v___x_933_; uint8_t v_isShared_934_; uint8_t v_isSharedCheck_974_; 
v_size_930_ = lean_ctor_get(v_m_927_, 0);
v_buckets_931_ = lean_ctor_get(v_m_927_, 1);
v_isSharedCheck_974_ = !lean_is_exclusive(v_m_927_);
if (v_isSharedCheck_974_ == 0)
{
v___x_933_ = v_m_927_;
v_isShared_934_ = v_isSharedCheck_974_;
goto v_resetjp_932_;
}
else
{
lean_inc(v_buckets_931_);
lean_inc(v_size_930_);
lean_dec(v_m_927_);
v___x_933_ = lean_box(0);
v_isShared_934_ = v_isSharedCheck_974_;
goto v_resetjp_932_;
}
v_resetjp_932_:
{
lean_object* v___x_935_; uint64_t v___x_936_; uint64_t v___x_937_; uint64_t v___x_938_; uint64_t v_fold_939_; uint64_t v___x_940_; uint64_t v___x_941_; uint64_t v___x_942_; size_t v___x_943_; size_t v___x_944_; size_t v___x_945_; size_t v___x_946_; size_t v___x_947_; lean_object* v_bkt_948_; uint8_t v___x_949_; 
v___x_935_ = lean_array_get_size(v_buckets_931_);
v___x_936_ = l_Lean_Expr_hash(v_a_928_);
v___x_937_ = 32ULL;
v___x_938_ = lean_uint64_shift_right(v___x_936_, v___x_937_);
v_fold_939_ = lean_uint64_xor(v___x_936_, v___x_938_);
v___x_940_ = 16ULL;
v___x_941_ = lean_uint64_shift_right(v_fold_939_, v___x_940_);
v___x_942_ = lean_uint64_xor(v_fold_939_, v___x_941_);
v___x_943_ = lean_uint64_to_usize(v___x_942_);
v___x_944_ = lean_usize_of_nat(v___x_935_);
v___x_945_ = ((size_t)1ULL);
v___x_946_ = lean_usize_sub(v___x_944_, v___x_945_);
v___x_947_ = lean_usize_land(v___x_943_, v___x_946_);
v_bkt_948_ = lean_array_uget_borrowed(v_buckets_931_, v___x_947_);
v___x_949_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__19___redArg(v_a_928_, v_bkt_948_);
if (v___x_949_ == 0)
{
lean_object* v___x_950_; lean_object* v_size_x27_951_; lean_object* v___x_952_; lean_object* v_buckets_x27_953_; lean_object* v___x_954_; lean_object* v___x_955_; lean_object* v___x_956_; lean_object* v___x_957_; lean_object* v___x_958_; uint8_t v___x_959_; 
v___x_950_ = lean_unsigned_to_nat(1u);
v_size_x27_951_ = lean_nat_add(v_size_930_, v___x_950_);
lean_dec(v_size_930_);
lean_inc(v_bkt_948_);
v___x_952_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_952_, 0, v_a_928_);
lean_ctor_set(v___x_952_, 1, v_b_929_);
lean_ctor_set(v___x_952_, 2, v_bkt_948_);
v_buckets_x27_953_ = lean_array_uset(v_buckets_931_, v___x_947_, v___x_952_);
v___x_954_ = lean_unsigned_to_nat(4u);
v___x_955_ = lean_nat_mul(v_size_x27_951_, v___x_954_);
v___x_956_ = lean_unsigned_to_nat(3u);
v___x_957_ = lean_nat_div(v___x_955_, v___x_956_);
lean_dec(v___x_955_);
v___x_958_ = lean_array_get_size(v_buckets_x27_953_);
v___x_959_ = lean_nat_dec_le(v___x_957_, v___x_958_);
lean_dec(v___x_957_);
if (v___x_959_ == 0)
{
lean_object* v_val_960_; lean_object* v___x_962_; 
v_val_960_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__20___redArg(v_buckets_x27_953_);
if (v_isShared_934_ == 0)
{
lean_ctor_set(v___x_933_, 1, v_val_960_);
lean_ctor_set(v___x_933_, 0, v_size_x27_951_);
v___x_962_ = v___x_933_;
goto v_reusejp_961_;
}
else
{
lean_object* v_reuseFailAlloc_963_; 
v_reuseFailAlloc_963_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_963_, 0, v_size_x27_951_);
lean_ctor_set(v_reuseFailAlloc_963_, 1, v_val_960_);
v___x_962_ = v_reuseFailAlloc_963_;
goto v_reusejp_961_;
}
v_reusejp_961_:
{
return v___x_962_;
}
}
else
{
lean_object* v___x_965_; 
if (v_isShared_934_ == 0)
{
lean_ctor_set(v___x_933_, 1, v_buckets_x27_953_);
lean_ctor_set(v___x_933_, 0, v_size_x27_951_);
v___x_965_ = v___x_933_;
goto v_reusejp_964_;
}
else
{
lean_object* v_reuseFailAlloc_966_; 
v_reuseFailAlloc_966_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_966_, 0, v_size_x27_951_);
lean_ctor_set(v_reuseFailAlloc_966_, 1, v_buckets_x27_953_);
v___x_965_ = v_reuseFailAlloc_966_;
goto v_reusejp_964_;
}
v_reusejp_964_:
{
return v___x_965_;
}
}
}
else
{
lean_object* v___x_967_; lean_object* v_buckets_x27_968_; lean_object* v___x_969_; lean_object* v___x_970_; lean_object* v___x_972_; 
lean_inc(v_bkt_948_);
v___x_967_ = lean_box(0);
v_buckets_x27_968_ = lean_array_uset(v_buckets_931_, v___x_947_, v___x_967_);
v___x_969_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__21___redArg(v_a_928_, v_b_929_, v_bkt_948_);
v___x_970_ = lean_array_uset(v_buckets_x27_968_, v___x_947_, v___x_969_);
if (v_isShared_934_ == 0)
{
lean_ctor_set(v___x_933_, 1, v___x_970_);
v___x_972_ = v___x_933_;
goto v_reusejp_971_;
}
else
{
lean_object* v_reuseFailAlloc_973_; 
v_reuseFailAlloc_973_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_973_, 0, v_size_930_);
lean_ctor_set(v_reuseFailAlloc_973_, 1, v___x_970_);
v___x_972_ = v_reuseFailAlloc_973_;
goto v_reusejp_971_;
}
v_reusejp_971_:
{
return v___x_972_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8___lam__1(lean_object* v_a_975_, lean_object* v_e_976_, lean_object* v_a_977_){
_start:
{
lean_object* v___x_979_; lean_object* v___x_980_; lean_object* v___x_981_; lean_object* v___x_982_; 
v___x_979_ = lean_st_ref_take(v_a_975_);
v___x_980_ = lean_box(0);
v___x_981_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12___redArg(v___x_979_, v_e_976_, v_a_977_);
v___x_982_ = lean_st_ref_put(v_a_975_, v___x_981_);
return v___x_980_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8___lam__1___boxed(lean_object* v_a_983_, lean_object* v_e_984_, lean_object* v_a_985_, lean_object* v___y_986_){
_start:
{
lean_object* v_res_987_; 
v_res_987_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8___lam__1(v_a_983_, v_e_984_, v_a_985_);
lean_dec(v_a_983_);
return v_res_987_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23___lam__0___boxed(lean_object* v_fvars_988_, lean_object* v_fn_989_, lean_object* v_body_990_, lean_object* v_x_991_, lean_object* v___y_992_, lean_object* v___y_993_, lean_object* v___y_994_, lean_object* v___y_995_, lean_object* v___y_996_, lean_object* v___y_997_, lean_object* v___y_998_){
_start:
{
lean_object* v_res_999_; 
v_res_999_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23___lam__0(v_fvars_988_, v_fn_989_, v_body_990_, v_x_991_, v___y_992_, v___y_993_, v___y_994_, v___y_995_, v___y_996_, v___y_997_);
lean_dec(v___y_997_);
lean_dec_ref(v___y_996_);
lean_dec(v___y_995_);
lean_dec_ref(v___y_994_);
lean_dec(v___y_993_);
lean_dec(v___y_992_);
return v_res_999_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13(lean_object* v_fn_1002_, lean_object* v_e_1003_, lean_object* v___y_1004_, lean_object* v___y_1005_, lean_object* v___y_1006_, lean_object* v___y_1007_, lean_object* v___y_1008_, lean_object* v___y_1009_){
_start:
{
lean_object* v___x_1011_; lean_object* v___x_1012_; 
v___x_1011_ = ((lean_object*)(l_Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13___closed__0));
v___x_1012_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23(v_fn_1002_, v___x_1011_, v_e_1003_, v___y_1004_, v___y_1005_, v___y_1006_, v___y_1007_, v___y_1008_, v___y_1009_);
return v___x_1012_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14_spec__25___lam__0(lean_object* v_fvars_1013_, lean_object* v_fn_1014_, lean_object* v_body_1015_, lean_object* v_x_1016_, lean_object* v___y_1017_, lean_object* v___y_1018_, lean_object* v___y_1019_, lean_object* v___y_1020_, lean_object* v___y_1021_, lean_object* v___y_1022_){
_start:
{
lean_object* v___x_1024_; lean_object* v___x_1025_; 
v___x_1024_ = lean_array_push(v_fvars_1013_, v_x_1016_);
v___x_1025_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14_spec__25(v_fn_1014_, v___x_1024_, v_body_1015_, v___y_1017_, v___y_1018_, v___y_1019_, v___y_1020_, v___y_1021_, v___y_1022_);
return v___x_1025_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14_spec__25___lam__0___boxed(lean_object* v_fvars_1026_, lean_object* v_fn_1027_, lean_object* v_body_1028_, lean_object* v_x_1029_, lean_object* v___y_1030_, lean_object* v___y_1031_, lean_object* v___y_1032_, lean_object* v___y_1033_, lean_object* v___y_1034_, lean_object* v___y_1035_, lean_object* v___y_1036_){
_start:
{
lean_object* v_res_1037_; 
v_res_1037_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14_spec__25___lam__0(v_fvars_1026_, v_fn_1027_, v_body_1028_, v_x_1029_, v___y_1030_, v___y_1031_, v___y_1032_, v___y_1033_, v___y_1034_, v___y_1035_);
lean_dec(v___y_1035_);
lean_dec_ref(v___y_1034_);
lean_dec(v___y_1033_);
lean_dec_ref(v___y_1032_);
lean_dec(v___y_1031_);
lean_dec(v___y_1030_);
return v_res_1037_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14_spec__25(lean_object* v_fn_1038_, lean_object* v_fvars_1039_, lean_object* v_a_1040_, lean_object* v___y_1041_, lean_object* v___y_1042_, lean_object* v___y_1043_, lean_object* v___y_1044_, lean_object* v___y_1045_, lean_object* v___y_1046_){
_start:
{
if (lean_obj_tag(v_a_1040_) == 6)
{
lean_object* v_binderName_1048_; lean_object* v_binderType_1049_; lean_object* v_body_1050_; uint8_t v_binderInfo_1051_; lean_object* v___f_1052_; lean_object* v_d_1053_; lean_object* v___x_1054_; 
v_binderName_1048_ = lean_ctor_get(v_a_1040_, 0);
lean_inc(v_binderName_1048_);
v_binderType_1049_ = lean_ctor_get(v_a_1040_, 1);
lean_inc_ref(v_binderType_1049_);
v_body_1050_ = lean_ctor_get(v_a_1040_, 2);
lean_inc_ref(v_body_1050_);
v_binderInfo_1051_ = lean_ctor_get_uint8(v_a_1040_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_a_1040_, 3);
lean_inc_ref(v_fn_1038_);
lean_inc_ref(v_fvars_1039_);
v___f_1052_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14_spec__25___lam__0___boxed), 11, 3);
lean_closure_set(v___f_1052_, 0, v_fvars_1039_);
lean_closure_set(v___f_1052_, 1, v_fn_1038_);
lean_closure_set(v___f_1052_, 2, v_body_1050_);
v_d_1053_ = lean_expr_instantiate_rev(v_binderType_1049_, v_fvars_1039_);
lean_dec_ref(v_fvars_1039_);
lean_dec_ref(v_binderType_1049_);
lean_inc_ref(v_d_1053_);
v___x_1054_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8(v_fn_1038_, v_d_1053_, v___y_1041_, v___y_1042_, v___y_1043_, v___y_1044_, v___y_1045_, v___y_1046_);
if (lean_obj_tag(v___x_1054_) == 0)
{
uint8_t v___x_1055_; lean_object* v___x_1056_; 
lean_dec_ref_known(v___x_1054_, 1);
v___x_1055_ = 0;
v___x_1056_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23_spec__25___redArg(v_binderName_1048_, v_binderInfo_1051_, v_d_1053_, v___f_1052_, v___x_1055_, v___y_1041_, v___y_1042_, v___y_1043_, v___y_1044_, v___y_1045_, v___y_1046_);
return v___x_1056_;
}
else
{
lean_dec_ref(v_d_1053_);
lean_dec_ref(v___f_1052_);
lean_dec(v_binderName_1048_);
return v___x_1054_;
}
}
else
{
lean_object* v___x_1057_; lean_object* v___x_1058_; 
v___x_1057_ = lean_expr_instantiate_rev(v_a_1040_, v_fvars_1039_);
lean_dec_ref(v_fvars_1039_);
lean_dec_ref(v_a_1040_);
v___x_1058_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8(v_fn_1038_, v___x_1057_, v___y_1041_, v___y_1042_, v___y_1043_, v___y_1044_, v___y_1045_, v___y_1046_);
return v___x_1058_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14(lean_object* v_fn_1059_, lean_object* v_e_1060_, lean_object* v___y_1061_, lean_object* v___y_1062_, lean_object* v___y_1063_, lean_object* v___y_1064_, lean_object* v___y_1065_, lean_object* v___y_1066_){
_start:
{
lean_object* v___x_1068_; lean_object* v___x_1069_; 
v___x_1068_ = ((lean_object*)(l_Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13___closed__0));
v___x_1069_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14_spec__25(v_fn_1059_, v___x_1068_, v_e_1060_, v___y_1061_, v___y_1062_, v___y_1063_, v___y_1064_, v___y_1065_, v___y_1066_);
return v___x_1069_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27___lam__0(lean_object* v_fvars_1070_, lean_object* v_fn_1071_, lean_object* v_body_1072_, lean_object* v_x_1073_, lean_object* v___y_1074_, lean_object* v___y_1075_, lean_object* v___y_1076_, lean_object* v___y_1077_, lean_object* v___y_1078_, lean_object* v___y_1079_){
_start:
{
lean_object* v___x_1081_; lean_object* v___x_1082_; 
v___x_1081_ = lean_array_push(v_fvars_1070_, v_x_1073_);
v___x_1082_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27(v_fn_1071_, v___x_1081_, v_body_1072_, v___y_1074_, v___y_1075_, v___y_1076_, v___y_1077_, v___y_1078_, v___y_1079_);
return v___x_1082_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27___lam__0___boxed(lean_object* v_fvars_1083_, lean_object* v_fn_1084_, lean_object* v_body_1085_, lean_object* v_x_1086_, lean_object* v___y_1087_, lean_object* v___y_1088_, lean_object* v___y_1089_, lean_object* v___y_1090_, lean_object* v___y_1091_, lean_object* v___y_1092_, lean_object* v___y_1093_){
_start:
{
lean_object* v_res_1094_; 
v_res_1094_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27___lam__0(v_fvars_1083_, v_fn_1084_, v_body_1085_, v_x_1086_, v___y_1087_, v___y_1088_, v___y_1089_, v___y_1090_, v___y_1091_, v___y_1092_);
lean_dec(v___y_1092_);
lean_dec_ref(v___y_1091_);
lean_dec(v___y_1090_);
lean_dec_ref(v___y_1089_);
lean_dec(v___y_1088_);
lean_dec(v___y_1087_);
return v_res_1094_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27(lean_object* v_fn_1095_, lean_object* v_fvars_1096_, lean_object* v_a_1097_, lean_object* v___y_1098_, lean_object* v___y_1099_, lean_object* v___y_1100_, lean_object* v___y_1101_, lean_object* v___y_1102_, lean_object* v___y_1103_){
_start:
{
if (lean_obj_tag(v_a_1097_) == 8)
{
lean_object* v_declName_1105_; lean_object* v_type_1106_; lean_object* v_value_1107_; lean_object* v_body_1108_; lean_object* v___f_1109_; lean_object* v_d_1110_; lean_object* v_v_1111_; lean_object* v___x_1112_; 
v_declName_1105_ = lean_ctor_get(v_a_1097_, 0);
lean_inc(v_declName_1105_);
v_type_1106_ = lean_ctor_get(v_a_1097_, 1);
lean_inc_ref(v_type_1106_);
v_value_1107_ = lean_ctor_get(v_a_1097_, 2);
lean_inc_ref(v_value_1107_);
v_body_1108_ = lean_ctor_get(v_a_1097_, 3);
lean_inc_ref(v_body_1108_);
lean_dec_ref_known(v_a_1097_, 4);
lean_inc_ref_n(v_fn_1095_, 2);
lean_inc_ref(v_fvars_1096_);
v___f_1109_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27___lam__0___boxed), 11, 3);
lean_closure_set(v___f_1109_, 0, v_fvars_1096_);
lean_closure_set(v___f_1109_, 1, v_fn_1095_);
lean_closure_set(v___f_1109_, 2, v_body_1108_);
v_d_1110_ = lean_expr_instantiate_rev(v_type_1106_, v_fvars_1096_);
lean_dec_ref(v_type_1106_);
v_v_1111_ = lean_expr_instantiate_rev(v_value_1107_, v_fvars_1096_);
lean_dec_ref(v_fvars_1096_);
lean_dec_ref(v_value_1107_);
lean_inc_ref(v_d_1110_);
v___x_1112_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8(v_fn_1095_, v_d_1110_, v___y_1098_, v___y_1099_, v___y_1100_, v___y_1101_, v___y_1102_, v___y_1103_);
if (lean_obj_tag(v___x_1112_) == 0)
{
lean_object* v___x_1113_; 
lean_dec_ref_known(v___x_1112_, 1);
lean_inc_ref(v_v_1111_);
v___x_1113_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8(v_fn_1095_, v_v_1111_, v___y_1098_, v___y_1099_, v___y_1100_, v___y_1101_, v___y_1102_, v___y_1103_);
if (lean_obj_tag(v___x_1113_) == 0)
{
uint8_t v___x_1114_; uint8_t v___x_1115_; lean_object* v___x_1116_; 
lean_dec_ref_known(v___x_1113_, 1);
v___x_1114_ = 0;
v___x_1115_ = 0;
v___x_1116_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27_spec__30___redArg(v_declName_1105_, v_d_1110_, v_v_1111_, v___f_1109_, v___x_1114_, v___x_1115_, v___y_1098_, v___y_1099_, v___y_1100_, v___y_1101_, v___y_1102_, v___y_1103_);
return v___x_1116_;
}
else
{
lean_dec_ref(v_v_1111_);
lean_dec_ref(v_d_1110_);
lean_dec_ref(v___f_1109_);
lean_dec(v_declName_1105_);
return v___x_1113_;
}
}
else
{
lean_dec_ref(v_v_1111_);
lean_dec_ref(v_d_1110_);
lean_dec_ref(v___f_1109_);
lean_dec(v_declName_1105_);
lean_dec_ref(v_fn_1095_);
return v___x_1112_;
}
}
else
{
lean_object* v___x_1117_; lean_object* v___x_1118_; 
v___x_1117_ = lean_expr_instantiate_rev(v_a_1097_, v_fvars_1096_);
lean_dec_ref(v_fvars_1096_);
lean_dec_ref(v_a_1097_);
v___x_1118_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8(v_fn_1095_, v___x_1117_, v___y_1098_, v___y_1099_, v___y_1100_, v___y_1101_, v___y_1102_, v___y_1103_);
return v___x_1118_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15(lean_object* v_fn_1119_, lean_object* v_e_1120_, lean_object* v___y_1121_, lean_object* v___y_1122_, lean_object* v___y_1123_, lean_object* v___y_1124_, lean_object* v___y_1125_, lean_object* v___y_1126_){
_start:
{
lean_object* v___x_1128_; lean_object* v___x_1129_; 
v___x_1128_ = ((lean_object*)(l_Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13___closed__0));
v___x_1129_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27(v_fn_1119_, v___x_1128_, v_e_1120_, v___y_1121_, v___y_1122_, v___y_1123_, v___y_1124_, v___y_1125_, v___y_1126_);
return v___x_1129_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8(lean_object* v_fn_1130_, lean_object* v_e_1131_, lean_object* v_a_1132_, lean_object* v___y_1133_, lean_object* v___y_1134_, lean_object* v___y_1135_, lean_object* v___y_1136_, lean_object* v___y_1137_){
_start:
{
lean_object* v_a_1140_; lean_object* v___y_1152_; lean_object* v___x_1154_; lean_object* v___x_1155_; 
lean_inc(v_a_1132_);
v___x_1154_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_1154_, 0, lean_box(0));
lean_closure_set(v___x_1154_, 1, lean_box(0));
lean_closure_set(v___x_1154_, 2, v_a_1132_);
v___x_1155_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8___lam__0(lean_box(0), v___x_1154_, v___y_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_);
if (lean_obj_tag(v___x_1155_) == 0)
{
lean_object* v_a_1156_; lean_object* v___x_1158_; uint8_t v_isShared_1159_; uint8_t v_isSharedCheck_1189_; 
v_a_1156_ = lean_ctor_get(v___x_1155_, 0);
v_isSharedCheck_1189_ = !lean_is_exclusive(v___x_1155_);
if (v_isSharedCheck_1189_ == 0)
{
v___x_1158_ = v___x_1155_;
v_isShared_1159_ = v_isSharedCheck_1189_;
goto v_resetjp_1157_;
}
else
{
lean_inc(v_a_1156_);
lean_dec(v___x_1155_);
v___x_1158_ = lean_box(0);
v_isShared_1159_ = v_isSharedCheck_1189_;
goto v_resetjp_1157_;
}
v_resetjp_1157_:
{
lean_object* v___x_1160_; 
v___x_1160_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11___redArg(v_a_1156_, v_e_1131_);
lean_dec(v_a_1156_);
if (lean_obj_tag(v___x_1160_) == 0)
{
lean_object* v___x_1161_; 
lean_del_object(v___x_1158_);
lean_inc_ref(v_fn_1130_);
lean_inc(v___y_1137_);
lean_inc_ref(v___y_1136_);
lean_inc(v___y_1135_);
lean_inc_ref(v___y_1134_);
lean_inc(v___y_1133_);
lean_inc_ref(v_e_1131_);
v___x_1161_ = lean_apply_7(v_fn_1130_, v_e_1131_, v___y_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_, lean_box(0));
if (lean_obj_tag(v___x_1161_) == 0)
{
lean_object* v_a_1162_; uint8_t v___x_1163_; 
v_a_1162_ = lean_ctor_get(v___x_1161_, 0);
lean_inc(v_a_1162_);
lean_dec_ref_known(v___x_1161_, 1);
v___x_1163_ = lean_unbox(v_a_1162_);
lean_dec(v_a_1162_);
if (v___x_1163_ == 0)
{
lean_object* v___x_1164_; 
lean_dec_ref(v_fn_1130_);
v___x_1164_ = lean_box(0);
v_a_1140_ = v___x_1164_;
goto v___jp_1139_;
}
else
{
switch(lean_obj_tag(v_e_1131_))
{
case 7:
{
lean_object* v___x_1165_; 
lean_inc_ref(v_e_1131_);
v___x_1165_ = l_Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13(v_fn_1130_, v_e_1131_, v_a_1132_, v___y_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_);
v___y_1152_ = v___x_1165_;
goto v___jp_1151_;
}
case 6:
{
lean_object* v___x_1166_; 
lean_inc_ref(v_e_1131_);
v___x_1166_ = l_Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14(v_fn_1130_, v_e_1131_, v_a_1132_, v___y_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_);
v___y_1152_ = v___x_1166_;
goto v___jp_1151_;
}
case 8:
{
lean_object* v___x_1167_; 
lean_inc_ref(v_e_1131_);
v___x_1167_ = l_Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15(v_fn_1130_, v_e_1131_, v_a_1132_, v___y_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_);
v___y_1152_ = v___x_1167_;
goto v___jp_1151_;
}
case 5:
{
lean_object* v_fn_1168_; lean_object* v_arg_1169_; lean_object* v___x_1170_; 
v_fn_1168_ = lean_ctor_get(v_e_1131_, 0);
v_arg_1169_ = lean_ctor_get(v_e_1131_, 1);
lean_inc_ref(v_fn_1168_);
lean_inc_ref(v_fn_1130_);
v___x_1170_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8(v_fn_1130_, v_fn_1168_, v_a_1132_, v___y_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_);
if (lean_obj_tag(v___x_1170_) == 0)
{
lean_object* v___x_1171_; 
lean_dec_ref_known(v___x_1170_, 1);
lean_inc_ref(v_arg_1169_);
v___x_1171_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8(v_fn_1130_, v_arg_1169_, v_a_1132_, v___y_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_);
v___y_1152_ = v___x_1171_;
goto v___jp_1151_;
}
else
{
lean_dec_ref_known(v_e_1131_, 2);
lean_dec_ref(v_fn_1130_);
return v___x_1170_;
}
}
case 10:
{
lean_object* v_expr_1172_; lean_object* v___x_1173_; 
v_expr_1172_ = lean_ctor_get(v_e_1131_, 1);
lean_inc_ref(v_expr_1172_);
v___x_1173_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8(v_fn_1130_, v_expr_1172_, v_a_1132_, v___y_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_);
v___y_1152_ = v___x_1173_;
goto v___jp_1151_;
}
case 11:
{
lean_object* v_struct_1174_; lean_object* v___x_1175_; 
v_struct_1174_ = lean_ctor_get(v_e_1131_, 2);
lean_inc_ref(v_struct_1174_);
v___x_1175_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8(v_fn_1130_, v_struct_1174_, v_a_1132_, v___y_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_);
v___y_1152_ = v___x_1175_;
goto v___jp_1151_;
}
default: 
{
lean_object* v___x_1176_; 
lean_dec_ref(v_fn_1130_);
v___x_1176_ = lean_box(0);
v_a_1140_ = v___x_1176_;
goto v___jp_1139_;
}
}
}
}
else
{
lean_object* v_a_1177_; lean_object* v___x_1179_; uint8_t v_isShared_1180_; uint8_t v_isSharedCheck_1184_; 
lean_dec_ref(v_e_1131_);
lean_dec_ref(v_fn_1130_);
v_a_1177_ = lean_ctor_get(v___x_1161_, 0);
v_isSharedCheck_1184_ = !lean_is_exclusive(v___x_1161_);
if (v_isSharedCheck_1184_ == 0)
{
v___x_1179_ = v___x_1161_;
v_isShared_1180_ = v_isSharedCheck_1184_;
goto v_resetjp_1178_;
}
else
{
lean_inc(v_a_1177_);
lean_dec(v___x_1161_);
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
else
{
lean_object* v_val_1185_; lean_object* v___x_1187_; 
lean_dec_ref(v_e_1131_);
lean_dec_ref(v_fn_1130_);
v_val_1185_ = lean_ctor_get(v___x_1160_, 0);
lean_inc(v_val_1185_);
lean_dec_ref_known(v___x_1160_, 1);
if (v_isShared_1159_ == 0)
{
lean_ctor_set(v___x_1158_, 0, v_val_1185_);
v___x_1187_ = v___x_1158_;
goto v_reusejp_1186_;
}
else
{
lean_object* v_reuseFailAlloc_1188_; 
v_reuseFailAlloc_1188_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1188_, 0, v_val_1185_);
v___x_1187_ = v_reuseFailAlloc_1188_;
goto v_reusejp_1186_;
}
v_reusejp_1186_:
{
return v___x_1187_;
}
}
}
}
else
{
lean_object* v_a_1190_; lean_object* v___x_1192_; uint8_t v_isShared_1193_; uint8_t v_isSharedCheck_1197_; 
lean_dec_ref(v_e_1131_);
lean_dec_ref(v_fn_1130_);
v_a_1190_ = lean_ctor_get(v___x_1155_, 0);
v_isSharedCheck_1197_ = !lean_is_exclusive(v___x_1155_);
if (v_isSharedCheck_1197_ == 0)
{
v___x_1192_ = v___x_1155_;
v_isShared_1193_ = v_isSharedCheck_1197_;
goto v_resetjp_1191_;
}
else
{
lean_inc(v_a_1190_);
lean_dec(v___x_1155_);
v___x_1192_ = lean_box(0);
v_isShared_1193_ = v_isSharedCheck_1197_;
goto v_resetjp_1191_;
}
v_resetjp_1191_:
{
lean_object* v___x_1195_; 
if (v_isShared_1193_ == 0)
{
v___x_1195_ = v___x_1192_;
goto v_reusejp_1194_;
}
else
{
lean_object* v_reuseFailAlloc_1196_; 
v_reuseFailAlloc_1196_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1196_, 0, v_a_1190_);
v___x_1195_ = v_reuseFailAlloc_1196_;
goto v_reusejp_1194_;
}
v_reusejp_1194_:
{
return v___x_1195_;
}
}
}
v___jp_1139_:
{
lean_object* v___f_1141_; lean_object* v___x_1142_; 
lean_inc(v_a_1132_);
v___f_1141_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8___lam__1___boxed), 4, 3);
lean_closure_set(v___f_1141_, 0, v_a_1132_);
lean_closure_set(v___f_1141_, 1, v_e_1131_);
lean_closure_set(v___f_1141_, 2, v_a_1140_);
v___x_1142_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8___lam__0(lean_box(0), v___f_1141_, v___y_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_);
if (lean_obj_tag(v___x_1142_) == 0)
{
lean_object* v___x_1144_; uint8_t v_isShared_1145_; uint8_t v_isSharedCheck_1149_; 
v_isSharedCheck_1149_ = !lean_is_exclusive(v___x_1142_);
if (v_isSharedCheck_1149_ == 0)
{
lean_object* v_unused_1150_; 
v_unused_1150_ = lean_ctor_get(v___x_1142_, 0);
lean_dec(v_unused_1150_);
v___x_1144_ = v___x_1142_;
v_isShared_1145_ = v_isSharedCheck_1149_;
goto v_resetjp_1143_;
}
else
{
lean_dec(v___x_1142_);
v___x_1144_ = lean_box(0);
v_isShared_1145_ = v_isSharedCheck_1149_;
goto v_resetjp_1143_;
}
v_resetjp_1143_:
{
lean_object* v___x_1147_; 
if (v_isShared_1145_ == 0)
{
lean_ctor_set(v___x_1144_, 0, v_a_1140_);
v___x_1147_ = v___x_1144_;
goto v_reusejp_1146_;
}
else
{
lean_object* v_reuseFailAlloc_1148_; 
v_reuseFailAlloc_1148_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1148_, 0, v_a_1140_);
v___x_1147_ = v_reuseFailAlloc_1148_;
goto v_reusejp_1146_;
}
v_reusejp_1146_:
{
return v___x_1147_;
}
}
}
else
{
return v___x_1142_;
}
}
v___jp_1151_:
{
if (lean_obj_tag(v___y_1152_) == 0)
{
lean_object* v_a_1153_; 
v_a_1153_ = lean_ctor_get(v___y_1152_, 0);
lean_inc(v_a_1153_);
lean_dec_ref_known(v___y_1152_, 1);
v_a_1140_ = v_a_1153_;
goto v___jp_1139_;
}
else
{
lean_dec_ref(v_e_1131_);
return v___y_1152_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23(lean_object* v_fn_1198_, lean_object* v_fvars_1199_, lean_object* v_a_1200_, lean_object* v___y_1201_, lean_object* v___y_1202_, lean_object* v___y_1203_, lean_object* v___y_1204_, lean_object* v___y_1205_, lean_object* v___y_1206_){
_start:
{
if (lean_obj_tag(v_a_1200_) == 7)
{
lean_object* v_binderName_1208_; lean_object* v_binderType_1209_; lean_object* v_body_1210_; uint8_t v_binderInfo_1211_; lean_object* v___f_1212_; lean_object* v_d_1213_; lean_object* v___x_1214_; 
v_binderName_1208_ = lean_ctor_get(v_a_1200_, 0);
lean_inc(v_binderName_1208_);
v_binderType_1209_ = lean_ctor_get(v_a_1200_, 1);
lean_inc_ref(v_binderType_1209_);
v_body_1210_ = lean_ctor_get(v_a_1200_, 2);
lean_inc_ref(v_body_1210_);
v_binderInfo_1211_ = lean_ctor_get_uint8(v_a_1200_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_a_1200_, 3);
lean_inc_ref(v_fn_1198_);
lean_inc_ref(v_fvars_1199_);
v___f_1212_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23___lam__0___boxed), 11, 3);
lean_closure_set(v___f_1212_, 0, v_fvars_1199_);
lean_closure_set(v___f_1212_, 1, v_fn_1198_);
lean_closure_set(v___f_1212_, 2, v_body_1210_);
v_d_1213_ = lean_expr_instantiate_rev(v_binderType_1209_, v_fvars_1199_);
lean_dec_ref(v_fvars_1199_);
lean_dec_ref(v_binderType_1209_);
lean_inc_ref(v_d_1213_);
v___x_1214_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8(v_fn_1198_, v_d_1213_, v___y_1201_, v___y_1202_, v___y_1203_, v___y_1204_, v___y_1205_, v___y_1206_);
if (lean_obj_tag(v___x_1214_) == 0)
{
uint8_t v___x_1215_; lean_object* v___x_1216_; 
lean_dec_ref_known(v___x_1214_, 1);
v___x_1215_ = 0;
v___x_1216_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23_spec__25___redArg(v_binderName_1208_, v_binderInfo_1211_, v_d_1213_, v___f_1212_, v___x_1215_, v___y_1201_, v___y_1202_, v___y_1203_, v___y_1204_, v___y_1205_, v___y_1206_);
return v___x_1216_;
}
else
{
lean_dec_ref(v_d_1213_);
lean_dec_ref(v___f_1212_);
lean_dec(v_binderName_1208_);
return v___x_1214_;
}
}
else
{
lean_object* v___x_1217_; lean_object* v___x_1218_; 
v___x_1217_ = lean_expr_instantiate_rev(v_a_1200_, v_fvars_1199_);
lean_dec_ref(v_fvars_1199_);
lean_dec_ref(v_a_1200_);
v___x_1218_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8(v_fn_1198_, v___x_1217_, v___y_1201_, v___y_1202_, v___y_1203_, v___y_1204_, v___y_1205_, v___y_1206_);
return v___x_1218_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23___lam__0(lean_object* v_fvars_1219_, lean_object* v_fn_1220_, lean_object* v_body_1221_, lean_object* v_x_1222_, lean_object* v___y_1223_, lean_object* v___y_1224_, lean_object* v___y_1225_, lean_object* v___y_1226_, lean_object* v___y_1227_, lean_object* v___y_1228_){
_start:
{
lean_object* v___x_1230_; lean_object* v___x_1231_; 
v___x_1230_ = lean_array_push(v_fvars_1219_, v_x_1222_);
v___x_1231_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23(v_fn_1220_, v___x_1230_, v_body_1221_, v___y_1223_, v___y_1224_, v___y_1225_, v___y_1226_, v___y_1227_, v___y_1228_);
return v___x_1231_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13___boxed(lean_object* v_fn_1232_, lean_object* v_e_1233_, lean_object* v___y_1234_, lean_object* v___y_1235_, lean_object* v___y_1236_, lean_object* v___y_1237_, lean_object* v___y_1238_, lean_object* v___y_1239_, lean_object* v___y_1240_){
_start:
{
lean_object* v_res_1241_; 
v_res_1241_ = l_Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13(v_fn_1232_, v_e_1233_, v___y_1234_, v___y_1235_, v___y_1236_, v___y_1237_, v___y_1238_, v___y_1239_);
lean_dec(v___y_1239_);
lean_dec_ref(v___y_1238_);
lean_dec(v___y_1237_);
lean_dec_ref(v___y_1236_);
lean_dec(v___y_1235_);
lean_dec(v___y_1234_);
return v_res_1241_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14___boxed(lean_object* v_fn_1242_, lean_object* v_e_1243_, lean_object* v___y_1244_, lean_object* v___y_1245_, lean_object* v___y_1246_, lean_object* v___y_1247_, lean_object* v___y_1248_, lean_object* v___y_1249_, lean_object* v___y_1250_){
_start:
{
lean_object* v_res_1251_; 
v_res_1251_ = l_Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14(v_fn_1242_, v_e_1243_, v___y_1244_, v___y_1245_, v___y_1246_, v___y_1247_, v___y_1248_, v___y_1249_);
lean_dec(v___y_1249_);
lean_dec_ref(v___y_1248_);
lean_dec(v___y_1247_);
lean_dec_ref(v___y_1246_);
lean_dec(v___y_1245_);
lean_dec(v___y_1244_);
return v_res_1251_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15___boxed(lean_object* v_fn_1252_, lean_object* v_e_1253_, lean_object* v___y_1254_, lean_object* v___y_1255_, lean_object* v___y_1256_, lean_object* v___y_1257_, lean_object* v___y_1258_, lean_object* v___y_1259_, lean_object* v___y_1260_){
_start:
{
lean_object* v_res_1261_; 
v_res_1261_ = l_Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15(v_fn_1252_, v_e_1253_, v___y_1254_, v___y_1255_, v___y_1256_, v___y_1257_, v___y_1258_, v___y_1259_);
lean_dec(v___y_1259_);
lean_dec_ref(v___y_1258_);
lean_dec(v___y_1257_);
lean_dec_ref(v___y_1256_);
lean_dec(v___y_1255_);
lean_dec(v___y_1254_);
return v_res_1261_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23___boxed(lean_object* v_fn_1262_, lean_object* v_fvars_1263_, lean_object* v_a_1264_, lean_object* v___y_1265_, lean_object* v___y_1266_, lean_object* v___y_1267_, lean_object* v___y_1268_, lean_object* v___y_1269_, lean_object* v___y_1270_, lean_object* v___y_1271_){
_start:
{
lean_object* v_res_1272_; 
v_res_1272_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23(v_fn_1262_, v_fvars_1263_, v_a_1264_, v___y_1265_, v___y_1266_, v___y_1267_, v___y_1268_, v___y_1269_, v___y_1270_);
lean_dec(v___y_1270_);
lean_dec_ref(v___y_1269_);
lean_dec(v___y_1268_);
lean_dec_ref(v___y_1267_);
lean_dec(v___y_1266_);
lean_dec(v___y_1265_);
return v_res_1272_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14_spec__25___boxed(lean_object* v_fn_1273_, lean_object* v_fvars_1274_, lean_object* v_a_1275_, lean_object* v___y_1276_, lean_object* v___y_1277_, lean_object* v___y_1278_, lean_object* v___y_1279_, lean_object* v___y_1280_, lean_object* v___y_1281_, lean_object* v___y_1282_){
_start:
{
lean_object* v_res_1283_; 
v_res_1283_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__14_spec__25(v_fn_1273_, v_fvars_1274_, v_a_1275_, v___y_1276_, v___y_1277_, v___y_1278_, v___y_1279_, v___y_1280_, v___y_1281_);
lean_dec(v___y_1281_);
lean_dec_ref(v___y_1280_);
lean_dec(v___y_1279_);
lean_dec_ref(v___y_1278_);
lean_dec(v___y_1277_);
lean_dec(v___y_1276_);
return v_res_1283_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27___boxed(lean_object* v_fn_1284_, lean_object* v_fvars_1285_, lean_object* v_a_1286_, lean_object* v___y_1287_, lean_object* v___y_1288_, lean_object* v___y_1289_, lean_object* v___y_1290_, lean_object* v___y_1291_, lean_object* v___y_1292_, lean_object* v___y_1293_){
_start:
{
lean_object* v_res_1294_; 
v_res_1294_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27(v_fn_1284_, v_fvars_1285_, v_a_1286_, v___y_1287_, v___y_1288_, v___y_1289_, v___y_1290_, v___y_1291_, v___y_1292_);
lean_dec(v___y_1292_);
lean_dec_ref(v___y_1291_);
lean_dec(v___y_1290_);
lean_dec_ref(v___y_1289_);
lean_dec(v___y_1288_);
lean_dec(v___y_1287_);
return v_res_1294_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8___boxed(lean_object* v_fn_1295_, lean_object* v_e_1296_, lean_object* v_a_1297_, lean_object* v___y_1298_, lean_object* v___y_1299_, lean_object* v___y_1300_, lean_object* v___y_1301_, lean_object* v___y_1302_, lean_object* v___y_1303_){
_start:
{
lean_object* v_res_1304_; 
v_res_1304_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8(v_fn_1295_, v_e_1296_, v_a_1297_, v___y_1298_, v___y_1299_, v___y_1300_, v___y_1301_, v___y_1302_);
lean_dec(v___y_1302_);
lean_dec_ref(v___y_1301_);
lean_dec(v___y_1300_);
lean_dec_ref(v___y_1299_);
lean_dec(v___y_1298_);
lean_dec(v_a_1297_);
return v_res_1304_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___lam__0(lean_object* v_00_u03b1_1305_, lean_object* v_x_1306_, lean_object* v___y_1307_, lean_object* v___y_1308_, lean_object* v___y_1309_, lean_object* v___y_1310_, lean_object* v___y_1311_){
_start:
{
lean_object* v___x_1313_; lean_object* v___x_1314_; 
v___x_1313_ = lean_apply_1(v_x_1306_, lean_box(0));
v___x_1314_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1314_, 0, v___x_1313_);
return v___x_1314_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___lam__0___boxed(lean_object* v_00_u03b1_1315_, lean_object* v_x_1316_, lean_object* v___y_1317_, lean_object* v___y_1318_, lean_object* v___y_1319_, lean_object* v___y_1320_, lean_object* v___y_1321_, lean_object* v___y_1322_){
_start:
{
lean_object* v_res_1323_; 
v_res_1323_ = l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___lam__0(v_00_u03b1_1315_, v_x_1316_, v___y_1317_, v___y_1318_, v___y_1319_, v___y_1320_, v___y_1321_);
lean_dec(v___y_1321_);
lean_dec_ref(v___y_1320_);
lean_dec(v___y_1319_);
lean_dec_ref(v___y_1318_);
lean_dec(v___y_1317_);
return v_res_1323_;
}
}
static lean_object* _init_l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___closed__0(void){
_start:
{
lean_object* v___x_1324_; lean_object* v___x_1325_; lean_object* v___x_1326_; 
v___x_1324_ = lean_box(0);
v___x_1325_ = lean_unsigned_to_nat(16u);
v___x_1326_ = lean_mk_array(v___x_1325_, v___x_1324_);
return v___x_1326_;
}
}
static lean_object* _init_l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___closed__1(void){
_start:
{
lean_object* v___x_1327_; lean_object* v___x_1328_; lean_object* v___x_1329_; 
v___x_1327_ = lean_obj_once(&l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___closed__0, &l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___closed__0_once, _init_l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___closed__0);
v___x_1328_ = lean_unsigned_to_nat(0u);
v___x_1329_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1329_, 0, v___x_1328_);
lean_ctor_set(v___x_1329_, 1, v___x_1327_);
return v___x_1329_;
}
}
static lean_object* _init_l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___closed__2(void){
_start:
{
lean_object* v___x_1330_; lean_object* v___x_1331_; 
v___x_1330_ = lean_obj_once(&l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___closed__1, &l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___closed__1_once, _init_l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___closed__1);
v___x_1331_ = lean_alloc_closure((void*)(l_ST_Prim_mkRef___boxed), 4, 3);
lean_closure_set(v___x_1331_, 0, lean_box(0));
lean_closure_set(v___x_1331_, 1, lean_box(0));
lean_closure_set(v___x_1331_, 2, v___x_1330_);
return v___x_1331_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5(lean_object* v_input_1332_, lean_object* v_fn_1333_, lean_object* v___y_1334_, lean_object* v___y_1335_, lean_object* v___y_1336_, lean_object* v___y_1337_, lean_object* v___y_1338_){
_start:
{
lean_object* v___x_1340_; lean_object* v___x_1341_; lean_object* v_a_1342_; lean_object* v___x_1343_; 
v___x_1340_ = lean_obj_once(&l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___closed__2, &l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___closed__2_once, _init_l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___closed__2);
v___x_1341_ = l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___lam__0(lean_box(0), v___x_1340_, v___y_1334_, v___y_1335_, v___y_1336_, v___y_1337_, v___y_1338_);
v_a_1342_ = lean_ctor_get(v___x_1341_, 0);
lean_inc(v_a_1342_);
lean_dec_ref(v___x_1341_);
v___x_1343_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8(v_fn_1333_, v_input_1332_, v_a_1342_, v___y_1334_, v___y_1335_, v___y_1336_, v___y_1337_, v___y_1338_);
if (lean_obj_tag(v___x_1343_) == 0)
{
lean_object* v_a_1344_; lean_object* v___x_1345_; lean_object* v___x_1346_; lean_object* v___x_1348_; uint8_t v_isShared_1349_; uint8_t v_isSharedCheck_1353_; 
v_a_1344_ = lean_ctor_get(v___x_1343_, 0);
lean_inc(v_a_1344_);
lean_dec_ref_known(v___x_1343_, 1);
v___x_1345_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_1345_, 0, lean_box(0));
lean_closure_set(v___x_1345_, 1, lean_box(0));
lean_closure_set(v___x_1345_, 2, v_a_1342_);
v___x_1346_ = l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___lam__0(lean_box(0), v___x_1345_, v___y_1334_, v___y_1335_, v___y_1336_, v___y_1337_, v___y_1338_);
v_isSharedCheck_1353_ = !lean_is_exclusive(v___x_1346_);
if (v_isSharedCheck_1353_ == 0)
{
lean_object* v_unused_1354_; 
v_unused_1354_ = lean_ctor_get(v___x_1346_, 0);
lean_dec(v_unused_1354_);
v___x_1348_ = v___x_1346_;
v_isShared_1349_ = v_isSharedCheck_1353_;
goto v_resetjp_1347_;
}
else
{
lean_dec(v___x_1346_);
v___x_1348_ = lean_box(0);
v_isShared_1349_ = v_isSharedCheck_1353_;
goto v_resetjp_1347_;
}
v_resetjp_1347_:
{
lean_object* v___x_1351_; 
if (v_isShared_1349_ == 0)
{
lean_ctor_set(v___x_1348_, 0, v_a_1344_);
v___x_1351_ = v___x_1348_;
goto v_reusejp_1350_;
}
else
{
lean_object* v_reuseFailAlloc_1352_; 
v_reuseFailAlloc_1352_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1352_, 0, v_a_1344_);
v___x_1351_ = v_reuseFailAlloc_1352_;
goto v_reusejp_1350_;
}
v_reusejp_1350_:
{
return v___x_1351_;
}
}
}
else
{
lean_dec(v_a_1342_);
return v___x_1343_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5___boxed(lean_object* v_input_1355_, lean_object* v_fn_1356_, lean_object* v___y_1357_, lean_object* v___y_1358_, lean_object* v___y_1359_, lean_object* v___y_1360_, lean_object* v___y_1361_, lean_object* v___y_1362_){
_start:
{
lean_object* v_res_1363_; 
v_res_1363_ = l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5(v_input_1355_, v_fn_1356_, v___y_1357_, v___y_1358_, v___y_1359_, v___y_1360_, v___y_1361_);
lean_dec(v___y_1361_);
lean_dec_ref(v___y_1360_);
lean_dec(v___y_1359_);
lean_dec_ref(v___y_1358_);
lean_dec(v___y_1357_);
return v_res_1363_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4(lean_object* v_input_1364_, lean_object* v_fn_1365_, lean_object* v___y_1366_, lean_object* v___y_1367_, lean_object* v___y_1368_, lean_object* v___y_1369_, lean_object* v___y_1370_){
_start:
{
lean_object* v___f_1372_; lean_object* v___x_1373_; 
v___f_1372_ = lean_alloc_closure((void*)(l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4___lam__0___boxed), 8, 1);
lean_closure_set(v___f_1372_, 0, v_fn_1365_);
v___x_1373_ = l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5(v_input_1364_, v___f_1372_, v___y_1366_, v___y_1367_, v___y_1368_, v___y_1369_, v___y_1370_);
return v___x_1373_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4___boxed(lean_object* v_input_1374_, lean_object* v_fn_1375_, lean_object* v___y_1376_, lean_object* v___y_1377_, lean_object* v___y_1378_, lean_object* v___y_1379_, lean_object* v___y_1380_, lean_object* v___y_1381_){
_start:
{
lean_object* v_res_1382_; 
v_res_1382_ = l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4(v_input_1374_, v_fn_1375_, v___y_1376_, v___y_1377_, v___y_1378_, v___y_1379_, v___y_1380_);
lean_dec(v___y_1380_);
lean_dec_ref(v___y_1379_);
lean_dec(v___y_1378_);
lean_dec_ref(v___y_1377_);
lean_dec(v___y_1376_);
return v_res_1382_;
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5_spec__7(lean_object* v_fn_1383_, lean_object* v_x_1384_, lean_object* v_x_1385_, lean_object* v___y_1386_, lean_object* v___y_1387_, lean_object* v___y_1388_, lean_object* v___y_1389_, lean_object* v___y_1390_){
_start:
{
if (lean_obj_tag(v_x_1385_) == 0)
{
lean_object* v___x_1392_; 
lean_dec_ref(v_fn_1383_);
v___x_1392_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1392_, 0, v_x_1384_);
return v___x_1392_;
}
else
{
lean_object* v_head_1393_; lean_object* v_tail_1394_; lean_object* v_type_1395_; lean_object* v___x_1396_; 
v_head_1393_ = lean_ctor_get(v_x_1385_, 0);
lean_inc(v_head_1393_);
v_tail_1394_ = lean_ctor_get(v_x_1385_, 1);
lean_inc(v_tail_1394_);
lean_dec_ref_known(v_x_1385_, 2);
v_type_1395_ = lean_ctor_get(v_head_1393_, 1);
lean_inc_ref(v_type_1395_);
lean_dec(v_head_1393_);
lean_inc_ref(v_fn_1383_);
v___x_1396_ = l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4(v_type_1395_, v_fn_1383_, v___y_1386_, v___y_1387_, v___y_1388_, v___y_1389_, v___y_1390_);
if (lean_obj_tag(v___x_1396_) == 0)
{
lean_object* v_a_1397_; 
v_a_1397_ = lean_ctor_get(v___x_1396_, 0);
lean_inc(v_a_1397_);
lean_dec_ref_known(v___x_1396_, 1);
v_x_1384_ = v_a_1397_;
v_x_1385_ = v_tail_1394_;
goto _start;
}
else
{
lean_dec(v_tail_1394_);
lean_dec_ref(v_fn_1383_);
return v___x_1396_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5_spec__7___boxed(lean_object* v_fn_1399_, lean_object* v_x_1400_, lean_object* v_x_1401_, lean_object* v___y_1402_, lean_object* v___y_1403_, lean_object* v___y_1404_, lean_object* v___y_1405_, lean_object* v___y_1406_, lean_object* v___y_1407_){
_start:
{
lean_object* v_res_1408_; 
v_res_1408_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5_spec__7(v_fn_1399_, v_x_1400_, v_x_1401_, v___y_1402_, v___y_1403_, v___y_1404_, v___y_1405_, v___y_1406_);
lean_dec(v___y_1406_);
lean_dec_ref(v___y_1405_);
lean_dec(v___y_1404_);
lean_dec_ref(v___y_1403_);
lean_dec(v___y_1402_);
return v_res_1408_;
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5_spec__9(lean_object* v_fn_1409_, lean_object* v_x_1410_, lean_object* v_x_1411_, lean_object* v___y_1412_, lean_object* v___y_1413_, lean_object* v___y_1414_, lean_object* v___y_1415_, lean_object* v___y_1416_){
_start:
{
if (lean_obj_tag(v_x_1411_) == 0)
{
lean_object* v___x_1418_; 
lean_dec_ref(v_fn_1409_);
v___x_1418_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1418_, 0, v_x_1410_);
return v___x_1418_;
}
else
{
lean_object* v_head_1419_; lean_object* v_tail_1420_; lean_object* v_type_1421_; lean_object* v_ctors_1422_; lean_object* v___x_1423_; 
v_head_1419_ = lean_ctor_get(v_x_1411_, 0);
lean_inc(v_head_1419_);
v_tail_1420_ = lean_ctor_get(v_x_1411_, 1);
lean_inc(v_tail_1420_);
lean_dec_ref_known(v_x_1411_, 2);
v_type_1421_ = lean_ctor_get(v_head_1419_, 1);
lean_inc_ref(v_type_1421_);
v_ctors_1422_ = lean_ctor_get(v_head_1419_, 2);
lean_inc(v_ctors_1422_);
lean_dec(v_head_1419_);
lean_inc_ref(v_fn_1409_);
v___x_1423_ = l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4(v_type_1421_, v_fn_1409_, v___y_1412_, v___y_1413_, v___y_1414_, v___y_1415_, v___y_1416_);
if (lean_obj_tag(v___x_1423_) == 0)
{
lean_object* v_a_1424_; lean_object* v___x_1425_; 
v_a_1424_ = lean_ctor_get(v___x_1423_, 0);
lean_inc(v_a_1424_);
lean_dec_ref_known(v___x_1423_, 1);
lean_inc_ref(v_fn_1409_);
v___x_1425_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5_spec__7(v_fn_1409_, v_a_1424_, v_ctors_1422_, v___y_1412_, v___y_1413_, v___y_1414_, v___y_1415_, v___y_1416_);
if (lean_obj_tag(v___x_1425_) == 0)
{
lean_object* v_a_1426_; 
v_a_1426_ = lean_ctor_get(v___x_1425_, 0);
lean_inc(v_a_1426_);
lean_dec_ref_known(v___x_1425_, 1);
v_x_1410_ = v_a_1426_;
v_x_1411_ = v_tail_1420_;
goto _start;
}
else
{
lean_dec(v_tail_1420_);
lean_dec_ref(v_fn_1409_);
return v___x_1425_;
}
}
else
{
lean_dec(v_ctors_1422_);
lean_dec(v_tail_1420_);
lean_dec_ref(v_fn_1409_);
return v___x_1423_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5_spec__9___boxed(lean_object* v_fn_1428_, lean_object* v_x_1429_, lean_object* v_x_1430_, lean_object* v___y_1431_, lean_object* v___y_1432_, lean_object* v___y_1433_, lean_object* v___y_1434_, lean_object* v___y_1435_, lean_object* v___y_1436_){
_start:
{
lean_object* v_res_1437_; 
v_res_1437_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5_spec__9(v_fn_1428_, v_x_1429_, v_x_1430_, v___y_1431_, v___y_1432_, v___y_1433_, v___y_1434_, v___y_1435_);
lean_dec(v___y_1435_);
lean_dec_ref(v___y_1434_);
lean_dec(v___y_1433_);
lean_dec_ref(v___y_1432_);
lean_dec(v___y_1431_);
return v_res_1437_;
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5_spec__8(lean_object* v_fn_1438_, lean_object* v_x_1439_, lean_object* v_x_1440_, lean_object* v___y_1441_, lean_object* v___y_1442_, lean_object* v___y_1443_, lean_object* v___y_1444_, lean_object* v___y_1445_){
_start:
{
if (lean_obj_tag(v_x_1440_) == 0)
{
lean_object* v___x_1447_; 
lean_dec_ref(v_fn_1438_);
v___x_1447_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1447_, 0, v_x_1439_);
return v___x_1447_;
}
else
{
lean_object* v_head_1448_; lean_object* v_toConstantVal_1449_; lean_object* v_tail_1450_; lean_object* v_value_1451_; lean_object* v_type_1452_; lean_object* v___x_1453_; 
v_head_1448_ = lean_ctor_get(v_x_1440_, 0);
lean_inc(v_head_1448_);
v_toConstantVal_1449_ = lean_ctor_get(v_head_1448_, 0);
lean_inc_ref(v_toConstantVal_1449_);
v_tail_1450_ = lean_ctor_get(v_x_1440_, 1);
lean_inc(v_tail_1450_);
lean_dec_ref_known(v_x_1440_, 2);
v_value_1451_ = lean_ctor_get(v_head_1448_, 1);
lean_inc_ref(v_value_1451_);
lean_dec(v_head_1448_);
v_type_1452_ = lean_ctor_get(v_toConstantVal_1449_, 2);
lean_inc_ref(v_type_1452_);
lean_dec_ref(v_toConstantVal_1449_);
lean_inc_ref(v_fn_1438_);
v___x_1453_ = l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4(v_type_1452_, v_fn_1438_, v___y_1441_, v___y_1442_, v___y_1443_, v___y_1444_, v___y_1445_);
if (lean_obj_tag(v___x_1453_) == 0)
{
lean_object* v___x_1454_; 
lean_dec_ref_known(v___x_1453_, 1);
lean_inc_ref(v_fn_1438_);
v___x_1454_ = l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4(v_value_1451_, v_fn_1438_, v___y_1441_, v___y_1442_, v___y_1443_, v___y_1444_, v___y_1445_);
if (lean_obj_tag(v___x_1454_) == 0)
{
lean_object* v_a_1455_; 
v_a_1455_ = lean_ctor_get(v___x_1454_, 0);
lean_inc(v_a_1455_);
lean_dec_ref_known(v___x_1454_, 1);
v_x_1439_ = v_a_1455_;
v_x_1440_ = v_tail_1450_;
goto _start;
}
else
{
lean_dec(v_tail_1450_);
lean_dec_ref(v_fn_1438_);
return v___x_1454_;
}
}
else
{
lean_dec_ref(v_value_1451_);
lean_dec(v_tail_1450_);
lean_dec_ref(v_fn_1438_);
return v___x_1453_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5_spec__8___boxed(lean_object* v_fn_1457_, lean_object* v_x_1458_, lean_object* v_x_1459_, lean_object* v___y_1460_, lean_object* v___y_1461_, lean_object* v___y_1462_, lean_object* v___y_1463_, lean_object* v___y_1464_, lean_object* v___y_1465_){
_start:
{
lean_object* v_res_1466_; 
v_res_1466_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5_spec__8(v_fn_1457_, v_x_1458_, v_x_1459_, v___y_1460_, v___y_1461_, v___y_1462_, v___y_1463_, v___y_1464_);
lean_dec(v___y_1464_);
lean_dec_ref(v___y_1463_);
lean_dec(v___y_1462_);
lean_dec_ref(v___y_1461_);
lean_dec(v___y_1460_);
return v_res_1466_;
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5(lean_object* v_fn_1467_, lean_object* v_d_1468_, lean_object* v_a_1469_, lean_object* v___y_1470_, lean_object* v___y_1471_, lean_object* v___y_1472_, lean_object* v___y_1473_, lean_object* v___y_1474_){
_start:
{
switch(lean_obj_tag(v_d_1468_))
{
case 0:
{
lean_object* v_val_1476_; lean_object* v_toConstantVal_1477_; lean_object* v_type_1478_; lean_object* v___x_1479_; 
v_val_1476_ = lean_ctor_get(v_d_1468_, 0);
lean_inc_ref(v_val_1476_);
lean_dec_ref_known(v_d_1468_, 1);
v_toConstantVal_1477_ = lean_ctor_get(v_val_1476_, 0);
lean_inc_ref(v_toConstantVal_1477_);
lean_dec_ref(v_val_1476_);
v_type_1478_ = lean_ctor_get(v_toConstantVal_1477_, 2);
lean_inc_ref(v_type_1478_);
lean_dec_ref(v_toConstantVal_1477_);
v___x_1479_ = l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4(v_type_1478_, v_fn_1467_, v___y_1470_, v___y_1471_, v___y_1472_, v___y_1473_, v___y_1474_);
return v___x_1479_;
}
case 4:
{
lean_object* v___x_1480_; 
lean_dec_ref(v_fn_1467_);
v___x_1480_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1480_, 0, v_a_1469_);
return v___x_1480_;
}
case 5:
{
lean_object* v_defns_1481_; lean_object* v___x_1482_; 
v_defns_1481_ = lean_ctor_get(v_d_1468_, 0);
lean_inc(v_defns_1481_);
lean_dec_ref_known(v_d_1468_, 1);
v___x_1482_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5_spec__8(v_fn_1467_, v_a_1469_, v_defns_1481_, v___y_1470_, v___y_1471_, v___y_1472_, v___y_1473_, v___y_1474_);
return v___x_1482_;
}
case 6:
{
lean_object* v_types_1483_; lean_object* v___x_1484_; 
v_types_1483_ = lean_ctor_get(v_d_1468_, 2);
lean_inc(v_types_1483_);
lean_dec_ref_known(v_d_1468_, 3);
v___x_1484_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5_spec__9(v_fn_1467_, v_a_1469_, v_types_1483_, v___y_1470_, v___y_1471_, v___y_1472_, v___y_1473_, v___y_1474_);
return v___x_1484_;
}
default: 
{
lean_object* v_val_1485_; lean_object* v_toConstantVal_1486_; lean_object* v_value_1487_; lean_object* v_type_1488_; lean_object* v___x_1489_; 
v_val_1485_ = lean_ctor_get(v_d_1468_, 0);
lean_inc_ref(v_val_1485_);
lean_dec(v_d_1468_);
v_toConstantVal_1486_ = lean_ctor_get(v_val_1485_, 0);
lean_inc_ref(v_toConstantVal_1486_);
v_value_1487_ = lean_ctor_get(v_val_1485_, 1);
lean_inc_ref(v_value_1487_);
lean_dec_ref(v_val_1485_);
v_type_1488_ = lean_ctor_get(v_toConstantVal_1486_, 2);
lean_inc_ref(v_type_1488_);
lean_dec_ref(v_toConstantVal_1486_);
lean_inc_ref(v_fn_1467_);
v___x_1489_ = l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4(v_type_1488_, v_fn_1467_, v___y_1470_, v___y_1471_, v___y_1472_, v___y_1473_, v___y_1474_);
if (lean_obj_tag(v___x_1489_) == 0)
{
lean_object* v___x_1490_; 
lean_dec_ref_known(v___x_1489_, 1);
v___x_1490_ = l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4(v_value_1487_, v_fn_1467_, v___y_1470_, v___y_1471_, v___y_1472_, v___y_1473_, v___y_1474_);
return v___x_1490_;
}
else
{
lean_dec_ref(v_value_1487_);
lean_dec_ref(v_fn_1467_);
return v___x_1489_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5___boxed(lean_object* v_fn_1491_, lean_object* v_d_1492_, lean_object* v_a_1493_, lean_object* v___y_1494_, lean_object* v___y_1495_, lean_object* v___y_1496_, lean_object* v___y_1497_, lean_object* v___y_1498_, lean_object* v___y_1499_){
_start:
{
lean_object* v_res_1500_; 
v_res_1500_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5(v_fn_1491_, v_d_1492_, v_a_1493_, v___y_1494_, v___y_1495_, v___y_1496_, v___y_1497_, v___y_1498_);
lean_dec(v___y_1498_);
lean_dec_ref(v___y_1497_);
lean_dec(v___y_1496_);
lean_dec_ref(v___y_1495_);
lean_dec(v___y_1494_);
return v_res_1500_;
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3(lean_object* v_decl_1501_, lean_object* v_fn_1502_, lean_object* v___y_1503_, lean_object* v___y_1504_, lean_object* v___y_1505_, lean_object* v___y_1506_, lean_object* v___y_1507_){
_start:
{
lean_object* v___x_1509_; lean_object* v___x_1510_; 
v___x_1509_ = lean_box(0);
v___x_1510_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__5(v_fn_1502_, v_decl_1501_, v___x_1509_, v___y_1503_, v___y_1504_, v___y_1505_, v___y_1506_, v___y_1507_);
return v___x_1510_;
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3___boxed(lean_object* v_decl_1511_, lean_object* v_fn_1512_, lean_object* v___y_1513_, lean_object* v___y_1514_, lean_object* v___y_1515_, lean_object* v___y_1516_, lean_object* v___y_1517_, lean_object* v___y_1518_){
_start:
{
lean_object* v_res_1519_; 
v_res_1519_ = l_Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3(v_decl_1511_, v_fn_1512_, v___y_1513_, v___y_1514_, v___y_1515_, v___y_1516_, v___y_1517_);
lean_dec(v___y_1517_);
lean_dec_ref(v___y_1516_);
lean_dec(v___y_1515_);
lean_dec_ref(v___y_1514_);
lean_dec(v___y_1513_);
return v_res_1519_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__2(void){
_start:
{
lean_object* v___x_1523_; lean_object* v___x_1524_; 
v___x_1523_ = lean_obj_once(&l_Lean_snapshotEnvLinterOptions___closed__0, &l_Lean_snapshotEnvLinterOptions___closed__0_once, _init_l_Lean_snapshotEnvLinterOptions___closed__0);
v___x_1524_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1524_, 0, v___x_1523_);
return v___x_1524_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__3(void){
_start:
{
lean_object* v___x_1525_; lean_object* v___x_1526_; lean_object* v___x_1527_; lean_object* v___x_1528_; 
v___x_1525_ = lean_box(1);
v___x_1526_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__3);
v___x_1527_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__2, &l_Lean_warnIfUsesSorry___closed__2_once, _init_l_Lean_warnIfUsesSorry___closed__2);
v___x_1528_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1528_, 0, v___x_1527_);
lean_ctor_set(v___x_1528_, 1, v___x_1526_);
lean_ctor_set(v___x_1528_, 2, v___x_1525_);
return v___x_1528_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__4(void){
_start:
{
lean_object* v___x_1529_; lean_object* v___x_1530_; lean_object* v___x_1531_; 
v___x_1529_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__2, &l_Lean_warnIfUsesSorry___closed__2_once, _init_l_Lean_warnIfUsesSorry___closed__2);
v___x_1530_ = lean_unsigned_to_nat(0u);
v___x_1531_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_1531_, 0, v___x_1530_);
lean_ctor_set(v___x_1531_, 1, v___x_1530_);
lean_ctor_set(v___x_1531_, 2, v___x_1530_);
lean_ctor_set(v___x_1531_, 3, v___x_1530_);
lean_ctor_set(v___x_1531_, 4, v___x_1529_);
lean_ctor_set(v___x_1531_, 5, v___x_1529_);
lean_ctor_set(v___x_1531_, 6, v___x_1529_);
lean_ctor_set(v___x_1531_, 7, v___x_1529_);
lean_ctor_set(v___x_1531_, 8, v___x_1529_);
lean_ctor_set(v___x_1531_, 9, v___x_1529_);
lean_ctor_set(v___x_1531_, 10, v___x_1529_);
return v___x_1531_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__5(void){
_start:
{
lean_object* v___x_1532_; 
v___x_1532_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1_spec__1___redArg();
return v___x_1532_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__6(void){
_start:
{
lean_object* v___x_1533_; lean_object* v___x_1534_; 
v___x_1533_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__2, &l_Lean_warnIfUsesSorry___closed__2_once, _init_l_Lean_warnIfUsesSorry___closed__2);
v___x_1534_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1534_, 0, v___x_1533_);
lean_ctor_set(v___x_1534_, 1, v___x_1533_);
return v___x_1534_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__7(void){
_start:
{
lean_object* v___x_1535_; lean_object* v___x_1536_; lean_object* v___x_1537_; 
v___x_1535_ = lean_unsigned_to_nat(0u);
v___x_1536_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__2, &l_Lean_warnIfUsesSorry___closed__2_once, _init_l_Lean_warnIfUsesSorry___closed__2);
v___x_1537_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1537_, 0, v___x_1536_);
lean_ctor_set(v___x_1537_, 1, v___x_1536_);
lean_ctor_set(v___x_1537_, 2, v___x_1535_);
return v___x_1537_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__8(void){
_start:
{
lean_object* v___x_1538_; lean_object* v___x_1539_; 
v___x_1538_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___closed__0);
v___x_1539_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1539_, 0, v___x_1538_);
lean_ctor_set(v___x_1539_, 1, v___x_1538_);
return v___x_1539_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__9(void){
_start:
{
lean_object* v___x_1540_; lean_object* v___x_1541_; lean_object* v___x_1542_; lean_object* v___x_1543_; lean_object* v___x_1544_; lean_object* v___x_1545_; lean_object* v___x_1546_; 
v___x_1540_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_warnIfUsesSorry_spec__2___closed__0);
v___x_1541_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__8, &l_Lean_warnIfUsesSorry___closed__8_once, _init_l_Lean_warnIfUsesSorry___closed__8);
v___x_1542_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__7, &l_Lean_warnIfUsesSorry___closed__7_once, _init_l_Lean_warnIfUsesSorry___closed__7);
v___x_1543_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__6, &l_Lean_warnIfUsesSorry___closed__6_once, _init_l_Lean_warnIfUsesSorry___closed__6);
v___x_1544_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__2, &l_Lean_warnIfUsesSorry___closed__2_once, _init_l_Lean_warnIfUsesSorry___closed__2);
v___x_1545_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__5, &l_Lean_warnIfUsesSorry___closed__5_once, _init_l_Lean_warnIfUsesSorry___closed__5);
v___x_1546_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_1546_, 0, v___x_1545_);
lean_ctor_set(v___x_1546_, 1, v___x_1544_);
lean_ctor_set(v___x_1546_, 2, v___x_1543_);
lean_ctor_set(v___x_1546_, 3, v___x_1544_);
lean_ctor_set(v___x_1546_, 4, v___x_1544_);
lean_ctor_set(v___x_1546_, 5, v___x_1544_);
lean_ctor_set(v___x_1546_, 6, v___x_1542_);
lean_ctor_set(v___x_1546_, 7, v___x_1541_);
lean_ctor_set(v___x_1546_, 8, v___x_1540_);
return v___x_1546_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__10(void){
_start:
{
lean_object* v___x_1547_; lean_object* v___x_1548_; 
v___x_1547_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__2, &l_Lean_warnIfUsesSorry___closed__2_once, _init_l_Lean_warnIfUsesSorry___closed__2);
v___x_1548_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1548_, 0, v___x_1547_);
lean_ctor_set(v___x_1548_, 1, v___x_1547_);
lean_ctor_set(v___x_1548_, 2, v___x_1547_);
lean_ctor_set(v___x_1548_, 3, v___x_1547_);
lean_ctor_set(v___x_1548_, 4, v___x_1547_);
return v___x_1548_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__11(void){
_start:
{
lean_object* v___x_1549_; lean_object* v___x_1550_; lean_object* v___x_1551_; lean_object* v___x_1552_; lean_object* v___x_1553_; lean_object* v___x_1554_; 
v___x_1549_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__10, &l_Lean_warnIfUsesSorry___closed__10_once, _init_l_Lean_warnIfUsesSorry___closed__10);
v___x_1550_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15___closed__3);
v___x_1551_ = lean_box(1);
v___x_1552_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__9, &l_Lean_warnIfUsesSorry___closed__9_once, _init_l_Lean_warnIfUsesSorry___closed__9);
v___x_1553_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__4, &l_Lean_warnIfUsesSorry___closed__4_once, _init_l_Lean_warnIfUsesSorry___closed__4);
v___x_1554_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1554_, 0, v___x_1553_);
lean_ctor_set(v___x_1554_, 1, v___x_1552_);
lean_ctor_set(v___x_1554_, 2, v___x_1551_);
lean_ctor_set(v___x_1554_, 3, v___x_1550_);
lean_ctor_set(v___x_1554_, 4, v___x_1549_);
return v___x_1554_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__15(void){
_start:
{
lean_object* v___x_1559_; lean_object* v___x_1560_; 
v___x_1559_ = ((lean_object*)(l_Lean_warnIfUsesSorry___closed__14));
v___x_1560_ = l_Lean_stringToMessageData(v___x_1559_);
return v___x_1560_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__17(void){
_start:
{
lean_object* v___x_1562_; lean_object* v___x_1563_; 
v___x_1562_ = ((lean_object*)(l_Lean_warnIfUsesSorry___closed__16));
v___x_1563_ = l_Lean_stringToMessageData(v___x_1562_);
return v___x_1563_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__19(void){
_start:
{
lean_object* v___x_1565_; lean_object* v___x_1566_; 
v___x_1565_ = ((lean_object*)(l_Lean_warnIfUsesSorry___closed__18));
v___x_1566_ = l_Lean_stringToMessageData(v___x_1565_);
return v___x_1566_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__20(void){
_start:
{
lean_object* v___x_1567_; lean_object* v___x_1568_; lean_object* v___x_1569_; 
v___x_1567_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__19, &l_Lean_warnIfUsesSorry___closed__19_once, _init_l_Lean_warnIfUsesSorry___closed__19);
v___x_1568_ = ((lean_object*)(l_Lean_warnIfUsesSorry___closed__13));
v___x_1569_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1569_, 0, v___x_1568_);
lean_ctor_set(v___x_1569_, 1, v___x_1567_);
return v___x_1569_;
}
}
LEAN_EXPORT lean_object* l_Lean_warnIfUsesSorry(lean_object* v_decl_1573_, lean_object* v_a_1574_, lean_object* v_a_1575_){
_start:
{
lean_object* v___x_1577_; lean_object* v___x_1578_; uint8_t v___x_1579_; 
v___x_1577_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_1574_);
v___x_1578_ = l_Lean_warn_sorry;
v___x_1579_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v___x_1577_, v___x_1578_);
lean_dec_ref(v___x_1577_);
if (v___x_1579_ == 0)
{
lean_object* v___x_1580_; lean_object* v___x_1581_; 
lean_dec(v_decl_1573_);
v___x_1580_ = lean_box(0);
v___x_1581_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1581_, 0, v___x_1580_);
return v___x_1581_;
}
else
{
lean_object* v___f_1582_; lean_object* v___x_1583_; lean_object* v___x_1584_; lean_object* v_messages_1588_; uint8_t v___x_1589_; 
v___f_1582_ = ((lean_object*)(l_Lean_warnIfUsesSorry___closed__0));
v___x_1583_ = lean_box(1);
v___x_1584_ = lean_st_ref_get(v_a_1575_);
v_messages_1588_ = lean_ctor_get(v___x_1584_, 7);
lean_inc_ref(v_messages_1588_);
lean_dec(v___x_1584_);
v___x_1589_ = l_Lean_MessageLog_hasErrors(v_messages_1588_);
lean_dec_ref(v_messages_1588_);
if (v___x_1589_ == 0)
{
uint8_t v___x_1590_; 
v___x_1590_ = l_Lean_Declaration_hasSorry(v_decl_1573_);
if (v___x_1590_ == 0)
{
lean_dec(v_decl_1573_);
goto v___jp_1585_;
}
else
{
lean_object* v___x_1591_; lean_object* v___x_1592_; uint8_t v___x_1593_; uint8_t v___x_1594_; uint8_t v___x_1595_; lean_object* v___x_1596_; uint64_t v___x_1597_; lean_object* v___x_1598_; lean_object* v___x_1599_; lean_object* v___x_1600_; lean_object* v___x_1601_; lean_object* v___x_1602_; lean_object* v___x_1603_; lean_object* v___x_1604_; lean_object* v___x_1605_; 
v___x_1591_ = lean_unsigned_to_nat(0u);
v___x_1592_ = ((lean_object*)(l_Lean_warnIfUsesSorry___closed__1));
v___x_1593_ = 1;
v___x_1594_ = 0;
v___x_1595_ = 2;
v___x_1596_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v___x_1596_, 0, v___x_1589_);
lean_ctor_set_uint8(v___x_1596_, 1, v___x_1589_);
lean_ctor_set_uint8(v___x_1596_, 2, v___x_1589_);
lean_ctor_set_uint8(v___x_1596_, 3, v___x_1589_);
lean_ctor_set_uint8(v___x_1596_, 4, v___x_1589_);
lean_ctor_set_uint8(v___x_1596_, 5, v___x_1590_);
lean_ctor_set_uint8(v___x_1596_, 6, v___x_1590_);
lean_ctor_set_uint8(v___x_1596_, 7, v___x_1589_);
lean_ctor_set_uint8(v___x_1596_, 8, v___x_1590_);
lean_ctor_set_uint8(v___x_1596_, 9, v___x_1593_);
lean_ctor_set_uint8(v___x_1596_, 10, v___x_1594_);
lean_ctor_set_uint8(v___x_1596_, 11, v___x_1590_);
lean_ctor_set_uint8(v___x_1596_, 12, v___x_1590_);
lean_ctor_set_uint8(v___x_1596_, 13, v___x_1590_);
lean_ctor_set_uint8(v___x_1596_, 14, v___x_1595_);
lean_ctor_set_uint8(v___x_1596_, 15, v___x_1590_);
lean_ctor_set_uint8(v___x_1596_, 16, v___x_1590_);
lean_ctor_set_uint8(v___x_1596_, 17, v___x_1590_);
lean_ctor_set_uint8(v___x_1596_, 18, v___x_1590_);
lean_ctor_set_uint8(v___x_1596_, 19, v___x_1589_);
lean_ctor_set_uint8(v___x_1596_, 20, v___x_1590_);
v___x_1597_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_1596_);
v___x_1598_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_1598_, 0, v___x_1596_);
lean_ctor_set_uint64(v___x_1598_, sizeof(void*)*1, v___x_1597_);
v___x_1599_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__3, &l_Lean_warnIfUsesSorry___closed__3_once, _init_l_Lean_warnIfUsesSorry___closed__3);
v___x_1600_ = lean_box(0);
v___x_1601_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_1601_, 0, v___x_1598_);
lean_ctor_set(v___x_1601_, 1, v___x_1583_);
lean_ctor_set(v___x_1601_, 2, v___x_1599_);
lean_ctor_set(v___x_1601_, 3, v___x_1592_);
lean_ctor_set(v___x_1601_, 4, v___x_1600_);
lean_ctor_set(v___x_1601_, 5, v___x_1591_);
lean_ctor_set(v___x_1601_, 6, v___x_1600_);
lean_ctor_set_uint8(v___x_1601_, sizeof(void*)*7, v___x_1589_);
lean_ctor_set_uint8(v___x_1601_, sizeof(void*)*7 + 1, v___x_1589_);
lean_ctor_set_uint8(v___x_1601_, sizeof(void*)*7 + 2, v___x_1589_);
lean_ctor_set_uint8(v___x_1601_, sizeof(void*)*7 + 3, v___x_1579_);
v___x_1602_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__11, &l_Lean_warnIfUsesSorry___closed__11_once, _init_l_Lean_warnIfUsesSorry___closed__11);
v___x_1603_ = lean_st_mk_ref(v___x_1602_);
v___x_1604_ = lean_st_mk_ref(v___x_1592_);
v___x_1605_ = l_Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3(v_decl_1573_, v___f_1582_, v___x_1604_, v___x_1601_, v___x_1603_, v_a_1574_, v_a_1575_);
lean_dec_ref_known(v___x_1601_, 7);
if (lean_obj_tag(v___x_1605_) == 0)
{
lean_object* v___x_1606_; lean_object* v___x_1607_; lean_object* v_val_1609_; lean_object* v___x_1631_; size_t v_sz_1632_; size_t v___x_1633_; lean_object* v___x_1634_; lean_object* v_fst_1635_; 
lean_dec_ref_known(v___x_1605_, 1);
v___x_1606_ = lean_st_ref_get(v___x_1604_);
lean_dec(v___x_1604_);
v___x_1607_ = lean_st_ref_get(v___x_1603_);
lean_dec(v___x_1603_);
lean_dec(v___x_1607_);
v___x_1631_ = ((lean_object*)(l_Lean_warnIfUsesSorry___closed__21));
v_sz_1632_ = lean_array_size(v___x_1606_);
v___x_1633_ = ((size_t)0ULL);
v___x_1634_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_warnIfUsesSorry_spec__5(v___x_1606_, v_sz_1632_, v___x_1633_, v___x_1631_);
v_fst_1635_ = lean_ctor_get(v___x_1634_, 0);
lean_inc(v_fst_1635_);
lean_dec_ref(v___x_1634_);
if (lean_obj_tag(v_fst_1635_) == 0)
{
goto v___jp_1625_;
}
else
{
lean_object* v_val_1636_; 
v_val_1636_ = lean_ctor_get(v_fst_1635_, 0);
lean_inc(v_val_1636_);
lean_dec_ref_known(v_fst_1635_, 1);
if (lean_obj_tag(v_val_1636_) == 0)
{
goto v___jp_1625_;
}
else
{
lean_object* v_val_1637_; 
lean_dec(v___x_1606_);
v_val_1637_ = lean_ctor_get(v_val_1636_, 0);
lean_inc(v_val_1637_);
lean_dec_ref_known(v_val_1636_, 1);
v_val_1609_ = v_val_1637_;
goto v___jp_1608_;
}
}
v___jp_1608_:
{
lean_object* v_snd_1610_; lean_object* v___x_1612_; uint8_t v_isShared_1613_; uint8_t v_isSharedCheck_1623_; 
v_snd_1610_ = lean_ctor_get(v_val_1609_, 1);
v_isSharedCheck_1623_ = !lean_is_exclusive(v_val_1609_);
if (v_isSharedCheck_1623_ == 0)
{
lean_object* v_unused_1624_; 
v_unused_1624_ = lean_ctor_get(v_val_1609_, 0);
lean_dec(v_unused_1624_);
v___x_1612_ = v_val_1609_;
v_isShared_1613_ = v_isSharedCheck_1623_;
goto v_resetjp_1611_;
}
else
{
lean_inc(v_snd_1610_);
lean_dec(v_val_1609_);
v___x_1612_ = lean_box(0);
v_isShared_1613_ = v_isSharedCheck_1623_;
goto v_resetjp_1611_;
}
v_resetjp_1611_:
{
lean_object* v___x_1614_; lean_object* v___x_1615_; lean_object* v___x_1617_; 
v___x_1614_ = ((lean_object*)(l_Lean_warnIfUsesSorry___closed__13));
v___x_1615_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__15, &l_Lean_warnIfUsesSorry___closed__15_once, _init_l_Lean_warnIfUsesSorry___closed__15);
if (v_isShared_1613_ == 0)
{
lean_ctor_set_tag(v___x_1612_, 7);
lean_ctor_set(v___x_1612_, 0, v___x_1615_);
v___x_1617_ = v___x_1612_;
goto v_reusejp_1616_;
}
else
{
lean_object* v_reuseFailAlloc_1622_; 
v_reuseFailAlloc_1622_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1622_, 0, v___x_1615_);
lean_ctor_set(v_reuseFailAlloc_1622_, 1, v_snd_1610_);
v___x_1617_ = v_reuseFailAlloc_1622_;
goto v_reusejp_1616_;
}
v_reusejp_1616_:
{
lean_object* v___x_1618_; lean_object* v___x_1619_; lean_object* v___x_1620_; lean_object* v___x_1621_; 
v___x_1618_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__17, &l_Lean_warnIfUsesSorry___closed__17_once, _init_l_Lean_warnIfUsesSorry___closed__17);
v___x_1619_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1619_, 0, v___x_1617_);
lean_ctor_set(v___x_1619_, 1, v___x_1618_);
v___x_1620_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1620_, 0, v___x_1614_);
lean_ctor_set(v___x_1620_, 1, v___x_1619_);
v___x_1621_ = l_Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4(v___x_1620_, v_a_1574_, v_a_1575_);
return v___x_1621_;
}
}
}
v___jp_1625_:
{
lean_object* v___x_1626_; uint8_t v___x_1627_; 
v___x_1626_ = lean_array_get_size(v___x_1606_);
v___x_1627_ = lean_nat_dec_lt(v___x_1591_, v___x_1626_);
if (v___x_1627_ == 0)
{
lean_object* v___x_1628_; lean_object* v___x_1629_; 
lean_dec(v___x_1606_);
v___x_1628_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__20, &l_Lean_warnIfUsesSorry___closed__20_once, _init_l_Lean_warnIfUsesSorry___closed__20);
v___x_1629_ = l_Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4(v___x_1628_, v_a_1574_, v_a_1575_);
return v___x_1629_;
}
else
{
lean_object* v___x_1630_; 
v___x_1630_ = lean_array_fget(v___x_1606_, v___x_1591_);
lean_dec(v___x_1606_);
v_val_1609_ = v___x_1630_;
goto v___jp_1608_;
}
}
}
else
{
lean_dec(v___x_1604_);
lean_dec(v___x_1603_);
return v___x_1605_;
}
}
}
else
{
lean_dec(v_decl_1573_);
goto v___jp_1585_;
}
v___jp_1585_:
{
lean_object* v___x_1586_; lean_object* v___x_1587_; 
v___x_1586_ = lean_box(0);
v___x_1587_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1587_, 0, v___x_1586_);
return v___x_1587_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_warnIfUsesSorry___boxed(lean_object* v_decl_1638_, lean_object* v_a_1639_, lean_object* v_a_1640_, lean_object* v_a_1641_){
_start:
{
lean_object* v_res_1642_; 
v_res_1642_ = l_Lean_warnIfUsesSorry(v_decl_1638_, v_a_1639_, v_a_1640_);
lean_dec(v_a_1640_);
lean_dec_ref(v_a_1639_);
return v_res_1642_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1_spec__1(lean_object* v_00_u03b2_1643_){
_start:
{
lean_object* v___x_1644_; 
v___x_1644_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__5, &l_Lean_warnIfUsesSorry___closed__5_once, _init_l_Lean_warnIfUsesSorry___closed__5);
return v___x_1644_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1___redArg(){
_start:
{
lean_object* v___x_1646_; 
v___x_1646_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__5, &l_Lean_warnIfUsesSorry___closed__5_once, _init_l_Lean_warnIfUsesSorry___closed__5);
return v___x_1646_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1___redArg___boxed(lean_object* v___dummy_1647_){
_start:
{
lean_object* v_res_1648_; 
v_res_1648_ = l_Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1___redArg();
return v_res_1648_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1(lean_object* v_00_u03b2_1649_){
_start:
{
lean_object* v___x_1650_; 
v___x_1650_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__5, &l_Lean_warnIfUsesSorry___closed__5_once, _init_l_Lean_warnIfUsesSorry___closed__5);
return v___x_1650_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11(lean_object* v_00_u03b2_1651_, lean_object* v_m_1652_, lean_object* v_a_1653_){
_start:
{
lean_object* v___x_1654_; 
v___x_1654_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11___redArg(v_m_1652_, v_a_1653_);
return v___x_1654_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11___boxed(lean_object* v_00_u03b2_1655_, lean_object* v_m_1656_, lean_object* v_a_1657_){
_start:
{
lean_object* v_res_1658_; 
v_res_1658_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11(v_00_u03b2_1655_, v_m_1656_, v_a_1657_);
lean_dec_ref(v_a_1657_);
lean_dec_ref(v_m_1656_);
return v_res_1658_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12(lean_object* v_00_u03b2_1659_, lean_object* v_m_1660_, lean_object* v_a_1661_, lean_object* v_b_1662_){
_start:
{
lean_object* v___x_1663_; 
v___x_1663_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12___redArg(v_m_1660_, v_a_1661_, v_b_1662_);
return v___x_1663_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11_spec__17(lean_object* v_00_u03b2_1664_, lean_object* v_a_1665_, lean_object* v_x_1666_){
_start:
{
lean_object* v___x_1667_; 
v___x_1667_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11_spec__17___redArg(v_a_1665_, v_x_1666_);
return v___x_1667_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11_spec__17___boxed(lean_object* v_00_u03b2_1668_, lean_object* v_a_1669_, lean_object* v_x_1670_){
_start:
{
lean_object* v_res_1671_; 
v_res_1671_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__11_spec__17(v_00_u03b2_1668_, v_a_1669_, v_x_1670_);
lean_dec(v_x_1670_);
lean_dec_ref(v_a_1669_);
return v_res_1671_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__19(lean_object* v_00_u03b2_1672_, lean_object* v_a_1673_, lean_object* v_x_1674_){
_start:
{
uint8_t v___x_1675_; 
v___x_1675_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__19___redArg(v_a_1673_, v_x_1674_);
return v___x_1675_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__19___boxed(lean_object* v_00_u03b2_1676_, lean_object* v_a_1677_, lean_object* v_x_1678_){
_start:
{
uint8_t v_res_1679_; lean_object* v_r_1680_; 
v_res_1679_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__19(v_00_u03b2_1676_, v_a_1677_, v_x_1678_);
lean_dec(v_x_1678_);
lean_dec_ref(v_a_1677_);
v_r_1680_ = lean_box(v_res_1679_);
return v_r_1680_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__20(lean_object* v_00_u03b2_1681_, lean_object* v_data_1682_){
_start:
{
lean_object* v___x_1683_; 
v___x_1683_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__20___redArg(v_data_1682_);
return v___x_1683_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__21(lean_object* v_00_u03b2_1684_, lean_object* v_a_1685_, lean_object* v_b_1686_, lean_object* v_x_1687_){
_start:
{
lean_object* v___x_1688_; 
v___x_1688_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__21___redArg(v_a_1685_, v_b_1686_, v_x_1687_);
return v___x_1688_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23_spec__25(lean_object* v_00_u03b1_1689_, lean_object* v_name_1690_, uint8_t v_bi_1691_, lean_object* v_type_1692_, lean_object* v_k_1693_, uint8_t v_kind_1694_, lean_object* v___y_1695_, lean_object* v___y_1696_, lean_object* v___y_1697_, lean_object* v___y_1698_, lean_object* v___y_1699_, lean_object* v___y_1700_){
_start:
{
lean_object* v___x_1702_; 
v___x_1702_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23_spec__25___redArg(v_name_1690_, v_bi_1691_, v_type_1692_, v_k_1693_, v_kind_1694_, v___y_1695_, v___y_1696_, v___y_1697_, v___y_1698_, v___y_1699_, v___y_1700_);
return v___x_1702_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23_spec__25___boxed(lean_object* v_00_u03b1_1703_, lean_object* v_name_1704_, lean_object* v_bi_1705_, lean_object* v_type_1706_, lean_object* v_k_1707_, lean_object* v_kind_1708_, lean_object* v___y_1709_, lean_object* v___y_1710_, lean_object* v___y_1711_, lean_object* v___y_1712_, lean_object* v___y_1713_, lean_object* v___y_1714_, lean_object* v___y_1715_){
_start:
{
uint8_t v_bi_boxed_1716_; uint8_t v_kind_boxed_1717_; lean_object* v_res_1718_; 
v_bi_boxed_1716_ = lean_unbox(v_bi_1705_);
v_kind_boxed_1717_ = lean_unbox(v_kind_1708_);
v_res_1718_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__13_spec__23_spec__25(v_00_u03b1_1703_, v_name_1704_, v_bi_boxed_1716_, v_type_1706_, v_k_1707_, v_kind_boxed_1717_, v___y_1709_, v___y_1710_, v___y_1711_, v___y_1712_, v___y_1713_, v___y_1714_);
lean_dec(v___y_1714_);
lean_dec_ref(v___y_1713_);
lean_dec(v___y_1712_);
lean_dec_ref(v___y_1711_);
lean_dec(v___y_1710_);
lean_dec(v___y_1709_);
return v_res_1718_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27_spec__30(lean_object* v_00_u03b1_1719_, lean_object* v_name_1720_, lean_object* v_type_1721_, lean_object* v_val_1722_, lean_object* v_k_1723_, uint8_t v_nondep_1724_, uint8_t v_kind_1725_, lean_object* v___y_1726_, lean_object* v___y_1727_, lean_object* v___y_1728_, lean_object* v___y_1729_, lean_object* v___y_1730_, lean_object* v___y_1731_){
_start:
{
lean_object* v___x_1733_; 
v___x_1733_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27_spec__30___redArg(v_name_1720_, v_type_1721_, v_val_1722_, v_k_1723_, v_nondep_1724_, v_kind_1725_, v___y_1726_, v___y_1727_, v___y_1728_, v___y_1729_, v___y_1730_, v___y_1731_);
return v___x_1733_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27_spec__30___boxed(lean_object* v_00_u03b1_1734_, lean_object* v_name_1735_, lean_object* v_type_1736_, lean_object* v_val_1737_, lean_object* v_k_1738_, lean_object* v_nondep_1739_, lean_object* v_kind_1740_, lean_object* v___y_1741_, lean_object* v___y_1742_, lean_object* v___y_1743_, lean_object* v___y_1744_, lean_object* v___y_1745_, lean_object* v___y_1746_, lean_object* v___y_1747_){
_start:
{
uint8_t v_nondep_boxed_1748_; uint8_t v_kind_boxed_1749_; lean_object* v_res_1750_; 
v_nondep_boxed_1748_ = lean_unbox(v_nondep_1739_);
v_kind_boxed_1749_ = lean_unbox(v_kind_1740_);
v_res_1750_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__15_spec__27_spec__30(v_00_u03b1_1734_, v_name_1735_, v_type_1736_, v_val_1737_, v_k_1738_, v_nondep_boxed_1748_, v_kind_boxed_1749_, v___y_1741_, v___y_1742_, v___y_1743_, v___y_1744_, v___y_1745_, v___y_1746_);
lean_dec(v___y_1746_);
lean_dec_ref(v___y_1745_);
lean_dec(v___y_1744_);
lean_dec_ref(v___y_1743_);
lean_dec(v___y_1742_);
lean_dec(v___y_1741_);
return v_res_1750_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__20_spec__21(lean_object* v_00_u03b2_1751_, lean_object* v_i_1752_, lean_object* v_source_1753_, lean_object* v_target_1754_){
_start:
{
lean_object* v___x_1755_; 
v___x_1755_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__20_spec__21___redArg(v_i_1752_, v_source_1753_, v_target_1754_);
return v___x_1755_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__20_spec__21_spec__25(lean_object* v_00_u03b2_1756_, lean_object* v_x_1757_, lean_object* v_x_1758_){
_start:
{
lean_object* v___x_1759_; 
v___x_1759_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__3_spec__4_spec__5_spec__8_spec__12_spec__20_spec__21_spec__25___redArg(v_x_1757_, v_x_1758_);
return v___x_1759_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_2905870216____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_1773_; lean_object* v___x_1774_; lean_object* v___x_1775_; lean_object* v___x_1776_; 
v___x_1773_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_initFn___closed__1_00___x40_Lean_AddDecl_2905870216____hygCtx___hyg_4_));
v___x_1774_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_initFn___closed__3_00___x40_Lean_AddDecl_2905870216____hygCtx___hyg_4_));
v___x_1775_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_initFn___closed__4_00___x40_Lean_AddDecl_2905870216____hygCtx___hyg_4_));
v___x_1776_ = l_Lean_Option_register___at___00__private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4__spec__0(v___x_1773_, v___x_1774_, v___x_1775_);
return v___x_1776_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_2905870216____hygCtx___hyg_4____boxed(lean_object* v_a_1777_){
_start:
{
lean_object* v_res_1778_; 
v_res_1778_ = l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_2905870216____hygCtx___hyg_4_();
return v_res_1778_;
}
}
LEAN_EXPORT lean_object* l_Lean_nativeComputationAxiomPrefix_x3f(lean_object* v_n_1781_){
_start:
{
lean_object* v___x_1782_; 
v___x_1782_ = l_Lean_Name_eraseMacroScopes(v_n_1781_);
if (lean_obj_tag(v___x_1782_) == 1)
{
lean_object* v_pre_1783_; 
v_pre_1783_ = lean_ctor_get(v___x_1782_, 0);
if (lean_obj_tag(v_pre_1783_) == 1)
{
lean_object* v_pre_1784_; 
v_pre_1784_ = lean_ctor_get(v_pre_1783_, 0);
lean_inc(v_pre_1784_);
if (lean_obj_tag(v_pre_1784_) == 1)
{
lean_object* v_str_1785_; lean_object* v_pre_1786_; lean_object* v_str_1787_; lean_object* v___x_1788_; uint8_t v___x_1789_; 
v_str_1785_ = lean_ctor_get(v___x_1782_, 1);
lean_inc_ref(v_str_1785_);
lean_dec_ref_known(v___x_1782_, 2);
v_pre_1786_ = lean_ctor_get(v_pre_1784_, 0);
lean_inc(v_pre_1786_);
v_str_1787_ = lean_ctor_get(v_pre_1784_, 1);
lean_inc_ref(v_str_1787_);
lean_dec_ref_known(v_pre_1784_, 2);
v___x_1788_ = ((lean_object*)(l_Lean_nativeComputationAxiomPrefix_x3f___closed__0));
v___x_1789_ = lean_string_dec_eq(v_str_1787_, v___x_1788_);
lean_dec_ref(v_str_1787_);
if (v___x_1789_ == 0)
{
lean_object* v___x_1790_; 
lean_dec(v_pre_1786_);
lean_dec_ref(v_str_1785_);
v___x_1790_ = lean_box(0);
return v___x_1790_;
}
else
{
lean_object* v___x_1791_; lean_object* v___x_1792_; uint8_t v___x_1793_; 
v___x_1791_ = lean_string_utf8_byte_size(v_str_1785_);
v___x_1792_ = lean_unsigned_to_nat(2u);
v___x_1793_ = lean_nat_dec_le(v___x_1792_, v___x_1791_);
if (v___x_1793_ == 0)
{
lean_object* v___x_1794_; 
lean_dec(v_pre_1786_);
lean_dec_ref(v_str_1785_);
v___x_1794_ = lean_box(0);
return v___x_1794_;
}
else
{
lean_object* v___x_1795_; lean_object* v___x_1796_; uint8_t v___x_1797_; 
v___x_1795_ = ((lean_object*)(l_Lean_nativeComputationAxiomPrefix_x3f___closed__1));
v___x_1796_ = lean_unsigned_to_nat(0u);
v___x_1797_ = lean_string_memcmp(v_str_1785_, v___x_1795_, v___x_1796_, v___x_1796_, v___x_1792_);
lean_dec_ref(v_str_1785_);
if (v___x_1797_ == 0)
{
lean_object* v___x_1798_; 
lean_dec(v_pre_1786_);
v___x_1798_ = lean_box(0);
return v___x_1798_;
}
else
{
lean_object* v___x_1799_; 
v___x_1799_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1799_, 0, v_pre_1786_);
return v___x_1799_;
}
}
}
}
else
{
lean_object* v___x_1800_; 
lean_dec(v_pre_1784_);
lean_dec_ref_known(v___x_1782_, 2);
v___x_1800_ = lean_box(0);
return v___x_1800_;
}
}
else
{
lean_object* v___x_1801_; 
lean_dec_ref_known(v___x_1782_, 2);
v___x_1801_ = lean_box(0);
return v___x_1801_;
}
}
else
{
lean_object* v___x_1802_; 
lean_dec(v___x_1782_);
v___x_1802_ = lean_box(0);
return v___x_1802_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_nativeComputationAxiomPrefix_x3f___boxed(lean_object* v_n_1803_){
_start:
{
lean_object* v_res_1804_; 
v_res_1804_ = l_Lean_nativeComputationAxiomPrefix_x3f(v_n_1803_);
lean_dec(v_n_1803_);
return v_res_1804_;
}
}
LEAN_EXPORT uint8_t l_Lean_isNativeComputationAxiomName(lean_object* v_n_1805_){
_start:
{
lean_object* v___x_1806_; 
v___x_1806_ = l_Lean_nativeComputationAxiomPrefix_x3f(v_n_1805_);
if (lean_obj_tag(v___x_1806_) == 0)
{
uint8_t v___x_1807_; 
v___x_1807_ = 0;
return v___x_1807_;
}
else
{
uint8_t v___x_1808_; 
lean_dec_ref_known(v___x_1806_, 1);
v___x_1808_ = 1;
return v___x_1808_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isNativeComputationAxiomName___boxed(lean_object* v_n_1809_){
_start:
{
uint8_t v_res_1810_; lean_object* v_r_1811_; 
v_res_1810_ = l_Lean_isNativeComputationAxiomName(v_n_1809_);
lean_dec(v_n_1809_);
v_r_1811_ = lean_box(v_res_1810_);
return v_r_1811_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_initFn___lam__0_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2_(lean_object* v___x_1812_){
_start:
{
lean_object* v___x_1814_; 
v___x_1814_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1814_, 0, v___x_1812_);
return v___x_1814_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_initFn___lam__0_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2____boxed(lean_object* v___x_1815_, lean_object* v___y_1816_){
_start:
{
lean_object* v_res_1817_; 
v_res_1817_ = l___private_Lean_AddDecl_0__Lean_initFn___lam__0_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2_(v___x_1815_);
return v_res_1817_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_1825_; lean_object* v___x_1826_; lean_object* v___x_1827_; lean_object* v___x_1828_; uint8_t v___x_1829_; uint8_t v___x_1830_; lean_object* v___x_1831_; 
v___f_1825_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_initFn___closed__0_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2_));
v___x_1826_ = lean_box(0);
v___x_1827_ = lean_box(1);
v___x_1828_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_initFn___closed__2_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2_));
v___x_1829_ = 0;
v___x_1830_ = 1;
v___x_1831_ = l_Lean_registerEnvExtension___redArg(v___f_1825_, v___x_1826_, v___x_1827_, v___x_1828_, v___x_1829_, v___x_1830_);
return v___x_1831_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2____boxed(lean_object* v_a_1832_){
_start:
{
lean_object* v_res_1833_; 
v_res_1833_ = l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2_();
return v_res_1833_;
}
}
LEAN_EXPORT lean_object* l_Lean_addNativeComputationRef___lam__0(lean_object* v_axName_1834_, lean_object* v_ref_1835_, lean_object* v_x_1836_){
_start:
{
lean_object* v___x_1837_; 
v___x_1837_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_axName_1834_, v_ref_1835_, v_x_1836_);
return v___x_1837_;
}
}
LEAN_EXPORT lean_object* l_Lean_addNativeComputationRef(lean_object* v_env_1838_, lean_object* v_axName_1839_, lean_object* v_ref_1840_){
_start:
{
lean_object* v___x_1841_; lean_object* v_asyncMode_1842_; uint8_t v_logWrites_1843_; lean_object* v___f_1844_; lean_object* v___x_1845_; uint8_t v___x_1846_; 
v___x_1841_ = l_Lean_nativeComputationRefExt;
v_asyncMode_1842_ = lean_ctor_get(v___x_1841_, 2);
v_logWrites_1843_ = lean_ctor_get_uint8(v___x_1841_, sizeof(void*)*6);
lean_inc(v_axName_1839_);
v___f_1844_ = lean_alloc_closure((void*)(l_Lean_addNativeComputationRef___lam__0), 3, 2);
lean_closure_set(v___f_1844_, 0, v_axName_1839_);
lean_closure_set(v___f_1844_, 1, v_ref_1840_);
v___x_1845_ = lean_box(0);
v___x_1846_ = 1;
if (v_logWrites_1843_ == 0)
{
lean_object* v___x_1847_; 
lean_dec(v_axName_1839_);
v___x_1847_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v___x_1841_, v_env_1838_, v___f_1844_, v_asyncMode_1842_, v___x_1845_, v___x_1846_);
return v___x_1847_;
}
else
{
lean_object* v___x_1848_; lean_object* v___x_1849_; 
v___x_1848_ = l_Lean_Environment_logDeclChange(v_env_1838_, v_axName_1839_);
v___x_1849_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v___x_1841_, v___x_1848_, v___f_1844_, v_asyncMode_1842_, v___x_1845_, v___x_1846_);
return v___x_1849_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_hasNativeComputationAxiom___lam__0(lean_object* v_x_1850_){
_start:
{
if (lean_obj_tag(v_x_1850_) == 4)
{
lean_object* v_declName_1851_; uint8_t v___x_1852_; 
v_declName_1851_ = lean_ctor_get(v_x_1850_, 0);
v___x_1852_ = l_Lean_isNativeComputationAxiomName(v_declName_1851_);
return v___x_1852_;
}
else
{
uint8_t v___x_1853_; 
v___x_1853_ = 0;
return v___x_1853_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasNativeComputationAxiom___lam__0___boxed(lean_object* v_x_1854_){
_start:
{
uint8_t v_res_1855_; lean_object* v_r_1856_; 
v_res_1855_ = l_Lean_Expr_hasNativeComputationAxiom___lam__0(v_x_1854_);
lean_dec_ref(v_x_1854_);
v_r_1856_ = lean_box(v_res_1855_);
return v_r_1856_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_hasNativeComputationAxiom(lean_object* v_e_1858_){
_start:
{
lean_object* v___f_1859_; lean_object* v___x_1860_; 
v___f_1859_ = ((lean_object*)(l_Lean_Expr_hasNativeComputationAxiom___closed__0));
v___x_1860_ = lean_find_expr(v___f_1859_, v_e_1858_);
if (lean_obj_tag(v___x_1860_) == 0)
{
uint8_t v___x_1861_; 
v___x_1861_ = 0;
return v___x_1861_;
}
else
{
uint8_t v___x_1862_; 
lean_dec_ref_known(v___x_1860_, 1);
v___x_1862_ = 1;
return v___x_1862_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasNativeComputationAxiom___boxed(lean_object* v_e_1863_){
_start:
{
uint8_t v_res_1864_; lean_object* v_r_1865_; 
v_res_1864_ = l_Lean_Expr_hasNativeComputationAxiom(v_e_1863_);
lean_dec_ref(v_e_1863_);
v_r_1865_ = lean_box(v_res_1864_);
return v_r_1865_;
}
}
static lean_object* _init_l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__0(void){
_start:
{
lean_object* v___x_1866_; lean_object* v___x_1867_; 
v___x_1866_ = lean_unsigned_to_nat(64u);
v___x_1867_ = l_Lean_mkPtrSet___redArg(v___x_1866_);
return v___x_1867_;
}
}
static lean_object* _init_l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__1(void){
_start:
{
lean_object* v___x_1868_; lean_object* v___x_1869_; lean_object* v___x_1870_; 
v___x_1868_ = lean_box(0);
v___x_1869_ = lean_unsigned_to_nat(16u);
v___x_1870_ = lean_mk_array(v___x_1869_, v___x_1868_);
return v___x_1870_;
}
}
static lean_object* _init_l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__2(void){
_start:
{
lean_object* v___x_1871_; lean_object* v___x_1872_; lean_object* v___x_1873_; 
v___x_1871_ = lean_obj_once(&l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__1, &l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__1_once, _init_l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__1);
v___x_1872_ = lean_unsigned_to_nat(0u);
v___x_1873_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1873_, 0, v___x_1872_);
lean_ctor_set(v___x_1873_, 1, v___x_1871_);
return v___x_1873_;
}
}
static lean_object* _init_l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3(void){
_start:
{
lean_object* v___x_1874_; lean_object* v___x_1875_; lean_object* v___x_1876_; 
v___x_1874_ = lean_obj_once(&l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__2, &l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__2_once, _init_l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__2);
v___x_1875_ = lean_obj_once(&l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__0, &l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__0_once, _init_l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__0);
v___x_1876_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1876_, 0, v___x_1875_);
lean_ctor_set(v___x_1876_, 1, v___x_1874_);
return v___x_1876_;
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1(lean_object* v___f_1877_, lean_object* v_axs_1878_, lean_object* v_e_1879_){
_start:
{
lean_object* v___x_1880_; lean_object* v___x_1881_; lean_object* v_fst_1882_; 
v___x_1880_ = lean_obj_once(&l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3, &l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3_once, _init_l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3);
v___x_1881_ = l_Lean_Expr_FoldConstsImpl_fold___redArg(v___f_1877_, v_e_1879_, v_axs_1878_, v___x_1880_);
v_fst_1882_ = lean_ctor_get(v___x_1881_, 0);
lean_inc(v_fst_1882_);
lean_dec_ref(v___x_1881_);
return v_fst_1882_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Declaration_getNativeComputationAxioms_spec__0_spec__0(lean_object* v_a_1883_, lean_object* v_as_1884_, size_t v_i_1885_, size_t v_stop_1886_){
_start:
{
uint8_t v___x_1887_; 
v___x_1887_ = lean_usize_dec_eq(v_i_1885_, v_stop_1886_);
if (v___x_1887_ == 0)
{
lean_object* v___x_1888_; uint8_t v___x_1889_; 
v___x_1888_ = lean_array_uget_borrowed(v_as_1884_, v_i_1885_);
v___x_1889_ = lean_name_eq(v_a_1883_, v___x_1888_);
if (v___x_1889_ == 0)
{
size_t v___x_1890_; size_t v___x_1891_; 
v___x_1890_ = ((size_t)1ULL);
v___x_1891_ = lean_usize_add(v_i_1885_, v___x_1890_);
v_i_1885_ = v___x_1891_;
goto _start;
}
else
{
return v___x_1889_;
}
}
else
{
uint8_t v___x_1893_; 
v___x_1893_ = 0;
return v___x_1893_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Declaration_getNativeComputationAxioms_spec__0_spec__0___boxed(lean_object* v_a_1894_, lean_object* v_as_1895_, lean_object* v_i_1896_, lean_object* v_stop_1897_){
_start:
{
size_t v_i_boxed_1898_; size_t v_stop_boxed_1899_; uint8_t v_res_1900_; lean_object* v_r_1901_; 
v_i_boxed_1898_ = lean_unbox_usize(v_i_1896_);
lean_dec(v_i_1896_);
v_stop_boxed_1899_ = lean_unbox_usize(v_stop_1897_);
lean_dec(v_stop_1897_);
v_res_1900_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Declaration_getNativeComputationAxioms_spec__0_spec__0(v_a_1894_, v_as_1895_, v_i_boxed_1898_, v_stop_boxed_1899_);
lean_dec_ref(v_as_1895_);
lean_dec(v_a_1894_);
v_r_1901_ = lean_box(v_res_1900_);
return v_r_1901_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___at___00Lean_Declaration_getNativeComputationAxioms_spec__0(lean_object* v_as_1902_, lean_object* v_a_1903_){
_start:
{
lean_object* v___x_1904_; lean_object* v___x_1905_; uint8_t v___x_1906_; 
v___x_1904_ = lean_unsigned_to_nat(0u);
v___x_1905_ = lean_array_get_size(v_as_1902_);
v___x_1906_ = lean_nat_dec_lt(v___x_1904_, v___x_1905_);
if (v___x_1906_ == 0)
{
return v___x_1906_;
}
else
{
size_t v___x_1907_; size_t v___x_1908_; uint8_t v___x_1909_; 
v___x_1907_ = ((size_t)0ULL);
v___x_1908_ = lean_usize_of_nat(v___x_1905_);
v___x_1909_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Declaration_getNativeComputationAxioms_spec__0_spec__0(v_a_1903_, v_as_1902_, v___x_1907_, v___x_1908_);
return v___x_1909_;
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___at___00Lean_Declaration_getNativeComputationAxioms_spec__0___boxed(lean_object* v_as_1910_, lean_object* v_a_1911_){
_start:
{
uint8_t v_res_1912_; lean_object* v_r_1913_; 
v_res_1912_ = l_Array_contains___at___00Lean_Declaration_getNativeComputationAxioms_spec__0(v_as_1910_, v_a_1911_);
lean_dec(v_a_1911_);
lean_dec_ref(v_as_1910_);
v_r_1913_ = lean_box(v_res_1912_);
return v_r_1913_;
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__0(lean_object* v_c_1914_, lean_object* v_axs_1915_){
_start:
{
uint8_t v___x_1916_; 
v___x_1916_ = l_Lean_isNativeComputationAxiomName(v_c_1914_);
if (v___x_1916_ == 0)
{
lean_dec(v_c_1914_);
return v_axs_1915_;
}
else
{
uint8_t v___x_1917_; 
v___x_1917_ = l_Array_contains___at___00Lean_Declaration_getNativeComputationAxioms_spec__0(v_axs_1915_, v_c_1914_);
if (v___x_1917_ == 0)
{
lean_object* v___x_1918_; 
v___x_1918_ = lean_array_push(v_axs_1915_, v_c_1914_);
return v___x_1918_;
}
else
{
lean_dec(v_c_1914_);
return v_axs_1915_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__7(lean_object* v_x_1920_, lean_object* v_x_1921_){
_start:
{
if (lean_obj_tag(v_x_1921_) == 0)
{
return v_x_1920_;
}
else
{
lean_object* v_head_1922_; lean_object* v_toConstantVal_1923_; lean_object* v_tail_1924_; lean_object* v_value_1925_; lean_object* v_type_1926_; lean_object* v___f_1927_; lean_object* v___x_1928_; lean_object* v___x_1929_; 
v_head_1922_ = lean_ctor_get(v_x_1921_, 0);
lean_inc(v_head_1922_);
v_toConstantVal_1923_ = lean_ctor_get(v_head_1922_, 0);
lean_inc_ref(v_toConstantVal_1923_);
v_tail_1924_ = lean_ctor_get(v_x_1921_, 1);
lean_inc(v_tail_1924_);
lean_dec_ref_known(v_x_1921_, 2);
v_value_1925_ = lean_ctor_get(v_head_1922_, 1);
lean_inc_ref(v_value_1925_);
lean_dec(v_head_1922_);
v_type_1926_ = lean_ctor_get(v_toConstantVal_1923_, 2);
lean_inc_ref(v_type_1926_);
lean_dec_ref(v_toConstantVal_1923_);
v___f_1927_ = ((lean_object*)(l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__7___closed__0));
v___x_1928_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1(v___f_1927_, v_x_1920_, v_type_1926_);
v___x_1929_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1(v___f_1927_, v___x_1928_, v_value_1925_);
v_x_1920_ = v___x_1929_;
v_x_1921_ = v_tail_1924_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__6_spec__9(lean_object* v_x_1931_, lean_object* v_x_1932_){
_start:
{
if (lean_obj_tag(v_x_1932_) == 0)
{
return v_x_1931_;
}
else
{
lean_object* v_head_1933_; lean_object* v_tail_1934_; lean_object* v_type_1935_; lean_object* v___f_1936_; lean_object* v___x_1937_; lean_object* v___x_1938_; lean_object* v_fst_1939_; 
v_head_1933_ = lean_ctor_get(v_x_1932_, 0);
lean_inc(v_head_1933_);
v_tail_1934_ = lean_ctor_get(v_x_1932_, 1);
lean_inc(v_tail_1934_);
lean_dec_ref_known(v_x_1932_, 2);
v_type_1935_ = lean_ctor_get(v_head_1933_, 1);
lean_inc_ref(v_type_1935_);
lean_dec(v_head_1933_);
v___f_1936_ = ((lean_object*)(l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__7___closed__0));
v___x_1937_ = lean_obj_once(&l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3, &l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3_once, _init_l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3);
v___x_1938_ = l_Lean_Expr_FoldConstsImpl_fold___redArg(v___f_1936_, v_type_1935_, v_x_1931_, v___x_1937_);
v_fst_1939_ = lean_ctor_get(v___x_1938_, 0);
lean_inc(v_fst_1939_);
lean_dec_ref(v___x_1938_);
v_x_1931_ = v_fst_1939_;
v_x_1932_ = v_tail_1934_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__6(lean_object* v_x_1941_, lean_object* v_x_1942_){
_start:
{
if (lean_obj_tag(v_x_1942_) == 0)
{
return v_x_1941_;
}
else
{
lean_object* v_head_1943_; lean_object* v_tail_1944_; lean_object* v_type_1945_; lean_object* v___f_1946_; lean_object* v___x_1947_; lean_object* v___x_1948_; lean_object* v_fst_1949_; lean_object* v___x_1950_; 
v_head_1943_ = lean_ctor_get(v_x_1942_, 0);
lean_inc(v_head_1943_);
v_tail_1944_ = lean_ctor_get(v_x_1942_, 1);
lean_inc(v_tail_1944_);
lean_dec_ref_known(v_x_1942_, 2);
v_type_1945_ = lean_ctor_get(v_head_1943_, 1);
lean_inc_ref(v_type_1945_);
lean_dec(v_head_1943_);
v___f_1946_ = ((lean_object*)(l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__7___closed__0));
v___x_1947_ = lean_obj_once(&l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3, &l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3_once, _init_l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3);
v___x_1948_ = l_Lean_Expr_FoldConstsImpl_fold___redArg(v___f_1946_, v_type_1945_, v_x_1941_, v___x_1947_);
v_fst_1949_ = lean_ctor_get(v___x_1948_, 0);
lean_inc(v_fst_1949_);
lean_dec_ref(v___x_1948_);
v___x_1950_ = l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__6_spec__9(v_fst_1949_, v_tail_1944_);
return v___x_1950_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__8_spec__12(lean_object* v_x_1951_, lean_object* v_x_1952_){
_start:
{
if (lean_obj_tag(v_x_1952_) == 0)
{
return v_x_1951_;
}
else
{
lean_object* v_head_1953_; lean_object* v_tail_1954_; lean_object* v_type_1955_; lean_object* v_ctors_1956_; lean_object* v___f_1957_; lean_object* v___x_1958_; lean_object* v___x_1959_; lean_object* v_fst_1960_; lean_object* v___x_1961_; 
v_head_1953_ = lean_ctor_get(v_x_1952_, 0);
lean_inc(v_head_1953_);
v_tail_1954_ = lean_ctor_get(v_x_1952_, 1);
lean_inc(v_tail_1954_);
lean_dec_ref_known(v_x_1952_, 2);
v_type_1955_ = lean_ctor_get(v_head_1953_, 1);
lean_inc_ref(v_type_1955_);
v_ctors_1956_ = lean_ctor_get(v_head_1953_, 2);
lean_inc(v_ctors_1956_);
lean_dec(v_head_1953_);
v___f_1957_ = ((lean_object*)(l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__7___closed__0));
v___x_1958_ = lean_obj_once(&l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3, &l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3_once, _init_l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3);
v___x_1959_ = l_Lean_Expr_FoldConstsImpl_fold___redArg(v___f_1957_, v_type_1955_, v_x_1951_, v___x_1958_);
v_fst_1960_ = lean_ctor_get(v___x_1959_, 0);
lean_inc(v_fst_1960_);
lean_dec_ref(v___x_1959_);
v___x_1961_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__6(v_fst_1960_, v_ctors_1956_);
v_x_1951_ = v___x_1961_;
v_x_1952_ = v_tail_1954_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__8(lean_object* v_x_1963_, lean_object* v_x_1964_){
_start:
{
if (lean_obj_tag(v_x_1964_) == 0)
{
return v_x_1963_;
}
else
{
lean_object* v_head_1965_; lean_object* v_tail_1966_; lean_object* v_type_1967_; lean_object* v_ctors_1968_; lean_object* v___f_1969_; lean_object* v___x_1970_; lean_object* v___x_1971_; lean_object* v_fst_1972_; lean_object* v___x_1973_; lean_object* v___x_1974_; 
v_head_1965_ = lean_ctor_get(v_x_1964_, 0);
lean_inc(v_head_1965_);
v_tail_1966_ = lean_ctor_get(v_x_1964_, 1);
lean_inc(v_tail_1966_);
lean_dec_ref_known(v_x_1964_, 2);
v_type_1967_ = lean_ctor_get(v_head_1965_, 1);
lean_inc_ref(v_type_1967_);
v_ctors_1968_ = lean_ctor_get(v_head_1965_, 2);
lean_inc(v_ctors_1968_);
lean_dec(v_head_1965_);
v___f_1969_ = ((lean_object*)(l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__7___closed__0));
v___x_1970_ = lean_obj_once(&l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3, &l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3_once, _init_l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3);
v___x_1971_ = l_Lean_Expr_FoldConstsImpl_fold___redArg(v___f_1969_, v_type_1967_, v_x_1963_, v___x_1970_);
v_fst_1972_ = lean_ctor_get(v___x_1971_, 0);
lean_inc(v_fst_1972_);
lean_dec_ref(v___x_1971_);
v___x_1973_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__6(v_fst_1972_, v_ctors_1968_);
v___x_1974_ = l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__8_spec__12(v___x_1973_, v_tail_1966_);
return v___x_1974_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2(lean_object* v_d_1975_, lean_object* v_a_1976_){
_start:
{
lean_object* v___f_1977_; 
v___f_1977_ = ((lean_object*)(l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__7___closed__0));
switch(lean_obj_tag(v_d_1975_))
{
case 0:
{
lean_object* v_val_1978_; lean_object* v_toConstantVal_1979_; lean_object* v_type_1980_; lean_object* v___x_1981_; 
v_val_1978_ = lean_ctor_get(v_d_1975_, 0);
lean_inc_ref(v_val_1978_);
lean_dec_ref_known(v_d_1975_, 1);
v_toConstantVal_1979_ = lean_ctor_get(v_val_1978_, 0);
lean_inc_ref(v_toConstantVal_1979_);
lean_dec_ref(v_val_1978_);
v_type_1980_ = lean_ctor_get(v_toConstantVal_1979_, 2);
lean_inc_ref(v_type_1980_);
lean_dec_ref(v_toConstantVal_1979_);
v___x_1981_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1(v___f_1977_, v_a_1976_, v_type_1980_);
return v___x_1981_;
}
case 4:
{
return v_a_1976_;
}
case 5:
{
lean_object* v_defns_1982_; lean_object* v___x_1983_; 
v_defns_1982_ = lean_ctor_get(v_d_1975_, 0);
lean_inc(v_defns_1982_);
lean_dec_ref_known(v_d_1975_, 1);
v___x_1983_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__7(v_a_1976_, v_defns_1982_);
return v___x_1983_;
}
case 6:
{
lean_object* v_types_1984_; lean_object* v___x_1985_; 
v_types_1984_ = lean_ctor_get(v_d_1975_, 2);
lean_inc(v_types_1984_);
lean_dec_ref_known(v_d_1975_, 3);
v___x_1985_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__8(v_a_1976_, v_types_1984_);
return v___x_1985_;
}
default: 
{
lean_object* v_val_1986_; lean_object* v_toConstantVal_1987_; lean_object* v_value_1988_; lean_object* v_type_1989_; lean_object* v___x_1990_; lean_object* v___x_1991_; 
v_val_1986_ = lean_ctor_get(v_d_1975_, 0);
lean_inc_ref(v_val_1986_);
lean_dec(v_d_1975_);
v_toConstantVal_1987_ = lean_ctor_get(v_val_1986_, 0);
lean_inc_ref(v_toConstantVal_1987_);
v_value_1988_ = lean_ctor_get(v_val_1986_, 1);
lean_inc_ref(v_value_1988_);
lean_dec_ref(v_val_1986_);
v_type_1989_ = lean_ctor_get(v_toConstantVal_1987_, 2);
lean_inc_ref(v_type_1989_);
lean_dec_ref(v_toConstantVal_1987_);
v___x_1990_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1(v___f_1977_, v_a_1976_, v_type_1989_);
v___x_1991_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1(v___f_1977_, v___x_1990_, v_value_1988_);
return v___x_1991_;
}
}
}
}
LEAN_EXPORT uint8_t l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1___lam__0(uint8_t v_r_1992_, lean_object* v_e_1993_){
_start:
{
if (v_r_1992_ == 0)
{
uint8_t v___x_1994_; 
v___x_1994_ = l_Lean_Expr_hasNativeComputationAxiom(v_e_1993_);
return v___x_1994_;
}
else
{
return v_r_1992_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1___lam__0___boxed(lean_object* v_r_1995_, lean_object* v_e_1996_){
_start:
{
uint8_t v_r_boxed_1997_; uint8_t v_res_1998_; lean_object* v_r_1999_; 
v_r_boxed_1997_ = lean_unbox(v_r_1995_);
v_res_1998_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1___lam__0(v_r_boxed_1997_, v_e_1996_);
lean_dec_ref(v_e_1996_);
v_r_1999_ = lean_box(v_res_1998_);
return v_r_1999_;
}
}
LEAN_EXPORT uint8_t l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__2_spec__3(uint8_t v_x_2000_, lean_object* v_x_2001_){
_start:
{
if (lean_obj_tag(v_x_2001_) == 0)
{
return v_x_2000_;
}
else
{
if (v_x_2000_ == 0)
{
lean_object* v_head_2002_; lean_object* v_tail_2003_; lean_object* v_type_2004_; uint8_t v___x_2005_; 
v_head_2002_ = lean_ctor_get(v_x_2001_, 0);
v_tail_2003_ = lean_ctor_get(v_x_2001_, 1);
v_type_2004_ = lean_ctor_get(v_head_2002_, 1);
v___x_2005_ = l_Lean_Expr_hasNativeComputationAxiom(v_type_2004_);
v_x_2000_ = v___x_2005_;
v_x_2001_ = v_tail_2003_;
goto _start;
}
else
{
lean_object* v_tail_2007_; 
v_tail_2007_ = lean_ctor_get(v_x_2001_, 1);
v_x_2001_ = v_tail_2007_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__2_spec__3___boxed(lean_object* v_x_2009_, lean_object* v_x_2010_){
_start:
{
uint8_t v_x_2882__boxed_2011_; uint8_t v_res_2012_; lean_object* v_r_2013_; 
v_x_2882__boxed_2011_ = lean_unbox(v_x_2009_);
v_res_2012_ = l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__2_spec__3(v_x_2882__boxed_2011_, v_x_2010_);
lean_dec(v_x_2010_);
v_r_2013_ = lean_box(v_res_2012_);
return v_r_2013_;
}
}
LEAN_EXPORT uint8_t l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__2(uint8_t v_x_2014_, lean_object* v_x_2015_){
_start:
{
if (lean_obj_tag(v_x_2015_) == 0)
{
return v_x_2014_;
}
else
{
if (v_x_2014_ == 0)
{
lean_object* v_head_2016_; lean_object* v_tail_2017_; lean_object* v_type_2018_; uint8_t v___x_2019_; uint8_t v___x_2020_; 
v_head_2016_ = lean_ctor_get(v_x_2015_, 0);
v_tail_2017_ = lean_ctor_get(v_x_2015_, 1);
v_type_2018_ = lean_ctor_get(v_head_2016_, 1);
v___x_2019_ = l_Lean_Expr_hasNativeComputationAxiom(v_type_2018_);
v___x_2020_ = l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__2_spec__3(v___x_2019_, v_tail_2017_);
return v___x_2020_;
}
else
{
lean_object* v_tail_2021_; uint8_t v___x_2022_; 
v_tail_2021_ = lean_ctor_get(v_x_2015_, 1);
v___x_2022_ = l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__2_spec__3(v_x_2014_, v_tail_2021_);
return v___x_2022_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__2___boxed(lean_object* v_x_2023_, lean_object* v_x_2024_){
_start:
{
uint8_t v_x_2900__boxed_2025_; uint8_t v_res_2026_; lean_object* v_r_2027_; 
v_x_2900__boxed_2025_ = lean_unbox(v_x_2023_);
v_res_2026_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__2(v_x_2900__boxed_2025_, v_x_2024_);
lean_dec(v_x_2024_);
v_r_2027_ = lean_box(v_res_2026_);
return v_r_2027_;
}
}
LEAN_EXPORT uint8_t l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__4_spec__6(uint8_t v_x_2028_, lean_object* v_x_2029_){
_start:
{
if (lean_obj_tag(v_x_2029_) == 0)
{
return v_x_2028_;
}
else
{
lean_object* v_head_2030_; lean_object* v_tail_2031_; lean_object* v_type_2032_; lean_object* v_ctors_2033_; uint8_t v___y_2035_; 
v_head_2030_ = lean_ctor_get(v_x_2029_, 0);
v_tail_2031_ = lean_ctor_get(v_x_2029_, 1);
v_type_2032_ = lean_ctor_get(v_head_2030_, 1);
v_ctors_2033_ = lean_ctor_get(v_head_2030_, 2);
if (v_x_2028_ == 0)
{
uint8_t v___x_2038_; 
v___x_2038_ = l_Lean_Expr_hasNativeComputationAxiom(v_type_2032_);
v___y_2035_ = v___x_2038_;
goto v___jp_2034_;
}
else
{
v___y_2035_ = v_x_2028_;
goto v___jp_2034_;
}
v___jp_2034_:
{
uint8_t v___x_2036_; 
v___x_2036_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__2(v___y_2035_, v_ctors_2033_);
v_x_2028_ = v___x_2036_;
v_x_2029_ = v_tail_2031_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__4_spec__6___boxed(lean_object* v_x_2039_, lean_object* v_x_2040_){
_start:
{
uint8_t v_x_2918__boxed_2041_; uint8_t v_res_2042_; lean_object* v_r_2043_; 
v_x_2918__boxed_2041_ = lean_unbox(v_x_2039_);
v_res_2042_ = l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__4_spec__6(v_x_2918__boxed_2041_, v_x_2040_);
lean_dec(v_x_2040_);
v_r_2043_ = lean_box(v_res_2042_);
return v_r_2043_;
}
}
LEAN_EXPORT uint8_t l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__4(uint8_t v_x_2044_, lean_object* v_x_2045_){
_start:
{
if (lean_obj_tag(v_x_2045_) == 0)
{
return v_x_2044_;
}
else
{
lean_object* v_head_2046_; lean_object* v_tail_2047_; lean_object* v_type_2048_; lean_object* v_ctors_2049_; uint8_t v___y_2051_; 
v_head_2046_ = lean_ctor_get(v_x_2045_, 0);
v_tail_2047_ = lean_ctor_get(v_x_2045_, 1);
v_type_2048_ = lean_ctor_get(v_head_2046_, 1);
v_ctors_2049_ = lean_ctor_get(v_head_2046_, 2);
if (v_x_2044_ == 0)
{
uint8_t v___x_2054_; 
v___x_2054_ = l_Lean_Expr_hasNativeComputationAxiom(v_type_2048_);
v___y_2051_ = v___x_2054_;
goto v___jp_2050_;
}
else
{
v___y_2051_ = v_x_2044_;
goto v___jp_2050_;
}
v___jp_2050_:
{
uint8_t v___x_2052_; uint8_t v___x_2053_; 
v___x_2052_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__2(v___y_2051_, v_ctors_2049_);
v___x_2053_ = l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__4_spec__6(v___x_2052_, v_tail_2047_);
return v___x_2053_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__4___boxed(lean_object* v_x_2055_, lean_object* v_x_2056_){
_start:
{
uint8_t v_x_2938__boxed_2057_; uint8_t v_res_2058_; lean_object* v_r_2059_; 
v_x_2938__boxed_2057_ = lean_unbox(v_x_2055_);
v_res_2058_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__4(v_x_2938__boxed_2057_, v_x_2056_);
lean_dec(v_x_2056_);
v_r_2059_ = lean_box(v_res_2058_);
return v_r_2059_;
}
}
LEAN_EXPORT uint8_t l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__3(uint8_t v_x_2060_, lean_object* v_x_2061_){
_start:
{
if (lean_obj_tag(v_x_2061_) == 0)
{
return v_x_2060_;
}
else
{
lean_object* v_head_2062_; lean_object* v_toConstantVal_2063_; lean_object* v_tail_2064_; lean_object* v_value_2065_; lean_object* v_type_2066_; uint8_t v___x_2067_; uint8_t v___x_2068_; 
v_head_2062_ = lean_ctor_get(v_x_2061_, 0);
v_toConstantVal_2063_ = lean_ctor_get(v_head_2062_, 0);
v_tail_2064_ = lean_ctor_get(v_x_2061_, 1);
v_value_2065_ = lean_ctor_get(v_head_2062_, 1);
v_type_2066_ = lean_ctor_get(v_toConstantVal_2063_, 2);
v___x_2067_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1___lam__0(v_x_2060_, v_type_2066_);
v___x_2068_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1___lam__0(v___x_2067_, v_value_2065_);
v_x_2060_ = v___x_2068_;
v_x_2061_ = v_tail_2064_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__3___boxed(lean_object* v_x_2070_, lean_object* v_x_2071_){
_start:
{
uint8_t v_x_2958__boxed_2072_; uint8_t v_res_2073_; lean_object* v_r_2074_; 
v_x_2958__boxed_2072_ = lean_unbox(v_x_2070_);
v_res_2073_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__3(v_x_2958__boxed_2072_, v_x_2071_);
lean_dec(v_x_2071_);
v_r_2074_ = lean_box(v_res_2073_);
return v_r_2074_;
}
}
LEAN_EXPORT uint8_t l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1(lean_object* v_d_2075_, uint8_t v_a_2076_){
_start:
{
switch(lean_obj_tag(v_d_2075_))
{
case 0:
{
lean_object* v_val_2077_; lean_object* v_toConstantVal_2078_; lean_object* v_type_2079_; uint8_t v___x_2080_; 
v_val_2077_ = lean_ctor_get(v_d_2075_, 0);
v_toConstantVal_2078_ = lean_ctor_get(v_val_2077_, 0);
v_type_2079_ = lean_ctor_get(v_toConstantVal_2078_, 2);
v___x_2080_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1___lam__0(v_a_2076_, v_type_2079_);
return v___x_2080_;
}
case 4:
{
return v_a_2076_;
}
case 5:
{
lean_object* v_defns_2081_; uint8_t v___x_2082_; 
v_defns_2081_ = lean_ctor_get(v_d_2075_, 0);
v___x_2082_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__3(v_a_2076_, v_defns_2081_);
return v___x_2082_;
}
case 6:
{
lean_object* v_types_2083_; uint8_t v___x_2084_; 
v_types_2083_ = lean_ctor_get(v_d_2075_, 2);
v___x_2084_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__4(v_a_2076_, v_types_2083_);
return v___x_2084_;
}
default: 
{
lean_object* v_val_2085_; lean_object* v_toConstantVal_2086_; lean_object* v_value_2087_; lean_object* v_type_2088_; uint8_t v___x_2089_; uint8_t v___x_2090_; 
v_val_2085_ = lean_ctor_get(v_d_2075_, 0);
v_toConstantVal_2086_ = lean_ctor_get(v_val_2085_, 0);
v_value_2087_ = lean_ctor_get(v_val_2085_, 1);
v_type_2088_ = lean_ctor_get(v_toConstantVal_2086_, 2);
v___x_2089_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1___lam__0(v_a_2076_, v_type_2088_);
v___x_2090_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1___lam__0(v___x_2089_, v_value_2087_);
return v___x_2090_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1___boxed(lean_object* v_d_2091_, lean_object* v_a_2092_){
_start:
{
uint8_t v_a_boxed_2093_; uint8_t v_res_2094_; lean_object* v_r_2095_; 
v_a_boxed_2093_ = lean_unbox(v_a_2092_);
v_res_2094_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1(v_d_2091_, v_a_boxed_2093_);
lean_dec(v_d_2091_);
v_r_2095_ = lean_box(v_res_2094_);
return v_r_2095_;
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_getNativeComputationAxioms(lean_object* v_d_2098_){
_start:
{
uint8_t v___x_2099_; uint8_t v___x_2100_; 
v___x_2099_ = 0;
v___x_2100_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1(v_d_2098_, v___x_2099_);
if (v___x_2100_ == 0)
{
lean_object* v___x_2101_; 
lean_dec(v_d_2098_);
v___x_2101_ = ((lean_object*)(l_Lean_Declaration_getNativeComputationAxioms___closed__0));
return v___x_2101_;
}
else
{
lean_object* v___x_2102_; lean_object* v___x_2103_; 
v___x_2102_ = ((lean_object*)(l_Lean_Declaration_getNativeComputationAxioms___closed__0));
v___x_2103_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2(v_d_2098_, v___x_2102_);
return v___x_2103_;
}
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_checkTrustEvalAsAxioms_spec__2(lean_object* v_x_2104_, lean_object* v_x_2105_){
_start:
{
if (lean_obj_tag(v_x_2104_) == 0)
{
if (lean_obj_tag(v_x_2105_) == 0)
{
uint8_t v___x_2106_; 
v___x_2106_ = 1;
return v___x_2106_;
}
else
{
uint8_t v___x_2107_; 
v___x_2107_ = 0;
return v___x_2107_;
}
}
else
{
if (lean_obj_tag(v_x_2105_) == 0)
{
uint8_t v___x_2108_; 
v___x_2108_ = 0;
return v___x_2108_;
}
else
{
lean_object* v_val_2109_; lean_object* v_val_2110_; uint8_t v_decide_2111_; 
v_val_2109_ = lean_ctor_get(v_x_2104_, 0);
v_val_2110_ = lean_ctor_get(v_x_2105_, 0);
v_decide_2111_ = lean_nat_dec_eq(v_val_2109_, v_val_2110_);
return v_decide_2111_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_checkTrustEvalAsAxioms_spec__2___boxed(lean_object* v_x_2112_, lean_object* v_x_2113_){
_start:
{
uint8_t v_res_2114_; lean_object* v_r_2115_; 
v_res_2114_ = l_instBEqOption_beq___at___00Lean_checkTrustEvalAsAxioms_spec__2(v_x_2112_, v_x_2113_);
lean_dec(v_x_2113_);
lean_dec(v_x_2112_);
v_r_2115_ = lean_box(v_res_2114_);
return v_r_2115_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_checkTrustEvalAsAxioms_spec__6(lean_object* v___x_2116_, lean_object* v_a_2117_, lean_object* v_a_2118_){
_start:
{
if (lean_obj_tag(v_a_2117_) == 0)
{
lean_object* v___x_2119_; 
v___x_2119_ = l_List_reverse___redArg(v_a_2118_);
return v___x_2119_;
}
else
{
lean_object* v_head_2120_; lean_object* v_tail_2121_; lean_object* v___x_2123_; uint8_t v_isShared_2124_; uint8_t v_isSharedCheck_2135_; 
v_head_2120_ = lean_ctor_get(v_a_2117_, 0);
v_tail_2121_ = lean_ctor_get(v_a_2117_, 1);
v_isSharedCheck_2135_ = !lean_is_exclusive(v_a_2117_);
if (v_isSharedCheck_2135_ == 0)
{
v___x_2123_ = v_a_2117_;
v_isShared_2124_ = v_isSharedCheck_2135_;
goto v_resetjp_2122_;
}
else
{
lean_inc(v_tail_2121_);
lean_inc(v_head_2120_);
lean_dec(v_a_2117_);
v___x_2123_ = lean_box(0);
v_isShared_2124_ = v_isSharedCheck_2135_;
goto v_resetjp_2122_;
}
v_resetjp_2122_:
{
lean_object* v___x_2125_; uint8_t v___x_2126_; lean_object* v___x_2127_; lean_object* v___x_2128_; lean_object* v___x_2129_; lean_object* v___x_2130_; lean_object* v___x_2132_; 
v___x_2125_ = lean_unsigned_to_nat(0u);
v___x_2126_ = lean_nat_dec_eq(v___x_2116_, v___x_2125_);
v___x_2127_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__17, &l_Lean_warnIfUsesSorry___closed__17_once, _init_l_Lean_warnIfUsesSorry___closed__17);
v___x_2128_ = l_Lean_MessageData_ofConstName(v_head_2120_, v___x_2126_);
v___x_2129_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2129_, 0, v___x_2127_);
lean_ctor_set(v___x_2129_, 1, v___x_2128_);
v___x_2130_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2130_, 0, v___x_2129_);
lean_ctor_set(v___x_2130_, 1, v___x_2127_);
if (v_isShared_2124_ == 0)
{
lean_ctor_set(v___x_2123_, 1, v_a_2118_);
lean_ctor_set(v___x_2123_, 0, v___x_2130_);
v___x_2132_ = v___x_2123_;
goto v_reusejp_2131_;
}
else
{
lean_object* v_reuseFailAlloc_2134_; 
v_reuseFailAlloc_2134_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2134_, 0, v___x_2130_);
lean_ctor_set(v_reuseFailAlloc_2134_, 1, v_a_2118_);
v___x_2132_ = v_reuseFailAlloc_2134_;
goto v_reusejp_2131_;
}
v_reusejp_2131_:
{
v_a_2117_ = v_tail_2121_;
v_a_2118_ = v___x_2132_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_checkTrustEvalAsAxioms_spec__6___boxed(lean_object* v___x_2136_, lean_object* v_a_2137_, lean_object* v_a_2138_){
_start:
{
lean_object* v_res_2139_; 
v_res_2139_ = l_List_mapTR_loop___at___00Lean_checkTrustEvalAsAxioms_spec__6(v___x_2136_, v_a_2137_, v_a_2138_);
lean_dec(v___x_2136_);
return v_res_2139_;
}
}
LEAN_EXPORT lean_object* l_Lean_logErrorAt___at___00Lean_checkTrustEvalAsAxioms_spec__5(lean_object* v_ref_2140_, lean_object* v_msgData_2141_, lean_object* v___y_2142_, lean_object* v___y_2143_){
_start:
{
uint8_t v___x_2145_; uint8_t v___x_2146_; lean_object* v___x_2147_; 
v___x_2145_ = 2;
v___x_2146_ = 0;
v___x_2147_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12(v_ref_2140_, v_msgData_2141_, v___x_2145_, v___x_2146_, v___y_2142_, v___y_2143_);
return v___x_2147_;
}
}
LEAN_EXPORT lean_object* l_Lean_logErrorAt___at___00Lean_checkTrustEvalAsAxioms_spec__5___boxed(lean_object* v_ref_2148_, lean_object* v_msgData_2149_, lean_object* v___y_2150_, lean_object* v___y_2151_, lean_object* v___y_2152_){
_start:
{
lean_object* v_res_2153_; 
v_res_2153_ = l_Lean_logErrorAt___at___00Lean_checkTrustEvalAsAxioms_spec__5(v_ref_2148_, v_msgData_2149_, v___y_2150_, v___y_2151_);
lean_dec(v___y_2151_);
lean_dec_ref(v___y_2150_);
lean_dec(v_ref_2148_);
return v_res_2153_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__1(void){
_start:
{
lean_object* v___x_2155_; lean_object* v___x_2156_; 
v___x_2155_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__0));
v___x_2156_ = l_Lean_stringToMessageData(v___x_2155_);
return v___x_2156_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__3(void){
_start:
{
lean_object* v___x_2158_; lean_object* v___x_2159_; 
v___x_2158_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__2));
v___x_2159_ = l_Lean_stringToMessageData(v___x_2158_);
return v___x_2159_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__6(void){
_start:
{
lean_object* v___x_2163_; lean_object* v___x_2164_; 
v___x_2163_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__5));
v___x_2164_ = l_Lean_MessageData_ofFormat(v___x_2163_);
return v___x_2164_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__8(void){
_start:
{
lean_object* v___x_2166_; lean_object* v___x_2167_; 
v___x_2166_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__7));
v___x_2167_ = l_Lean_stringToMessageData(v___x_2166_);
return v___x_2167_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__10(void){
_start:
{
lean_object* v___x_2169_; lean_object* v___x_2170_; 
v___x_2169_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__9));
v___x_2170_ = l_Lean_stringToMessageData(v___x_2169_);
return v___x_2170_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7(lean_object* v___x_2171_, lean_object* v_as_2172_, size_t v_sz_2173_, size_t v_i_2174_, lean_object* v_b_2175_, lean_object* v___y_2176_, lean_object* v___y_2177_){
_start:
{
uint8_t v___x_2179_; 
v___x_2179_ = lean_usize_dec_lt(v_i_2174_, v_sz_2173_);
if (v___x_2179_ == 0)
{
lean_object* v___x_2180_; 
v___x_2180_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2180_, 0, v_b_2175_);
return v___x_2180_;
}
else
{
lean_object* v_a_2181_; lean_object* v_fst_2182_; lean_object* v_snd_2183_; lean_object* v___x_2185_; uint8_t v_isShared_2186_; uint8_t v_isSharedCheck_2216_; 
v_a_2181_ = lean_array_uget(v_as_2172_, v_i_2174_);
v_fst_2182_ = lean_ctor_get(v_a_2181_, 0);
v_snd_2183_ = lean_ctor_get(v_a_2181_, 1);
v_isSharedCheck_2216_ = !lean_is_exclusive(v_a_2181_);
if (v_isSharedCheck_2216_ == 0)
{
v___x_2185_ = v_a_2181_;
v_isShared_2186_ = v_isSharedCheck_2216_;
goto v_resetjp_2184_;
}
else
{
lean_inc(v_snd_2183_);
lean_inc(v_fst_2182_);
lean_dec(v_a_2181_);
v___x_2185_ = lean_box(0);
v_isShared_2186_ = v_isSharedCheck_2216_;
goto v_resetjp_2184_;
}
v_resetjp_2184_:
{
lean_object* v___x_2187_; lean_object* v___y_2189_; lean_object* v___x_2204_; lean_object* v___x_2205_; lean_object* v___x_2206_; lean_object* v___x_2207_; lean_object* v___x_2208_; lean_object* v___x_2209_; lean_object* v___x_2210_; uint8_t v___x_2211_; 
v___x_2187_ = lean_box(0);
lean_inc(v_snd_2183_);
v___x_2204_ = lean_array_to_list(v_snd_2183_);
v___x_2205_ = lean_box(0);
v___x_2206_ = l_List_mapTR_loop___at___00Lean_checkTrustEvalAsAxioms_spec__6(v___x_2171_, v___x_2204_, v___x_2205_);
v___x_2207_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__6, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__6_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__6);
v___x_2208_ = l_Lean_MessageData_joinSep(v___x_2206_, v___x_2207_);
v___x_2209_ = lean_array_get_size(v_snd_2183_);
lean_dec(v_snd_2183_);
v___x_2210_ = lean_unsigned_to_nat(1u);
v___x_2211_ = lean_nat_dec_eq(v___x_2209_, v___x_2210_);
if (v___x_2211_ == 0)
{
lean_object* v___x_2212_; lean_object* v___x_2213_; 
v___x_2212_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__8, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__8_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__8);
v___x_2213_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2213_, 0, v___x_2212_);
lean_ctor_set(v___x_2213_, 1, v___x_2208_);
v___y_2189_ = v___x_2213_;
goto v___jp_2188_;
}
else
{
lean_object* v___x_2214_; lean_object* v___x_2215_; 
v___x_2214_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__10, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__10_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__10);
v___x_2215_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2215_, 0, v___x_2214_);
lean_ctor_set(v___x_2215_, 1, v___x_2208_);
v___y_2189_ = v___x_2215_;
goto v___jp_2188_;
}
v___jp_2188_:
{
lean_object* v___x_2190_; lean_object* v___x_2191_; lean_object* v___x_2193_; 
v___x_2190_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__17, &l_Lean_warnIfUsesSorry___closed__17_once, _init_l_Lean_warnIfUsesSorry___closed__17);
lean_inc(v_fst_2182_);
v___x_2191_ = l_Lean_MessageData_ofSyntax(v_fst_2182_);
if (v_isShared_2186_ == 0)
{
lean_ctor_set_tag(v___x_2185_, 7);
lean_ctor_set(v___x_2185_, 1, v___x_2191_);
lean_ctor_set(v___x_2185_, 0, v___x_2190_);
v___x_2193_ = v___x_2185_;
goto v_reusejp_2192_;
}
else
{
lean_object* v_reuseFailAlloc_2203_; 
v_reuseFailAlloc_2203_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2203_, 0, v___x_2190_);
lean_ctor_set(v_reuseFailAlloc_2203_, 1, v___x_2191_);
v___x_2193_ = v_reuseFailAlloc_2203_;
goto v_reusejp_2192_;
}
v_reusejp_2192_:
{
lean_object* v___x_2194_; lean_object* v___x_2195_; lean_object* v___x_2196_; lean_object* v___x_2197_; lean_object* v___x_2198_; lean_object* v___x_2199_; 
v___x_2194_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__1);
v___x_2195_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2195_, 0, v___x_2193_);
lean_ctor_set(v___x_2195_, 1, v___x_2194_);
v___x_2196_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2196_, 0, v___x_2195_);
lean_ctor_set(v___x_2196_, 1, v___y_2189_);
v___x_2197_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__3);
v___x_2198_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2198_, 0, v___x_2196_);
lean_ctor_set(v___x_2198_, 1, v___x_2197_);
v___x_2199_ = l_Lean_logErrorAt___at___00Lean_checkTrustEvalAsAxioms_spec__5(v_fst_2182_, v___x_2198_, v___y_2176_, v___y_2177_);
lean_dec(v_fst_2182_);
if (lean_obj_tag(v___x_2199_) == 0)
{
size_t v___x_2200_; size_t v___x_2201_; 
lean_dec_ref_known(v___x_2199_, 1);
v___x_2200_ = ((size_t)1ULL);
v___x_2201_ = lean_usize_add(v_i_2174_, v___x_2200_);
v_i_2174_ = v___x_2201_;
v_b_2175_ = v___x_2187_;
goto _start;
}
else
{
return v___x_2199_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___boxed(lean_object* v___x_2217_, lean_object* v_as_2218_, lean_object* v_sz_2219_, lean_object* v_i_2220_, lean_object* v_b_2221_, lean_object* v___y_2222_, lean_object* v___y_2223_, lean_object* v___y_2224_){
_start:
{
size_t v_sz_boxed_2225_; size_t v_i_boxed_2226_; lean_object* v_res_2227_; 
v_sz_boxed_2225_ = lean_unbox_usize(v_sz_2219_);
lean_dec(v_sz_2219_);
v_i_boxed_2226_ = lean_unbox_usize(v_i_2220_);
lean_dec(v_i_2220_);
v_res_2227_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7(v___x_2217_, v_as_2218_, v_sz_boxed_2225_, v_i_boxed_2226_, v_b_2221_, v___y_2222_, v___y_2223_);
lean_dec(v___y_2223_);
lean_dec_ref(v___y_2222_);
lean_dec_ref(v_as_2218_);
lean_dec(v___x_2217_);
return v_res_2227_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00Lean_checkTrustEvalAsAxioms_spec__3(lean_object* v___x_2228_, lean_object* v___x_2229_, lean_object* v___x_2230_, lean_object* v_as_2231_, lean_object* v_j_2232_){
_start:
{
uint8_t v___y_2238_; lean_object* v___x_2240_; uint8_t v___x_2241_; 
v___x_2240_ = lean_array_get_size(v_as_2231_);
v___x_2241_ = lean_nat_dec_lt(v_j_2232_, v___x_2240_);
if (v___x_2241_ == 0)
{
lean_object* v___x_2242_; 
lean_dec(v_j_2232_);
v___x_2242_ = lean_box(0);
return v___x_2242_;
}
else
{
lean_object* v___x_2243_; lean_object* v_fst_2244_; lean_object* v___x_2245_; uint8_t v___x_2246_; 
v___x_2243_ = lean_array_fget_borrowed(v_as_2231_, v_j_2232_);
v_fst_2244_ = lean_ctor_get(v___x_2243_, 0);
v___x_2245_ = lean_unsigned_to_nat(0u);
v___x_2246_ = lean_nat_dec_eq(v___x_2229_, v___x_2245_);
if (lean_obj_tag(v___x_2228_) == 0)
{
v___y_2238_ = v___x_2246_;
goto v___jp_2237_;
}
else
{
lean_object* v___x_2247_; uint8_t v___x_2248_; 
v___x_2247_ = l_Lean_Syntax_getPos_x3f(v_fst_2244_, v___x_2246_);
v___x_2248_ = l_instBEqOption_beq___at___00Lean_checkTrustEvalAsAxioms_spec__2(v___x_2247_, v___x_2228_);
lean_dec(v___x_2247_);
if (v___x_2248_ == 0)
{
goto v___jp_2233_;
}
else
{
lean_object* v___x_2249_; uint8_t v___x_2250_; 
v___x_2249_ = l_Lean_Syntax_getTailPos_x3f(v_fst_2244_, v___x_2246_);
v___x_2250_ = l_instBEqOption_beq___at___00Lean_checkTrustEvalAsAxioms_spec__2(v___x_2249_, v___x_2230_);
lean_dec(v___x_2249_);
v___y_2238_ = v___x_2250_;
goto v___jp_2237_;
}
}
}
v___jp_2233_:
{
lean_object* v___x_2234_; lean_object* v___x_2235_; 
v___x_2234_ = lean_unsigned_to_nat(1u);
v___x_2235_ = lean_nat_add(v_j_2232_, v___x_2234_);
lean_dec(v_j_2232_);
v_j_2232_ = v___x_2235_;
goto _start;
}
v___jp_2237_:
{
if (v___y_2238_ == 0)
{
goto v___jp_2233_;
}
else
{
lean_object* v___x_2239_; 
v___x_2239_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2239_, 0, v_j_2232_);
return v___x_2239_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00Lean_checkTrustEvalAsAxioms_spec__3___boxed(lean_object* v___x_2251_, lean_object* v___x_2252_, lean_object* v___x_2253_, lean_object* v_as_2254_, lean_object* v_j_2255_){
_start:
{
lean_object* v_res_2256_; 
v_res_2256_ = l_Array_findIdx_x3f_loop___at___00Lean_checkTrustEvalAsAxioms_spec__3(v___x_2251_, v___x_2252_, v___x_2253_, v_as_2254_, v_j_2255_);
lean_dec_ref(v_as_2254_);
lean_dec(v___x_2253_);
lean_dec(v___x_2252_);
lean_dec(v___x_2251_);
return v_res_2256_;
}
}
LEAN_EXPORT uint8_t l_List_any___at___00Lean_checkTrustEvalAsAxioms_spec__1(lean_object* v___x_2257_, lean_object* v_x_2258_){
_start:
{
if (lean_obj_tag(v_x_2258_) == 0)
{
uint8_t v___x_2259_; 
v___x_2259_ = 0;
return v___x_2259_;
}
else
{
lean_object* v_head_2260_; lean_object* v_tail_2261_; uint8_t v___x_2262_; 
v_head_2260_ = lean_ctor_get(v_x_2258_, 0);
v_tail_2261_ = lean_ctor_get(v_x_2258_, 1);
v___x_2262_ = l_Lean_Name_isPrefixOf(v___x_2257_, v_head_2260_);
if (v___x_2262_ == 0)
{
v_x_2258_ = v_tail_2261_;
goto _start;
}
else
{
return v___x_2262_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_any___at___00Lean_checkTrustEvalAsAxioms_spec__1___boxed(lean_object* v___x_2264_, lean_object* v_x_2265_){
_start:
{
uint8_t v_res_2266_; lean_object* v_r_2267_; 
v_res_2266_ = l_List_any___at___00Lean_checkTrustEvalAsAxioms_spec__1(v___x_2264_, v_x_2265_);
lean_dec(v_x_2265_);
lean_dec(v___x_2264_);
v_r_2267_ = lean_box(v_res_2266_);
return v_r_2267_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__4___redArg(lean_object* v___x_2268_, lean_object* v___x_2269_, lean_object* v___x_2270_, lean_object* v_as_2271_, size_t v_sz_2272_, size_t v_i_2273_, lean_object* v_b_2274_){
_start:
{
lean_object* v_a_2277_; uint8_t v___x_2281_; 
v___x_2281_ = lean_usize_dec_lt(v_i_2273_, v_sz_2272_);
if (v___x_2281_ == 0)
{
lean_object* v___x_2282_; 
v___x_2282_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2282_, 0, v_b_2274_);
return v___x_2282_;
}
else
{
lean_object* v_a_2283_; lean_object* v___x_2284_; 
v_a_2283_ = lean_array_uget_borrowed(v_as_2271_, v_i_2273_);
v___x_2284_ = l_Lean_nativeComputationAxiomPrefix_x3f(v_a_2283_);
if (lean_obj_tag(v___x_2284_) == 1)
{
lean_object* v_val_2285_; lean_object* v___x_2286_; uint8_t v___x_2287_; 
v_val_2285_ = lean_ctor_get(v___x_2284_, 0);
lean_inc(v_val_2285_);
lean_dec_ref_known(v___x_2284_, 1);
v___x_2286_ = l_Lean_privateToUserName(v_val_2285_);
v___x_2287_ = l_List_any___at___00Lean_checkTrustEvalAsAxioms_spec__1(v___x_2286_, v___x_2268_);
lean_dec(v___x_2286_);
if (v___x_2287_ == 0)
{
v_a_2277_ = v_b_2274_;
goto v___jp_2276_;
}
else
{
lean_object* v___x_2288_; 
v___x_2288_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___x_2269_, v_a_2283_);
if (lean_obj_tag(v___x_2288_) == 1)
{
lean_object* v_val_2289_; lean_object* v___x_2290_; uint8_t v___x_2291_; lean_object* v___x_2292_; lean_object* v___x_2293_; lean_object* v___x_2294_; 
v_val_2289_ = lean_ctor_get(v___x_2288_, 0);
lean_inc(v_val_2289_);
lean_dec_ref_known(v___x_2288_, 1);
v___x_2290_ = lean_unsigned_to_nat(0u);
v___x_2291_ = lean_nat_dec_eq(v___x_2270_, v___x_2290_);
v___x_2292_ = l_Lean_Syntax_getPos_x3f(v_val_2289_, v___x_2291_);
v___x_2293_ = l_Lean_Syntax_getTailPos_x3f(v_val_2289_, v___x_2291_);
v___x_2294_ = l_Array_findIdx_x3f_loop___at___00Lean_checkTrustEvalAsAxioms_spec__3(v___x_2292_, v___x_2270_, v___x_2293_, v_b_2274_, v___x_2290_);
lean_dec(v___x_2293_);
lean_dec(v___x_2292_);
if (lean_obj_tag(v___x_2294_) == 1)
{
lean_object* v_val_2295_; lean_object* v___x_2296_; uint8_t v___x_2297_; 
lean_dec(v_val_2289_);
v_val_2295_ = lean_ctor_get(v___x_2294_, 0);
lean_inc(v_val_2295_);
lean_dec_ref_known(v___x_2294_, 1);
v___x_2296_ = lean_array_get_size(v_b_2274_);
v___x_2297_ = lean_nat_dec_lt(v_val_2295_, v___x_2296_);
if (v___x_2297_ == 0)
{
lean_dec(v_val_2295_);
v_a_2277_ = v_b_2274_;
goto v___jp_2276_;
}
else
{
lean_object* v_v_2298_; lean_object* v_fst_2299_; lean_object* v_snd_2300_; lean_object* v___x_2302_; uint8_t v_isShared_2303_; uint8_t v_isSharedCheck_2311_; 
v_v_2298_ = lean_array_fget(v_b_2274_, v_val_2295_);
v_fst_2299_ = lean_ctor_get(v_v_2298_, 0);
v_snd_2300_ = lean_ctor_get(v_v_2298_, 1);
v_isSharedCheck_2311_ = !lean_is_exclusive(v_v_2298_);
if (v_isSharedCheck_2311_ == 0)
{
v___x_2302_ = v_v_2298_;
v_isShared_2303_ = v_isSharedCheck_2311_;
goto v_resetjp_2301_;
}
else
{
lean_inc(v_snd_2300_);
lean_inc(v_fst_2299_);
lean_dec(v_v_2298_);
v___x_2302_ = lean_box(0);
v_isShared_2303_ = v_isSharedCheck_2311_;
goto v_resetjp_2301_;
}
v_resetjp_2301_:
{
lean_object* v___x_2304_; lean_object* v_xs_x27_2305_; lean_object* v___x_2306_; lean_object* v___x_2308_; 
v___x_2304_ = lean_box(0);
v_xs_x27_2305_ = lean_array_fset(v_b_2274_, v_val_2295_, v___x_2304_);
lean_inc(v_a_2283_);
v___x_2306_ = lean_array_push(v_snd_2300_, v_a_2283_);
if (v_isShared_2303_ == 0)
{
lean_ctor_set(v___x_2302_, 1, v___x_2306_);
v___x_2308_ = v___x_2302_;
goto v_reusejp_2307_;
}
else
{
lean_object* v_reuseFailAlloc_2310_; 
v_reuseFailAlloc_2310_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2310_, 0, v_fst_2299_);
lean_ctor_set(v_reuseFailAlloc_2310_, 1, v___x_2306_);
v___x_2308_ = v_reuseFailAlloc_2310_;
goto v_reusejp_2307_;
}
v_reusejp_2307_:
{
lean_object* v___x_2309_; 
v___x_2309_ = lean_array_fset(v_xs_x27_2305_, v_val_2295_, v___x_2308_);
lean_dec(v_val_2295_);
v_a_2277_ = v___x_2309_;
goto v___jp_2276_;
}
}
}
}
else
{
lean_object* v___x_2312_; lean_object* v___x_2313_; lean_object* v___x_2314_; lean_object* v___x_2315_; lean_object* v___x_2316_; 
lean_dec(v___x_2294_);
v___x_2312_ = lean_unsigned_to_nat(1u);
v___x_2313_ = lean_mk_empty_array_with_capacity(v___x_2312_);
lean_inc(v_a_2283_);
v___x_2314_ = lean_array_push(v___x_2313_, v_a_2283_);
v___x_2315_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2315_, 0, v_val_2289_);
lean_ctor_set(v___x_2315_, 1, v___x_2314_);
v___x_2316_ = lean_array_push(v_b_2274_, v___x_2315_);
v_a_2277_ = v___x_2316_;
goto v___jp_2276_;
}
}
else
{
lean_dec(v___x_2288_);
v_a_2277_ = v_b_2274_;
goto v___jp_2276_;
}
}
}
else
{
lean_dec(v___x_2284_);
v_a_2277_ = v_b_2274_;
goto v___jp_2276_;
}
}
v___jp_2276_:
{
size_t v___x_2278_; size_t v___x_2279_; 
v___x_2278_ = ((size_t)1ULL);
v___x_2279_ = lean_usize_add(v_i_2273_, v___x_2278_);
v_i_2273_ = v___x_2279_;
v_b_2274_ = v_a_2277_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__4___redArg___boxed(lean_object* v___x_2317_, lean_object* v___x_2318_, lean_object* v___x_2319_, lean_object* v_as_2320_, lean_object* v_sz_2321_, lean_object* v_i_2322_, lean_object* v_b_2323_, lean_object* v___y_2324_){
_start:
{
size_t v_sz_boxed_2325_; size_t v_i_boxed_2326_; lean_object* v_res_2327_; 
v_sz_boxed_2325_ = lean_unbox_usize(v_sz_2321_);
lean_dec(v_sz_2321_);
v_i_boxed_2326_ = lean_unbox_usize(v_i_2322_);
lean_dec(v_i_2322_);
v_res_2327_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__4___redArg(v___x_2317_, v___x_2318_, v___x_2319_, v_as_2320_, v_sz_boxed_2325_, v_i_boxed_2326_, v_b_2323_);
lean_dec_ref(v_as_2320_);
lean_dec(v___x_2319_);
lean_dec(v___x_2318_);
lean_dec(v___x_2317_);
return v_res_2327_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_checkTrustEvalAsAxioms_spec__0(lean_object* v_a_2328_, lean_object* v_a_2329_){
_start:
{
if (lean_obj_tag(v_a_2328_) == 0)
{
lean_object* v___x_2330_; 
v___x_2330_ = l_List_reverse___redArg(v_a_2329_);
return v___x_2330_;
}
else
{
lean_object* v_head_2331_; lean_object* v_tail_2332_; lean_object* v___x_2334_; uint8_t v_isShared_2335_; uint8_t v_isSharedCheck_2342_; 
v_head_2331_ = lean_ctor_get(v_a_2328_, 0);
v_tail_2332_ = lean_ctor_get(v_a_2328_, 1);
v_isSharedCheck_2342_ = !lean_is_exclusive(v_a_2328_);
if (v_isSharedCheck_2342_ == 0)
{
v___x_2334_ = v_a_2328_;
v_isShared_2335_ = v_isSharedCheck_2342_;
goto v_resetjp_2333_;
}
else
{
lean_inc(v_tail_2332_);
lean_inc(v_head_2331_);
lean_dec(v_a_2328_);
v___x_2334_ = lean_box(0);
v_isShared_2335_ = v_isSharedCheck_2342_;
goto v_resetjp_2333_;
}
v_resetjp_2333_:
{
lean_object* v___x_2336_; lean_object* v___x_2337_; lean_object* v___x_2339_; 
v___x_2336_ = l_Lean_Name_eraseMacroScopes(v_head_2331_);
lean_dec(v_head_2331_);
v___x_2337_ = l_Lean_privateToUserName(v___x_2336_);
if (v_isShared_2335_ == 0)
{
lean_ctor_set(v___x_2334_, 1, v_a_2329_);
lean_ctor_set(v___x_2334_, 0, v___x_2337_);
v___x_2339_ = v___x_2334_;
goto v_reusejp_2338_;
}
else
{
lean_object* v_reuseFailAlloc_2341_; 
v_reuseFailAlloc_2341_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2341_, 0, v___x_2337_);
lean_ctor_set(v_reuseFailAlloc_2341_, 1, v_a_2329_);
v___x_2339_ = v_reuseFailAlloc_2341_;
goto v_reusejp_2338_;
}
v_reusejp_2338_:
{
v_a_2328_ = v_tail_2332_;
v_a_2329_ = v___x_2339_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_checkTrustEvalAsAxioms(lean_object* v_decl_2345_, lean_object* v_a_2346_, lean_object* v_a_2347_){
_start:
{
lean_object* v___x_2349_; lean_object* v___x_2350_; uint8_t v___x_2351_; 
v___x_2349_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_2346_);
v___x_2350_ = l_Lean_trustEvalAsAxioms;
v___x_2351_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v___x_2349_, v___x_2350_);
lean_dec_ref(v___x_2349_);
if (v___x_2351_ == 0)
{
lean_object* v___x_2352_; lean_object* v___x_2353_; lean_object* v___x_2354_; uint8_t v___x_2355_; 
lean_inc(v_decl_2345_);
v___x_2352_ = l_Lean_Declaration_getNativeComputationAxioms(v_decl_2345_);
v___x_2353_ = lean_array_get_size(v___x_2352_);
v___x_2354_ = lean_unsigned_to_nat(0u);
v___x_2355_ = lean_nat_dec_eq(v___x_2353_, v___x_2354_);
if (v___x_2355_ == 0)
{
lean_object* v___x_2356_; lean_object* v___x_2357_; lean_object* v_env_2358_; lean_object* v___x_2359_; lean_object* v_asyncMode_2360_; lean_object* v___x_2361_; lean_object* v___x_2362_; lean_object* v___x_2363_; lean_object* v___x_2364_; lean_object* v___x_2365_; lean_object* v___x_2366_; size_t v_sz_2367_; size_t v___x_2368_; lean_object* v___x_2369_; 
v___x_2356_ = lean_box(1);
v___x_2357_ = lean_st_ref_get(v_a_2347_);
v_env_2358_ = lean_ctor_get(v___x_2357_, 0);
lean_inc_ref(v_env_2358_);
lean_dec(v___x_2357_);
v___x_2359_ = l_Lean_nativeComputationRefExt;
v_asyncMode_2360_ = lean_ctor_get(v___x_2359_, 2);
v___x_2361_ = lean_box(0);
v___x_2362_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_2356_, v___x_2359_, v_env_2358_, v_asyncMode_2360_, v___x_2361_, v___x_2355_);
v___x_2363_ = l_Lean_Declaration_getNames(v_decl_2345_);
v___x_2364_ = lean_box(0);
v___x_2365_ = l_List_mapTR_loop___at___00Lean_checkTrustEvalAsAxioms_spec__0(v___x_2363_, v___x_2364_);
v___x_2366_ = ((lean_object*)(l_Lean_checkTrustEvalAsAxioms___closed__0));
v_sz_2367_ = lean_array_size(v___x_2352_);
v___x_2368_ = ((size_t)0ULL);
v___x_2369_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__4___redArg(v___x_2365_, v___x_2362_, v___x_2353_, v___x_2352_, v_sz_2367_, v___x_2368_, v___x_2366_);
lean_dec_ref(v___x_2352_);
lean_dec(v___x_2362_);
lean_dec(v___x_2365_);
if (lean_obj_tag(v___x_2369_) == 0)
{
lean_object* v_a_2370_; lean_object* v___x_2371_; size_t v_sz_2372_; lean_object* v___x_2373_; 
v_a_2370_ = lean_ctor_get(v___x_2369_, 0);
lean_inc(v_a_2370_);
lean_dec_ref_known(v___x_2369_, 1);
v___x_2371_ = lean_box(0);
v_sz_2372_ = lean_array_size(v_a_2370_);
v___x_2373_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7(v___x_2353_, v_a_2370_, v_sz_2372_, v___x_2368_, v___x_2371_, v_a_2346_, v_a_2347_);
lean_dec(v_a_2370_);
if (lean_obj_tag(v___x_2373_) == 0)
{
lean_object* v___x_2375_; uint8_t v_isShared_2376_; uint8_t v_isSharedCheck_2380_; 
v_isSharedCheck_2380_ = !lean_is_exclusive(v___x_2373_);
if (v_isSharedCheck_2380_ == 0)
{
lean_object* v_unused_2381_; 
v_unused_2381_ = lean_ctor_get(v___x_2373_, 0);
lean_dec(v_unused_2381_);
v___x_2375_ = v___x_2373_;
v_isShared_2376_ = v_isSharedCheck_2380_;
goto v_resetjp_2374_;
}
else
{
lean_dec(v___x_2373_);
v___x_2375_ = lean_box(0);
v_isShared_2376_ = v_isSharedCheck_2380_;
goto v_resetjp_2374_;
}
v_resetjp_2374_:
{
lean_object* v___x_2378_; 
if (v_isShared_2376_ == 0)
{
lean_ctor_set(v___x_2375_, 0, v___x_2371_);
v___x_2378_ = v___x_2375_;
goto v_reusejp_2377_;
}
else
{
lean_object* v_reuseFailAlloc_2379_; 
v_reuseFailAlloc_2379_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2379_, 0, v___x_2371_);
v___x_2378_ = v_reuseFailAlloc_2379_;
goto v_reusejp_2377_;
}
v_reusejp_2377_:
{
return v___x_2378_;
}
}
}
else
{
return v___x_2373_;
}
}
else
{
lean_object* v_a_2382_; lean_object* v___x_2384_; uint8_t v_isShared_2385_; uint8_t v_isSharedCheck_2389_; 
v_a_2382_ = lean_ctor_get(v___x_2369_, 0);
v_isSharedCheck_2389_ = !lean_is_exclusive(v___x_2369_);
if (v_isSharedCheck_2389_ == 0)
{
v___x_2384_ = v___x_2369_;
v_isShared_2385_ = v_isSharedCheck_2389_;
goto v_resetjp_2383_;
}
else
{
lean_inc(v_a_2382_);
lean_dec(v___x_2369_);
v___x_2384_ = lean_box(0);
v_isShared_2385_ = v_isSharedCheck_2389_;
goto v_resetjp_2383_;
}
v_resetjp_2383_:
{
lean_object* v___x_2387_; 
if (v_isShared_2385_ == 0)
{
v___x_2387_ = v___x_2384_;
goto v_reusejp_2386_;
}
else
{
lean_object* v_reuseFailAlloc_2388_; 
v_reuseFailAlloc_2388_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2388_, 0, v_a_2382_);
v___x_2387_ = v_reuseFailAlloc_2388_;
goto v_reusejp_2386_;
}
v_reusejp_2386_:
{
return v___x_2387_;
}
}
}
}
else
{
lean_object* v___x_2390_; lean_object* v___x_2391_; 
lean_dec_ref(v___x_2352_);
lean_dec(v_decl_2345_);
v___x_2390_ = lean_box(0);
v___x_2391_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2391_, 0, v___x_2390_);
return v___x_2391_;
}
}
else
{
lean_object* v___x_2392_; lean_object* v___x_2393_; 
lean_dec(v_decl_2345_);
v___x_2392_ = lean_box(0);
v___x_2393_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2393_, 0, v___x_2392_);
return v___x_2393_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_checkTrustEvalAsAxioms___boxed(lean_object* v_decl_2394_, lean_object* v_a_2395_, lean_object* v_a_2396_, lean_object* v_a_2397_){
_start:
{
lean_object* v_res_2398_; 
v_res_2398_ = l_Lean_checkTrustEvalAsAxioms(v_decl_2394_, v_a_2395_, v_a_2396_);
lean_dec(v_a_2396_);
lean_dec_ref(v_a_2395_);
return v_res_2398_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__4(lean_object* v___x_2399_, lean_object* v___x_2400_, lean_object* v___x_2401_, lean_object* v_as_2402_, size_t v_sz_2403_, size_t v_i_2404_, lean_object* v_b_2405_, lean_object* v___y_2406_, lean_object* v___y_2407_){
_start:
{
lean_object* v___x_2409_; 
v___x_2409_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__4___redArg(v___x_2399_, v___x_2400_, v___x_2401_, v_as_2402_, v_sz_2403_, v_i_2404_, v_b_2405_);
return v___x_2409_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__4___boxed(lean_object* v___x_2410_, lean_object* v___x_2411_, lean_object* v___x_2412_, lean_object* v_as_2413_, lean_object* v_sz_2414_, lean_object* v_i_2415_, lean_object* v_b_2416_, lean_object* v___y_2417_, lean_object* v___y_2418_, lean_object* v___y_2419_){
_start:
{
size_t v_sz_boxed_2420_; size_t v_i_boxed_2421_; lean_object* v_res_2422_; 
v_sz_boxed_2420_ = lean_unbox_usize(v_sz_2414_);
lean_dec(v_sz_2414_);
v_i_boxed_2421_ = lean_unbox_usize(v_i_2415_);
lean_dec(v_i_2415_);
v_res_2422_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__4(v___x_2410_, v___x_2411_, v___x_2412_, v_as_2413_, v_sz_boxed_2420_, v_i_boxed_2421_, v_b_2416_, v___y_2417_, v___y_2418_);
lean_dec(v___y_2418_);
lean_dec_ref(v___y_2417_);
lean_dec_ref(v_as_2413_);
lean_dec(v___x_2412_);
lean_dec(v___x_2411_);
lean_dec(v___x_2410_);
return v_res_2422_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_2472_; uint8_t v___x_2473_; lean_object* v___x_2474_; lean_object* v___x_2475_; 
v___x_2472_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_initFn___closed__1_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2_));
v___x_2473_ = 0;
v___x_2474_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_initFn___closed__20_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2_));
v___x_2475_ = l_Lean_registerTraceClass(v___x_2472_, v___x_2473_, v___x_2474_);
return v___x_2475_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2____boxed(lean_object* v_a_2476_){
_start:
{
lean_object* v_res_2477_; 
v_res_2477_ = l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2_();
return v_res_2477_;
}
}
LEAN_EXPORT lean_object* l_Lean_recordOriginalConstKind(lean_object* v_env_2478_, lean_object* v_declName_2479_, uint8_t v_kind_2480_){
_start:
{
lean_object* v___x_2481_; uint8_t v___x_2482_; lean_object* v___x_2483_; lean_object* v___x_2484_; 
v___x_2481_ = l___private_Lean_OriginalConstKind_0__Lean_privateConstKindsExt;
v___x_2482_ = 0;
v___x_2483_ = lean_box(v_kind_2480_);
v___x_2484_ = l_Lean_MapDeclarationExtension_insert___redArg(v___x_2481_, v_env_2478_, v_declName_2479_, v___x_2483_, v___x_2482_);
return v___x_2484_;
}
}
LEAN_EXPORT lean_object* l_Lean_recordOriginalConstKind___boxed(lean_object* v_env_2485_, lean_object* v_declName_2486_, lean_object* v_kind_2487_){
_start:
{
uint8_t v_kind_boxed_2488_; lean_object* v_res_2489_; 
v_kind_boxed_2488_ = lean_unbox(v_kind_2487_);
v_res_2489_ = l_Lean_recordOriginalConstKind(v_env_2485_, v_declName_2486_, v_kind_boxed_2488_);
return v_res_2489_;
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(lean_object* v_env_2490_, lean_object* v___y_2491_){
_start:
{
lean_object* v___x_2493_; lean_object* v_nextMacroScope_2494_; lean_object* v_ngen_2495_; lean_object* v_auxDeclNGen_2496_; lean_object* v_traceState_2497_; lean_object* v_recordedDeps_2498_; lean_object* v_messages_2499_; lean_object* v_infoState_2500_; lean_object* v_snapshotTasks_2501_; lean_object* v___x_2503_; uint8_t v_isShared_2504_; uint8_t v_isSharedCheck_2512_; 
v___x_2493_ = lean_st_ref_take(v___y_2491_);
v_nextMacroScope_2494_ = lean_ctor_get(v___x_2493_, 1);
v_ngen_2495_ = lean_ctor_get(v___x_2493_, 2);
v_auxDeclNGen_2496_ = lean_ctor_get(v___x_2493_, 3);
v_traceState_2497_ = lean_ctor_get(v___x_2493_, 4);
v_recordedDeps_2498_ = lean_ctor_get(v___x_2493_, 6);
v_messages_2499_ = lean_ctor_get(v___x_2493_, 7);
v_infoState_2500_ = lean_ctor_get(v___x_2493_, 8);
v_snapshotTasks_2501_ = lean_ctor_get(v___x_2493_, 9);
v_isSharedCheck_2512_ = !lean_is_exclusive(v___x_2493_);
if (v_isSharedCheck_2512_ == 0)
{
lean_object* v_unused_2513_; lean_object* v_unused_2514_; 
v_unused_2513_ = lean_ctor_get(v___x_2493_, 5);
lean_dec(v_unused_2513_);
v_unused_2514_ = lean_ctor_get(v___x_2493_, 0);
lean_dec(v_unused_2514_);
v___x_2503_ = v___x_2493_;
v_isShared_2504_ = v_isSharedCheck_2512_;
goto v_resetjp_2502_;
}
else
{
lean_inc(v_snapshotTasks_2501_);
lean_inc(v_infoState_2500_);
lean_inc(v_messages_2499_);
lean_inc(v_recordedDeps_2498_);
lean_inc(v_traceState_2497_);
lean_inc(v_auxDeclNGen_2496_);
lean_inc(v_ngen_2495_);
lean_inc(v_nextMacroScope_2494_);
lean_dec(v___x_2493_);
v___x_2503_ = lean_box(0);
v_isShared_2504_ = v_isSharedCheck_2512_;
goto v_resetjp_2502_;
}
v_resetjp_2502_:
{
lean_object* v___x_2505_; lean_object* v___x_2506_; lean_object* v___x_2508_; 
v___x_2505_ = lean_box(0);
v___x_2506_ = lean_obj_once(&l_Lean_snapshotEnvLinterOptions___closed__2, &l_Lean_snapshotEnvLinterOptions___closed__2_once, _init_l_Lean_snapshotEnvLinterOptions___closed__2);
if (v_isShared_2504_ == 0)
{
lean_ctor_set(v___x_2503_, 5, v___x_2506_);
lean_ctor_set(v___x_2503_, 0, v_env_2490_);
v___x_2508_ = v___x_2503_;
goto v_reusejp_2507_;
}
else
{
lean_object* v_reuseFailAlloc_2511_; 
v_reuseFailAlloc_2511_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2511_, 0, v_env_2490_);
lean_ctor_set(v_reuseFailAlloc_2511_, 1, v_nextMacroScope_2494_);
lean_ctor_set(v_reuseFailAlloc_2511_, 2, v_ngen_2495_);
lean_ctor_set(v_reuseFailAlloc_2511_, 3, v_auxDeclNGen_2496_);
lean_ctor_set(v_reuseFailAlloc_2511_, 4, v_traceState_2497_);
lean_ctor_set(v_reuseFailAlloc_2511_, 5, v___x_2506_);
lean_ctor_set(v_reuseFailAlloc_2511_, 6, v_recordedDeps_2498_);
lean_ctor_set(v_reuseFailAlloc_2511_, 7, v_messages_2499_);
lean_ctor_set(v_reuseFailAlloc_2511_, 8, v_infoState_2500_);
lean_ctor_set(v_reuseFailAlloc_2511_, 9, v_snapshotTasks_2501_);
v___x_2508_ = v_reuseFailAlloc_2511_;
goto v_reusejp_2507_;
}
v_reusejp_2507_:
{
lean_object* v___x_2509_; lean_object* v___x_2510_; 
v___x_2509_ = lean_st_ref_put(v___y_2491_, v___x_2508_);
v___x_2510_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2510_, 0, v___x_2505_);
return v___x_2510_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg___boxed(lean_object* v_env_2515_, lean_object* v___y_2516_, lean_object* v___y_2517_){
_start:
{
lean_object* v_res_2518_; 
v_res_2518_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v_env_2515_, v___y_2516_);
lean_dec(v___y_2516_);
return v_res_2518_;
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1(lean_object* v_env_2519_, lean_object* v___y_2520_, lean_object* v___y_2521_){
_start:
{
lean_object* v___x_2523_; 
v___x_2523_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v_env_2519_, v___y_2521_);
return v___x_2523_;
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___boxed(lean_object* v_env_2524_, lean_object* v___y_2525_, lean_object* v___y_2526_, lean_object* v___y_2527_){
_start:
{
lean_object* v_res_2528_; 
v_res_2528_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1(v_env_2524_, v___y_2525_, v___y_2526_);
lean_dec(v___y_2526_);
lean_dec_ref(v___y_2525_);
return v_res_2528_;
}
}
static lean_object* _init_l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_2529_; lean_object* v___x_2530_; lean_object* v___x_2531_; 
v___x_2529_ = lean_box(0);
v___x_2530_ = l_Lean_interruptExceptionId;
v___x_2531_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2531_, 0, v___x_2530_);
lean_ctor_set(v___x_2531_, 1, v___x_2529_);
return v___x_2531_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3___redArg(){
_start:
{
lean_object* v___x_2533_; lean_object* v___x_2534_; 
v___x_2533_ = lean_obj_once(&l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3___redArg___closed__0, &l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3___redArg___closed__0_once, _init_l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3___redArg___closed__0);
v___x_2534_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2534_, 0, v___x_2533_);
return v___x_2534_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3___redArg___boxed(lean_object* v___y_2535_){
_start:
{
lean_object* v_res_2536_; 
v_res_2536_ = l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3___redArg();
return v_res_2536_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__2___redArg(lean_object* v_msg_2537_, lean_object* v___y_2538_, lean_object* v___y_2539_){
_start:
{
lean_object* v_ref_2541_; lean_object* v___x_2542_; lean_object* v_a_2543_; lean_object* v___x_2545_; uint8_t v_isShared_2546_; uint8_t v_isSharedCheck_2551_; 
v_ref_2541_ = lean_ctor_get(v___y_2538_, 2);
v___x_2542_ = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15(v_msg_2537_, v___y_2538_, v___y_2539_);
v_a_2543_ = lean_ctor_get(v___x_2542_, 0);
v_isSharedCheck_2551_ = !lean_is_exclusive(v___x_2542_);
if (v_isSharedCheck_2551_ == 0)
{
v___x_2545_ = v___x_2542_;
v_isShared_2546_ = v_isSharedCheck_2551_;
goto v_resetjp_2544_;
}
else
{
lean_inc(v_a_2543_);
lean_dec(v___x_2542_);
v___x_2545_ = lean_box(0);
v_isShared_2546_ = v_isSharedCheck_2551_;
goto v_resetjp_2544_;
}
v_resetjp_2544_:
{
lean_object* v___x_2547_; lean_object* v___x_2549_; 
lean_inc(v_ref_2541_);
v___x_2547_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2547_, 0, v_ref_2541_);
lean_ctor_set(v___x_2547_, 1, v_a_2543_);
if (v_isShared_2546_ == 0)
{
lean_ctor_set_tag(v___x_2545_, 1);
lean_ctor_set(v___x_2545_, 0, v___x_2547_);
v___x_2549_ = v___x_2545_;
goto v_reusejp_2548_;
}
else
{
lean_object* v_reuseFailAlloc_2550_; 
v_reuseFailAlloc_2550_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2550_, 0, v___x_2547_);
v___x_2549_ = v_reuseFailAlloc_2550_;
goto v_reusejp_2548_;
}
v_reusejp_2548_:
{
return v___x_2549_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_msg_2552_, lean_object* v___y_2553_, lean_object* v___y_2554_, lean_object* v___y_2555_){
_start:
{
lean_object* v_res_2556_; 
v_res_2556_ = l_Lean_throwError___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__2___redArg(v_msg_2552_, v___y_2553_, v___y_2554_);
lean_dec(v___y_2554_);
lean_dec_ref(v___y_2553_);
return v_res_2556_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0___redArg(lean_object* v_ex_2557_, lean_object* v___y_2558_, lean_object* v___y_2559_){
_start:
{
lean_object* v___y_2562_; lean_object* v___y_2563_; 
if (lean_obj_tag(v_ex_2557_) == 16)
{
lean_object* v___x_2567_; lean_object* v_a_2568_; lean_object* v___x_2570_; uint8_t v_isShared_2571_; uint8_t v_isSharedCheck_2575_; 
v___x_2567_ = l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3___redArg();
v_a_2568_ = lean_ctor_get(v___x_2567_, 0);
v_isSharedCheck_2575_ = !lean_is_exclusive(v___x_2567_);
if (v_isSharedCheck_2575_ == 0)
{
v___x_2570_ = v___x_2567_;
v_isShared_2571_ = v_isSharedCheck_2575_;
goto v_resetjp_2569_;
}
else
{
lean_inc(v_a_2568_);
lean_dec(v___x_2567_);
v___x_2570_ = lean_box(0);
v_isShared_2571_ = v_isSharedCheck_2575_;
goto v_resetjp_2569_;
}
v_resetjp_2569_:
{
lean_object* v___x_2573_; 
if (v_isShared_2571_ == 0)
{
v___x_2573_ = v___x_2570_;
goto v_reusejp_2572_;
}
else
{
lean_object* v_reuseFailAlloc_2574_; 
v_reuseFailAlloc_2574_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2574_, 0, v_a_2568_);
v___x_2573_ = v_reuseFailAlloc_2574_;
goto v_reusejp_2572_;
}
v_reusejp_2572_:
{
return v___x_2573_;
}
}
}
else
{
v___y_2562_ = v___y_2558_;
v___y_2563_ = v___y_2559_;
goto v___jp_2561_;
}
v___jp_2561_:
{
lean_object* v___x_2564_; lean_object* v___x_2565_; lean_object* v___x_2566_; 
v___x_2564_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_2562_);
v___x_2565_ = l_Lean_Kernel_Exception_toMessageData(v_ex_2557_, v___x_2564_);
v___x_2566_ = l_Lean_throwError___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__2___redArg(v___x_2565_, v___y_2562_, v___y_2563_);
return v___x_2566_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0___redArg___boxed(lean_object* v_ex_2576_, lean_object* v___y_2577_, lean_object* v___y_2578_, lean_object* v___y_2579_){
_start:
{
lean_object* v_res_2580_; 
v_res_2580_ = l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0___redArg(v_ex_2576_, v___y_2577_, v___y_2578_);
lean_dec(v___y_2578_);
lean_dec_ref(v___y_2577_);
return v_res_2580_;
}
}
LEAN_EXPORT lean_object* l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___redArg(lean_object* v_x_2581_, lean_object* v___y_2582_, lean_object* v___y_2583_){
_start:
{
if (lean_obj_tag(v_x_2581_) == 0)
{
lean_object* v_a_2585_; lean_object* v___x_2586_; 
v_a_2585_ = lean_ctor_get(v_x_2581_, 0);
lean_inc(v_a_2585_);
lean_dec_ref_known(v_x_2581_, 1);
v___x_2586_ = l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0___redArg(v_a_2585_, v___y_2582_, v___y_2583_);
return v___x_2586_;
}
else
{
lean_object* v_a_2587_; lean_object* v___x_2589_; uint8_t v_isShared_2590_; uint8_t v_isSharedCheck_2594_; 
v_a_2587_ = lean_ctor_get(v_x_2581_, 0);
v_isSharedCheck_2594_ = !lean_is_exclusive(v_x_2581_);
if (v_isSharedCheck_2594_ == 0)
{
v___x_2589_ = v_x_2581_;
v_isShared_2590_ = v_isSharedCheck_2594_;
goto v_resetjp_2588_;
}
else
{
lean_inc(v_a_2587_);
lean_dec(v_x_2581_);
v___x_2589_ = lean_box(0);
v_isShared_2590_ = v_isSharedCheck_2594_;
goto v_resetjp_2588_;
}
v_resetjp_2588_:
{
lean_object* v___x_2592_; 
if (v_isShared_2590_ == 0)
{
lean_ctor_set_tag(v___x_2589_, 0);
v___x_2592_ = v___x_2589_;
goto v_reusejp_2591_;
}
else
{
lean_object* v_reuseFailAlloc_2593_; 
v_reuseFailAlloc_2593_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2593_, 0, v_a_2587_);
v___x_2592_ = v_reuseFailAlloc_2593_;
goto v_reusejp_2591_;
}
v_reusejp_2591_:
{
return v___x_2592_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___redArg___boxed(lean_object* v_x_2595_, lean_object* v___y_2596_, lean_object* v___y_2597_, lean_object* v___y_2598_){
_start:
{
lean_object* v_res_2599_; 
v_res_2599_ = l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___redArg(v_x_2595_, v___y_2596_, v___y_2597_);
lean_dec(v___y_2597_);
lean_dec_ref(v___y_2596_);
return v_res_2599_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__3(void){
_start:
{
lean_object* v___x_2606_; lean_object* v___x_2607_; 
v___x_2606_ = lean_unsigned_to_nat(1u);
v___x_2607_ = l_Lean_Level_ofNat(v___x_2606_);
return v___x_2607_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__4(void){
_start:
{
lean_object* v___x_2608_; lean_object* v___x_2609_; lean_object* v___x_2610_; 
v___x_2608_ = lean_box(0);
v___x_2609_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__3, &l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__3_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__3);
v___x_2610_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2610_, 0, v___x_2609_);
lean_ctor_set(v___x_2610_, 1, v___x_2608_);
return v___x_2610_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__5(void){
_start:
{
lean_object* v___x_2611_; lean_object* v___x_2612_; lean_object* v___x_2613_; 
v___x_2611_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__4, &l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__4_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__4);
v___x_2612_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__2));
v___x_2613_ = l_Lean_mkConst(v___x_2612_, v___x_2611_);
return v___x_2613_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__6(void){
_start:
{
lean_object* v___x_2614_; lean_object* v___x_2615_; 
v___x_2614_ = lean_unsigned_to_nat(0u);
v___x_2615_ = l_Lean_Level_ofNat(v___x_2614_);
return v___x_2615_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__7(void){
_start:
{
lean_object* v___x_2616_; lean_object* v___x_2617_; 
v___x_2616_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__6, &l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__6_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__6);
v___x_2617_ = l_Lean_mkSort(v___x_2616_);
return v___x_2617_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__11(void){
_start:
{
lean_object* v___x_2623_; lean_object* v___x_2624_; lean_object* v___x_2625_; 
v___x_2623_ = lean_box(0);
v___x_2624_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__10));
v___x_2625_ = l_Lean_mkConst(v___x_2624_, v___x_2623_);
return v___x_2625_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__12(void){
_start:
{
lean_object* v___x_2626_; lean_object* v___x_2627_; lean_object* v___x_2628_; lean_object* v___x_2629_; 
v___x_2626_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__11, &l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__11_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__11);
v___x_2627_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__7, &l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__7_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__7);
v___x_2628_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__5, &l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__5_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__5);
v___x_2629_ = l_Lean_mkAppB(v___x_2628_, v___x_2627_, v___x_2626_);
return v___x_2629_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg(lean_object* v_as_x27_2635_, lean_object* v_b_2636_, lean_object* v___y_2637_, lean_object* v___y_2638_){
_start:
{
if (lean_obj_tag(v_as_x27_2635_) == 0)
{
lean_object* v___x_2640_; 
v___x_2640_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2640_, 0, v_b_2636_);
return v___x_2640_;
}
else
{
lean_object* v_head_2641_; lean_object* v_tail_2642_; lean_object* v___x_2643_; lean_object* v_a_2645_; lean_object* v___x_2651_; lean_object* v___x_2652_; lean_object* v___x_2653_; uint8_t v___x_2654_; lean_object* v___x_2655_; lean_object* v___x_2656_; lean_object* v___x_2657_; lean_object* v_toCold_2658_; lean_object* v_env_2659_; lean_object* v_cancelTk_x3f_2660_; lean_object* v___x_2661_; lean_object* v___x_2662_; lean_object* v___x_2663_; 
lean_dec_ref(v_b_2636_);
v_head_2641_ = lean_ctor_get(v_as_x27_2635_, 0);
v_tail_2642_ = lean_ctor_get(v_as_x27_2635_, 1);
v___x_2643_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__0));
v___x_2651_ = lean_box(0);
v___x_2652_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__12, &l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__12_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__12);
lean_inc(v_head_2641_);
v___x_2653_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2653_, 0, v_head_2641_);
lean_ctor_set(v___x_2653_, 1, v___x_2651_);
lean_ctor_set(v___x_2653_, 2, v___x_2652_);
v___x_2654_ = 0;
v___x_2655_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2655_, 0, v___x_2653_);
lean_ctor_set_uint8(v___x_2655_, sizeof(void*)*1, v___x_2654_);
v___x_2656_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2656_, 0, v___x_2655_);
v___x_2657_ = lean_st_ref_get(v___y_2638_);
v_toCold_2658_ = lean_ctor_get(v___y_2637_, 0);
v_env_2659_ = lean_ctor_get(v___x_2657_, 0);
lean_inc_ref(v_env_2659_);
lean_dec(v___x_2657_);
v_cancelTk_x3f_2660_ = lean_ctor_get(v_toCold_2658_, 10);
v___x_2661_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_2637_);
v___x_2662_ = l___private_Lean_AddDecl_0__Lean_Environment_addDeclAux(v_env_2659_, v___x_2661_, v___x_2656_, v_cancelTk_x3f_2660_);
lean_dec_ref_known(v___x_2656_, 1);
lean_dec_ref(v___x_2661_);
v___x_2663_ = l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___redArg(v___x_2662_, v___y_2637_, v___y_2638_);
if (lean_obj_tag(v___x_2663_) == 0)
{
lean_object* v_a_2664_; lean_object* v___x_2665_; lean_object* v___x_2667_; uint8_t v_isShared_2668_; uint8_t v_isSharedCheck_2673_; 
v_a_2664_ = lean_ctor_get(v___x_2663_, 0);
lean_inc(v_a_2664_);
lean_dec_ref_known(v___x_2663_, 1);
v___x_2665_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v_a_2664_, v___y_2638_);
v_isSharedCheck_2673_ = !lean_is_exclusive(v___x_2665_);
if (v_isSharedCheck_2673_ == 0)
{
lean_object* v_unused_2674_; 
v_unused_2674_ = lean_ctor_get(v___x_2665_, 0);
lean_dec(v_unused_2674_);
v___x_2667_ = v___x_2665_;
v_isShared_2668_ = v_isSharedCheck_2673_;
goto v_resetjp_2666_;
}
else
{
lean_dec(v___x_2665_);
v___x_2667_ = lean_box(0);
v_isShared_2668_ = v_isSharedCheck_2673_;
goto v_resetjp_2666_;
}
v_resetjp_2666_:
{
lean_object* v___x_2669_; lean_object* v___x_2671_; 
v___x_2669_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__14));
if (v_isShared_2668_ == 0)
{
lean_ctor_set(v___x_2667_, 0, v___x_2669_);
v___x_2671_ = v___x_2667_;
goto v_reusejp_2670_;
}
else
{
lean_object* v_reuseFailAlloc_2672_; 
v_reuseFailAlloc_2672_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2672_, 0, v___x_2669_);
v___x_2671_ = v_reuseFailAlloc_2672_;
goto v_reusejp_2670_;
}
v_reusejp_2670_:
{
return v___x_2671_;
}
}
}
else
{
lean_object* v_a_2675_; 
v_a_2675_ = lean_ctor_get(v___x_2663_, 0);
lean_inc(v_a_2675_);
lean_dec_ref_known(v___x_2663_, 1);
v_a_2645_ = v_a_2675_;
goto v___jp_2644_;
}
v___jp_2644_:
{
uint8_t v___x_2646_; 
v___x_2646_ = l_Lean_Exception_isInterrupt(v_a_2645_);
if (v___x_2646_ == 0)
{
uint8_t v___x_2647_; 
lean_inc_ref(v_a_2645_);
v___x_2647_ = l_Lean_Exception_isRuntime(v_a_2645_);
if (v___x_2647_ == 0)
{
lean_dec_ref(v_a_2645_);
v_as_x27_2635_ = v_tail_2642_;
v_b_2636_ = v___x_2643_;
goto _start;
}
else
{
lean_object* v___x_2649_; 
v___x_2649_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2649_, 0, v_a_2645_);
return v___x_2649_;
}
}
else
{
lean_object* v___x_2650_; 
v___x_2650_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2650_, 0, v_a_2645_);
return v___x_2650_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___boxed(lean_object* v_as_x27_2676_, lean_object* v_b_2677_, lean_object* v___y_2678_, lean_object* v___y_2679_, lean_object* v___y_2680_){
_start:
{
lean_object* v_res_2681_; 
v_res_2681_ = l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg(v_as_x27_2676_, v_b_2677_, v___y_2678_, v___y_2679_);
lean_dec(v___y_2679_);
lean_dec_ref(v___y_2678_);
lean_dec(v_as_x27_2676_);
return v_res_2681_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom(lean_object* v_decl_2682_, lean_object* v_a_2683_, lean_object* v_a_2684_){
_start:
{
lean_object* v___y_2687_; lean_object* v___y_2688_; lean_object* v_a_2715_; lean_object* v_a_2721_; 
switch(lean_obj_tag(v_decl_2682_))
{
case 1:
{
lean_object* v_val_2726_; lean_object* v_toConstantVal_2727_; uint8_t v___x_2728_; lean_object* v___x_2729_; lean_object* v_fallbackDecl_2730_; lean_object* v___x_2731_; lean_object* v_toCold_2732_; lean_object* v_env_2733_; lean_object* v_cancelTk_x3f_2734_; lean_object* v___x_2735_; lean_object* v___x_2736_; lean_object* v___x_2737_; 
v_val_2726_ = lean_ctor_get(v_decl_2682_, 0);
v_toConstantVal_2727_ = lean_ctor_get(v_val_2726_, 0);
v___x_2728_ = 0;
lean_inc_ref(v_toConstantVal_2727_);
v___x_2729_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2729_, 0, v_toConstantVal_2727_);
lean_ctor_set_uint8(v___x_2729_, sizeof(void*)*1, v___x_2728_);
v_fallbackDecl_2730_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_fallbackDecl_2730_, 0, v___x_2729_);
v___x_2731_ = lean_st_ref_get(v_a_2684_);
v_toCold_2732_ = lean_ctor_get(v_a_2683_, 0);
v_env_2733_ = lean_ctor_get(v___x_2731_, 0);
lean_inc_ref(v_env_2733_);
lean_dec(v___x_2731_);
v_cancelTk_x3f_2734_ = lean_ctor_get(v_toCold_2732_, 10);
v___x_2735_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_2683_);
v___x_2736_ = l___private_Lean_AddDecl_0__Lean_Environment_addDeclAux(v_env_2733_, v___x_2735_, v_fallbackDecl_2730_, v_cancelTk_x3f_2734_);
lean_dec_ref_known(v_fallbackDecl_2730_, 1);
lean_dec_ref(v___x_2735_);
v___x_2737_ = l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___redArg(v___x_2736_, v_a_2683_, v_a_2684_);
if (lean_obj_tag(v___x_2737_) == 0)
{
lean_object* v_a_2738_; lean_object* v___x_2739_; lean_object* v___x_2741_; uint8_t v_isShared_2742_; uint8_t v_isSharedCheck_2747_; 
lean_dec_ref_known(v_decl_2682_, 1);
v_a_2738_ = lean_ctor_get(v___x_2737_, 0);
lean_inc(v_a_2738_);
lean_dec_ref_known(v___x_2737_, 1);
v___x_2739_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v_a_2738_, v_a_2684_);
v_isSharedCheck_2747_ = !lean_is_exclusive(v___x_2739_);
if (v_isSharedCheck_2747_ == 0)
{
lean_object* v_unused_2748_; 
v_unused_2748_ = lean_ctor_get(v___x_2739_, 0);
lean_dec(v_unused_2748_);
v___x_2741_ = v___x_2739_;
v_isShared_2742_ = v_isSharedCheck_2747_;
goto v_resetjp_2740_;
}
else
{
lean_dec(v___x_2739_);
v___x_2741_ = lean_box(0);
v_isShared_2742_ = v_isSharedCheck_2747_;
goto v_resetjp_2740_;
}
v_resetjp_2740_:
{
lean_object* v___x_2743_; lean_object* v___x_2745_; 
v___x_2743_ = lean_box(0);
if (v_isShared_2742_ == 0)
{
lean_ctor_set(v___x_2741_, 0, v___x_2743_);
v___x_2745_ = v___x_2741_;
goto v_reusejp_2744_;
}
else
{
lean_object* v_reuseFailAlloc_2746_; 
v_reuseFailAlloc_2746_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2746_, 0, v___x_2743_);
v___x_2745_ = v_reuseFailAlloc_2746_;
goto v_reusejp_2744_;
}
v_reusejp_2744_:
{
return v___x_2745_;
}
}
}
else
{
lean_object* v_a_2749_; 
v_a_2749_ = lean_ctor_get(v___x_2737_, 0);
lean_inc(v_a_2749_);
lean_dec_ref_known(v___x_2737_, 1);
v_a_2715_ = v_a_2749_;
goto v___jp_2714_;
}
}
case 2:
{
lean_object* v_val_2750_; lean_object* v_toConstantVal_2751_; uint8_t v___x_2752_; lean_object* v___x_2753_; lean_object* v_fallbackDecl_2754_; lean_object* v___x_2755_; lean_object* v_toCold_2756_; lean_object* v_env_2757_; lean_object* v_cancelTk_x3f_2758_; lean_object* v___x_2759_; lean_object* v___x_2760_; lean_object* v___x_2761_; 
v_val_2750_ = lean_ctor_get(v_decl_2682_, 0);
v_toConstantVal_2751_ = lean_ctor_get(v_val_2750_, 0);
v___x_2752_ = 0;
lean_inc_ref(v_toConstantVal_2751_);
v___x_2753_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2753_, 0, v_toConstantVal_2751_);
lean_ctor_set_uint8(v___x_2753_, sizeof(void*)*1, v___x_2752_);
v_fallbackDecl_2754_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_fallbackDecl_2754_, 0, v___x_2753_);
v___x_2755_ = lean_st_ref_get(v_a_2684_);
v_toCold_2756_ = lean_ctor_get(v_a_2683_, 0);
v_env_2757_ = lean_ctor_get(v___x_2755_, 0);
lean_inc_ref(v_env_2757_);
lean_dec(v___x_2755_);
v_cancelTk_x3f_2758_ = lean_ctor_get(v_toCold_2756_, 10);
v___x_2759_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_2683_);
v___x_2760_ = l___private_Lean_AddDecl_0__Lean_Environment_addDeclAux(v_env_2757_, v___x_2759_, v_fallbackDecl_2754_, v_cancelTk_x3f_2758_);
lean_dec_ref_known(v_fallbackDecl_2754_, 1);
lean_dec_ref(v___x_2759_);
v___x_2761_ = l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___redArg(v___x_2760_, v_a_2683_, v_a_2684_);
if (lean_obj_tag(v___x_2761_) == 0)
{
lean_object* v_a_2762_; lean_object* v___x_2763_; lean_object* v___x_2765_; uint8_t v_isShared_2766_; uint8_t v_isSharedCheck_2771_; 
lean_dec_ref_known(v_decl_2682_, 1);
v_a_2762_ = lean_ctor_get(v___x_2761_, 0);
lean_inc(v_a_2762_);
lean_dec_ref_known(v___x_2761_, 1);
v___x_2763_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v_a_2762_, v_a_2684_);
v_isSharedCheck_2771_ = !lean_is_exclusive(v___x_2763_);
if (v_isSharedCheck_2771_ == 0)
{
lean_object* v_unused_2772_; 
v_unused_2772_ = lean_ctor_get(v___x_2763_, 0);
lean_dec(v_unused_2772_);
v___x_2765_ = v___x_2763_;
v_isShared_2766_ = v_isSharedCheck_2771_;
goto v_resetjp_2764_;
}
else
{
lean_dec(v___x_2763_);
v___x_2765_ = lean_box(0);
v_isShared_2766_ = v_isSharedCheck_2771_;
goto v_resetjp_2764_;
}
v_resetjp_2764_:
{
lean_object* v___x_2767_; lean_object* v___x_2769_; 
v___x_2767_ = lean_box(0);
if (v_isShared_2766_ == 0)
{
lean_ctor_set(v___x_2765_, 0, v___x_2767_);
v___x_2769_ = v___x_2765_;
goto v_reusejp_2768_;
}
else
{
lean_object* v_reuseFailAlloc_2770_; 
v_reuseFailAlloc_2770_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2770_, 0, v___x_2767_);
v___x_2769_ = v_reuseFailAlloc_2770_;
goto v_reusejp_2768_;
}
v_reusejp_2768_:
{
return v___x_2769_;
}
}
}
else
{
lean_object* v_a_2773_; 
v_a_2773_ = lean_ctor_get(v___x_2761_, 0);
lean_inc(v_a_2773_);
lean_dec_ref_known(v___x_2761_, 1);
v_a_2721_ = v_a_2773_;
goto v___jp_2720_;
}
}
default: 
{
v___y_2687_ = v_a_2683_;
v___y_2688_ = v_a_2684_;
goto v___jp_2686_;
}
}
v___jp_2686_:
{
lean_object* v___x_2689_; lean_object* v___x_2690_; lean_object* v___x_2691_; lean_object* v___x_2692_; 
v___x_2689_ = l_Lean_Declaration_getNames(v_decl_2682_);
v___x_2690_ = lean_box(0);
v___x_2691_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__0));
v___x_2692_ = l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg(v___x_2689_, v___x_2691_, v___y_2687_, v___y_2688_);
lean_dec(v___x_2689_);
if (lean_obj_tag(v___x_2692_) == 0)
{
lean_object* v_a_2693_; lean_object* v___x_2695_; uint8_t v_isShared_2696_; uint8_t v_isSharedCheck_2705_; 
v_a_2693_ = lean_ctor_get(v___x_2692_, 0);
v_isSharedCheck_2705_ = !lean_is_exclusive(v___x_2692_);
if (v_isSharedCheck_2705_ == 0)
{
v___x_2695_ = v___x_2692_;
v_isShared_2696_ = v_isSharedCheck_2705_;
goto v_resetjp_2694_;
}
else
{
lean_inc(v_a_2693_);
lean_dec(v___x_2692_);
v___x_2695_ = lean_box(0);
v_isShared_2696_ = v_isSharedCheck_2705_;
goto v_resetjp_2694_;
}
v_resetjp_2694_:
{
lean_object* v_fst_2697_; 
v_fst_2697_ = lean_ctor_get(v_a_2693_, 0);
lean_inc(v_fst_2697_);
lean_dec(v_a_2693_);
if (lean_obj_tag(v_fst_2697_) == 0)
{
lean_object* v___x_2699_; 
if (v_isShared_2696_ == 0)
{
lean_ctor_set(v___x_2695_, 0, v___x_2690_);
v___x_2699_ = v___x_2695_;
goto v_reusejp_2698_;
}
else
{
lean_object* v_reuseFailAlloc_2700_; 
v_reuseFailAlloc_2700_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2700_, 0, v___x_2690_);
v___x_2699_ = v_reuseFailAlloc_2700_;
goto v_reusejp_2698_;
}
v_reusejp_2698_:
{
return v___x_2699_;
}
}
else
{
lean_object* v_val_2701_; lean_object* v___x_2703_; 
v_val_2701_ = lean_ctor_get(v_fst_2697_, 0);
lean_inc(v_val_2701_);
lean_dec_ref_known(v_fst_2697_, 1);
if (v_isShared_2696_ == 0)
{
lean_ctor_set(v___x_2695_, 0, v_val_2701_);
v___x_2703_ = v___x_2695_;
goto v_reusejp_2702_;
}
else
{
lean_object* v_reuseFailAlloc_2704_; 
v_reuseFailAlloc_2704_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2704_, 0, v_val_2701_);
v___x_2703_ = v_reuseFailAlloc_2704_;
goto v_reusejp_2702_;
}
v_reusejp_2702_:
{
return v___x_2703_;
}
}
}
}
else
{
lean_object* v_a_2706_; lean_object* v___x_2708_; uint8_t v_isShared_2709_; uint8_t v_isSharedCheck_2713_; 
v_a_2706_ = lean_ctor_get(v___x_2692_, 0);
v_isSharedCheck_2713_ = !lean_is_exclusive(v___x_2692_);
if (v_isSharedCheck_2713_ == 0)
{
v___x_2708_ = v___x_2692_;
v_isShared_2709_ = v_isSharedCheck_2713_;
goto v_resetjp_2707_;
}
else
{
lean_inc(v_a_2706_);
lean_dec(v___x_2692_);
v___x_2708_ = lean_box(0);
v_isShared_2709_ = v_isSharedCheck_2713_;
goto v_resetjp_2707_;
}
v_resetjp_2707_:
{
lean_object* v___x_2711_; 
if (v_isShared_2709_ == 0)
{
v___x_2711_ = v___x_2708_;
goto v_reusejp_2710_;
}
else
{
lean_object* v_reuseFailAlloc_2712_; 
v_reuseFailAlloc_2712_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2712_, 0, v_a_2706_);
v___x_2711_ = v_reuseFailAlloc_2712_;
goto v_reusejp_2710_;
}
v_reusejp_2710_:
{
return v___x_2711_;
}
}
}
}
v___jp_2714_:
{
uint8_t v___x_2716_; 
v___x_2716_ = l_Lean_Exception_isInterrupt(v_a_2715_);
if (v___x_2716_ == 0)
{
uint8_t v___x_2717_; 
lean_inc_ref(v_a_2715_);
v___x_2717_ = l_Lean_Exception_isRuntime(v_a_2715_);
if (v___x_2717_ == 0)
{
lean_dec_ref(v_a_2715_);
v___y_2687_ = v_a_2683_;
v___y_2688_ = v_a_2684_;
goto v___jp_2686_;
}
else
{
lean_object* v___x_2718_; 
lean_dec(v_decl_2682_);
v___x_2718_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2718_, 0, v_a_2715_);
return v___x_2718_;
}
}
else
{
lean_object* v___x_2719_; 
lean_dec(v_decl_2682_);
v___x_2719_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2719_, 0, v_a_2715_);
return v___x_2719_;
}
}
v___jp_2720_:
{
uint8_t v___x_2722_; 
v___x_2722_ = l_Lean_Exception_isInterrupt(v_a_2721_);
if (v___x_2722_ == 0)
{
uint8_t v___x_2723_; 
lean_inc_ref(v_a_2721_);
v___x_2723_ = l_Lean_Exception_isRuntime(v_a_2721_);
if (v___x_2723_ == 0)
{
lean_dec_ref(v_a_2721_);
v___y_2687_ = v_a_2683_;
v___y_2688_ = v_a_2684_;
goto v___jp_2686_;
}
else
{
lean_object* v___x_2724_; 
lean_dec(v_decl_2682_);
v___x_2724_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2724_, 0, v_a_2721_);
return v___x_2724_;
}
}
else
{
lean_object* v___x_2725_; 
lean_dec(v_decl_2682_);
v___x_2725_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2725_, 0, v_a_2721_);
return v___x_2725_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom___boxed(lean_object* v_decl_2774_, lean_object* v_a_2775_, lean_object* v_a_2776_, lean_object* v_a_2777_){
_start:
{
lean_object* v_res_2778_; 
v_res_2778_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom(v_decl_2774_, v_a_2775_, v_a_2776_);
lean_dec(v_a_2776_);
lean_dec_ref(v_a_2775_);
return v_res_2778_;
}
}
LEAN_EXPORT lean_object* l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0(lean_object* v_00_u03b1_2779_, lean_object* v_x_2780_, lean_object* v___y_2781_, lean_object* v___y_2782_){
_start:
{
lean_object* v___x_2784_; 
v___x_2784_ = l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___redArg(v_x_2780_, v___y_2781_, v___y_2782_);
return v___x_2784_;
}
}
LEAN_EXPORT lean_object* l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___boxed(lean_object* v_00_u03b1_2785_, lean_object* v_x_2786_, lean_object* v___y_2787_, lean_object* v___y_2788_, lean_object* v___y_2789_){
_start:
{
lean_object* v_res_2790_; 
v_res_2790_ = l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0(v_00_u03b1_2785_, v_x_2786_, v___y_2787_, v___y_2788_);
lean_dec(v___y_2788_);
lean_dec_ref(v___y_2787_);
return v_res_2790_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2(lean_object* v_as_2791_, lean_object* v_as_x27_2792_, lean_object* v_b_2793_, lean_object* v_a_2794_, lean_object* v___y_2795_, lean_object* v___y_2796_){
_start:
{
lean_object* v___x_2798_; 
v___x_2798_ = l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg(v_as_x27_2792_, v_b_2793_, v___y_2795_, v___y_2796_);
return v___x_2798_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___boxed(lean_object* v_as_2799_, lean_object* v_as_x27_2800_, lean_object* v_b_2801_, lean_object* v_a_2802_, lean_object* v___y_2803_, lean_object* v___y_2804_, lean_object* v___y_2805_){
_start:
{
lean_object* v_res_2806_; 
v_res_2806_ = l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2(v_as_2799_, v_as_x27_2800_, v_b_2801_, v_a_2802_, v___y_2803_, v___y_2804_);
lean_dec(v___y_2804_);
lean_dec_ref(v___y_2803_);
lean_dec(v_as_x27_2800_);
lean_dec(v_as_2799_);
return v_res_2806_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3(lean_object* v_00_u03b1_2807_, lean_object* v___y_2808_, lean_object* v___y_2809_){
_start:
{
lean_object* v___x_2811_; 
v___x_2811_ = l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3___redArg();
return v___x_2811_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3___boxed(lean_object* v_00_u03b1_2812_, lean_object* v___y_2813_, lean_object* v___y_2814_, lean_object* v___y_2815_){
_start:
{
lean_object* v_res_2816_; 
v_res_2816_ = l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3(v_00_u03b1_2812_, v___y_2813_, v___y_2814_);
lean_dec(v___y_2814_);
lean_dec_ref(v___y_2813_);
return v_res_2816_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0(lean_object* v_00_u03b1_2817_, lean_object* v_ex_2818_, lean_object* v___y_2819_, lean_object* v___y_2820_){
_start:
{
lean_object* v___x_2822_; 
v___x_2822_ = l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0___redArg(v_ex_2818_, v___y_2819_, v___y_2820_);
return v___x_2822_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0___boxed(lean_object* v_00_u03b1_2823_, lean_object* v_ex_2824_, lean_object* v___y_2825_, lean_object* v___y_2826_, lean_object* v___y_2827_){
_start:
{
lean_object* v_res_2828_; 
v_res_2828_ = l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0(v_00_u03b1_2823_, v_ex_2824_, v___y_2825_, v___y_2826_);
lean_dec(v___y_2826_);
lean_dec_ref(v___y_2825_);
return v_res_2828_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__2(lean_object* v_00_u03b1_2829_, lean_object* v_msg_2830_, lean_object* v___y_2831_, lean_object* v___y_2832_){
_start:
{
lean_object* v___x_2834_; 
v___x_2834_ = l_Lean_throwError___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__2___redArg(v_msg_2830_, v___y_2831_, v___y_2832_);
return v___x_2834_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b1_2835_, lean_object* v_msg_2836_, lean_object* v___y_2837_, lean_object* v___y_2838_, lean_object* v___y_2839_){
_start:
{
lean_object* v_res_2840_; 
v_res_2840_ = l_Lean_throwError___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__2(v_00_u03b1_2835_, v_msg_2836_, v___y_2837_, v___y_2838_);
lean_dec(v___y_2838_);
lean_dec_ref(v___y_2837_);
return v_res_2840_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_2841_; lean_object* v___x_2842_; lean_object* v___x_2843_; 
v___x_2841_ = lean_unsigned_to_nat(32u);
v___x_2842_ = lean_mk_empty_array_with_capacity(v___x_2841_);
v___x_2843_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2843_, 0, v___x_2842_);
return v___x_2843_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg___closed__1(void){
_start:
{
size_t v___x_2844_; lean_object* v___x_2845_; lean_object* v___x_2846_; lean_object* v___x_2847_; lean_object* v___x_2848_; lean_object* v___x_2849_; 
v___x_2844_ = ((size_t)5ULL);
v___x_2845_ = lean_unsigned_to_nat(0u);
v___x_2846_ = lean_unsigned_to_nat(32u);
v___x_2847_ = lean_mk_empty_array_with_capacity(v___x_2846_);
v___x_2848_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg___closed__0);
v___x_2849_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2849_, 0, v___x_2848_);
lean_ctor_set(v___x_2849_, 1, v___x_2847_);
lean_ctor_set(v___x_2849_, 2, v___x_2845_);
lean_ctor_set(v___x_2849_, 3, v___x_2845_);
lean_ctor_set_usize(v___x_2849_, 4, v___x_2844_);
return v___x_2849_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg(lean_object* v___y_2850_){
_start:
{
lean_object* v___x_2852_; lean_object* v_traceState_2853_; lean_object* v_traces_2854_; lean_object* v___x_2855_; lean_object* v_traceState_2856_; lean_object* v_env_2857_; lean_object* v_nextMacroScope_2858_; lean_object* v_ngen_2859_; lean_object* v_auxDeclNGen_2860_; lean_object* v_cache_2861_; lean_object* v_recordedDeps_2862_; lean_object* v_messages_2863_; lean_object* v_infoState_2864_; lean_object* v_snapshotTasks_2865_; lean_object* v___x_2867_; uint8_t v_isShared_2868_; uint8_t v_isSharedCheck_2884_; 
v___x_2852_ = lean_st_ref_get(v___y_2850_);
v_traceState_2853_ = lean_ctor_get(v___x_2852_, 4);
lean_inc_ref(v_traceState_2853_);
lean_dec(v___x_2852_);
v_traces_2854_ = lean_ctor_get(v_traceState_2853_, 0);
lean_inc_ref(v_traces_2854_);
lean_dec_ref(v_traceState_2853_);
v___x_2855_ = lean_st_ref_take(v___y_2850_);
v_traceState_2856_ = lean_ctor_get(v___x_2855_, 4);
v_env_2857_ = lean_ctor_get(v___x_2855_, 0);
v_nextMacroScope_2858_ = lean_ctor_get(v___x_2855_, 1);
v_ngen_2859_ = lean_ctor_get(v___x_2855_, 2);
v_auxDeclNGen_2860_ = lean_ctor_get(v___x_2855_, 3);
v_cache_2861_ = lean_ctor_get(v___x_2855_, 5);
v_recordedDeps_2862_ = lean_ctor_get(v___x_2855_, 6);
v_messages_2863_ = lean_ctor_get(v___x_2855_, 7);
v_infoState_2864_ = lean_ctor_get(v___x_2855_, 8);
v_snapshotTasks_2865_ = lean_ctor_get(v___x_2855_, 9);
v_isSharedCheck_2884_ = !lean_is_exclusive(v___x_2855_);
if (v_isSharedCheck_2884_ == 0)
{
v___x_2867_ = v___x_2855_;
v_isShared_2868_ = v_isSharedCheck_2884_;
goto v_resetjp_2866_;
}
else
{
lean_inc(v_snapshotTasks_2865_);
lean_inc(v_infoState_2864_);
lean_inc(v_messages_2863_);
lean_inc(v_recordedDeps_2862_);
lean_inc(v_cache_2861_);
lean_inc(v_traceState_2856_);
lean_inc(v_auxDeclNGen_2860_);
lean_inc(v_ngen_2859_);
lean_inc(v_nextMacroScope_2858_);
lean_inc(v_env_2857_);
lean_dec(v___x_2855_);
v___x_2867_ = lean_box(0);
v_isShared_2868_ = v_isSharedCheck_2884_;
goto v_resetjp_2866_;
}
v_resetjp_2866_:
{
uint64_t v_tid_2869_; lean_object* v___x_2871_; uint8_t v_isShared_2872_; uint8_t v_isSharedCheck_2882_; 
v_tid_2869_ = lean_ctor_get_uint64(v_traceState_2856_, sizeof(void*)*1);
v_isSharedCheck_2882_ = !lean_is_exclusive(v_traceState_2856_);
if (v_isSharedCheck_2882_ == 0)
{
lean_object* v_unused_2883_; 
v_unused_2883_ = lean_ctor_get(v_traceState_2856_, 0);
lean_dec(v_unused_2883_);
v___x_2871_ = v_traceState_2856_;
v_isShared_2872_ = v_isSharedCheck_2882_;
goto v_resetjp_2870_;
}
else
{
lean_dec(v_traceState_2856_);
v___x_2871_ = lean_box(0);
v_isShared_2872_ = v_isSharedCheck_2882_;
goto v_resetjp_2870_;
}
v_resetjp_2870_:
{
lean_object* v___x_2873_; lean_object* v___x_2875_; 
v___x_2873_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg___closed__1);
if (v_isShared_2872_ == 0)
{
lean_ctor_set(v___x_2871_, 0, v___x_2873_);
v___x_2875_ = v___x_2871_;
goto v_reusejp_2874_;
}
else
{
lean_object* v_reuseFailAlloc_2881_; 
v_reuseFailAlloc_2881_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2881_, 0, v___x_2873_);
lean_ctor_set_uint64(v_reuseFailAlloc_2881_, sizeof(void*)*1, v_tid_2869_);
v___x_2875_ = v_reuseFailAlloc_2881_;
goto v_reusejp_2874_;
}
v_reusejp_2874_:
{
lean_object* v___x_2877_; 
if (v_isShared_2868_ == 0)
{
lean_ctor_set(v___x_2867_, 4, v___x_2875_);
v___x_2877_ = v___x_2867_;
goto v_reusejp_2876_;
}
else
{
lean_object* v_reuseFailAlloc_2880_; 
v_reuseFailAlloc_2880_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2880_, 0, v_env_2857_);
lean_ctor_set(v_reuseFailAlloc_2880_, 1, v_nextMacroScope_2858_);
lean_ctor_set(v_reuseFailAlloc_2880_, 2, v_ngen_2859_);
lean_ctor_set(v_reuseFailAlloc_2880_, 3, v_auxDeclNGen_2860_);
lean_ctor_set(v_reuseFailAlloc_2880_, 4, v___x_2875_);
lean_ctor_set(v_reuseFailAlloc_2880_, 5, v_cache_2861_);
lean_ctor_set(v_reuseFailAlloc_2880_, 6, v_recordedDeps_2862_);
lean_ctor_set(v_reuseFailAlloc_2880_, 7, v_messages_2863_);
lean_ctor_set(v_reuseFailAlloc_2880_, 8, v_infoState_2864_);
lean_ctor_set(v_reuseFailAlloc_2880_, 9, v_snapshotTasks_2865_);
v___x_2877_ = v_reuseFailAlloc_2880_;
goto v_reusejp_2876_;
}
v_reusejp_2876_:
{
lean_object* v___x_2878_; lean_object* v___x_2879_; 
v___x_2878_ = lean_st_ref_put(v___y_2850_, v___x_2877_);
v___x_2879_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2879_, 0, v_traces_2854_);
return v___x_2879_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg___boxed(lean_object* v___y_2885_, lean_object* v___y_2886_){
_start:
{
lean_object* v_res_2887_; 
v_res_2887_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg(v___y_2885_);
lean_dec(v___y_2885_);
return v_res_2887_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1(lean_object* v___y_2888_, lean_object* v___y_2889_){
_start:
{
lean_object* v___x_2891_; 
v___x_2891_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg(v___y_2889_);
return v___x_2891_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___boxed(lean_object* v___y_2892_, lean_object* v___y_2893_, lean_object* v___y_2894_){
_start:
{
lean_object* v_res_2895_; 
v_res_2895_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1(v___y_2892_, v___y_2893_);
lean_dec(v___y_2893_);
lean_dec_ref(v___y_2892_);
return v_res_2895_;
}
}
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__3___redArg(lean_object* v_category_2896_, lean_object* v_opts_2897_, lean_object* v_act_2898_, lean_object* v_decl_2899_, lean_object* v___y_2900_, lean_object* v___y_2901_){
_start:
{
lean_object* v___x_2903_; lean_object* v___x_2904_; 
lean_inc(v___y_2901_);
lean_inc_ref(v___y_2900_);
v___x_2903_ = lean_apply_2(v_act_2898_, v___y_2900_, v___y_2901_);
v___x_2904_ = l_Lean_profileitIOUnsafe___redArg(v_category_2896_, v_opts_2897_, v___x_2903_, v_decl_2899_);
return v___x_2904_;
}
}
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__3___redArg___boxed(lean_object* v_category_2905_, lean_object* v_opts_2906_, lean_object* v_act_2907_, lean_object* v_decl_2908_, lean_object* v___y_2909_, lean_object* v___y_2910_, lean_object* v___y_2911_){
_start:
{
lean_object* v_res_2912_; 
v_res_2912_ = l_Lean_profileitM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__3___redArg(v_category_2905_, v_opts_2906_, v_act_2907_, v_decl_2908_, v___y_2909_, v___y_2910_);
lean_dec(v___y_2910_);
lean_dec_ref(v___y_2909_);
lean_dec_ref(v_opts_2906_);
lean_dec_ref(v_category_2905_);
return v_res_2912_;
}
}
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__3(lean_object* v_00_u03b1_2913_, lean_object* v_category_2914_, lean_object* v_opts_2915_, lean_object* v_act_2916_, lean_object* v_decl_2917_, lean_object* v___y_2918_, lean_object* v___y_2919_){
_start:
{
lean_object* v___x_2921_; 
v___x_2921_ = l_Lean_profileitM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__3___redArg(v_category_2914_, v_opts_2915_, v_act_2916_, v_decl_2917_, v___y_2918_, v___y_2919_);
return v___x_2921_;
}
}
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__3___boxed(lean_object* v_00_u03b1_2922_, lean_object* v_category_2923_, lean_object* v_opts_2924_, lean_object* v_act_2925_, lean_object* v_decl_2926_, lean_object* v___y_2927_, lean_object* v___y_2928_, lean_object* v___y_2929_){
_start:
{
lean_object* v_res_2930_; 
v_res_2930_ = l_Lean_profileitM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__3(v_00_u03b1_2922_, v_category_2923_, v_opts_2924_, v_act_2925_, v_decl_2926_, v___y_2927_, v___y_2928_);
lean_dec(v___y_2928_);
lean_dec_ref(v___y_2927_);
lean_dec_ref(v_opts_2924_);
lean_dec_ref(v_category_2923_);
return v_res_2930_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__0(lean_object* v_a_2931_, lean_object* v_a_2932_){
_start:
{
if (lean_obj_tag(v_a_2931_) == 0)
{
lean_object* v___x_2933_; 
v___x_2933_ = l_List_reverse___redArg(v_a_2932_);
return v___x_2933_;
}
else
{
lean_object* v_head_2934_; lean_object* v_tail_2935_; lean_object* v___x_2937_; uint8_t v_isShared_2938_; uint8_t v_isSharedCheck_2944_; 
v_head_2934_ = lean_ctor_get(v_a_2931_, 0);
v_tail_2935_ = lean_ctor_get(v_a_2931_, 1);
v_isSharedCheck_2944_ = !lean_is_exclusive(v_a_2931_);
if (v_isSharedCheck_2944_ == 0)
{
v___x_2937_ = v_a_2931_;
v_isShared_2938_ = v_isSharedCheck_2944_;
goto v_resetjp_2936_;
}
else
{
lean_inc(v_tail_2935_);
lean_inc(v_head_2934_);
lean_dec(v_a_2931_);
v___x_2937_ = lean_box(0);
v_isShared_2938_ = v_isSharedCheck_2944_;
goto v_resetjp_2936_;
}
v_resetjp_2936_:
{
lean_object* v___x_2939_; lean_object* v___x_2941_; 
v___x_2939_ = l_Lean_MessageData_ofName(v_head_2934_);
if (v_isShared_2938_ == 0)
{
lean_ctor_set(v___x_2937_, 1, v_a_2932_);
lean_ctor_set(v___x_2937_, 0, v___x_2939_);
v___x_2941_ = v___x_2937_;
goto v_reusejp_2940_;
}
else
{
lean_object* v_reuseFailAlloc_2943_; 
v_reuseFailAlloc_2943_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2943_, 0, v___x_2939_);
lean_ctor_set(v_reuseFailAlloc_2943_, 1, v_a_2932_);
v___x_2941_ = v_reuseFailAlloc_2943_;
goto v_reusejp_2940_;
}
v_reusejp_2940_:
{
v_a_2931_ = v_tail_2935_;
v_a_2932_ = v___x_2941_;
goto _start;
}
}
}
}
}
static lean_object* _init_l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__0___closed__1(void){
_start:
{
lean_object* v___x_2946_; lean_object* v___x_2947_; 
v___x_2946_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__0___closed__0));
v___x_2947_ = l_Lean_stringToMessageData(v___x_2946_);
return v___x_2947_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__0(lean_object* v_decl_2948_, lean_object* v_x_2949_, lean_object* v___y_2950_, lean_object* v___y_2951_){
_start:
{
lean_object* v___x_2953_; lean_object* v___x_2954_; lean_object* v___x_2955_; lean_object* v___x_2956_; lean_object* v___x_2957_; lean_object* v___x_2958_; lean_object* v___x_2959_; 
v___x_2953_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__0___closed__1, &l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__0___closed__1_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__0___closed__1);
v___x_2954_ = l_Lean_Declaration_getTopLevelNames(v_decl_2948_);
v___x_2955_ = lean_box(0);
v___x_2956_ = l_List_mapTR_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__0(v___x_2954_, v___x_2955_);
v___x_2957_ = l_Lean_MessageData_ofList(v___x_2956_);
v___x_2958_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2958_, 0, v___x_2953_);
lean_ctor_set(v___x_2958_, 1, v___x_2957_);
v___x_2959_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2959_, 0, v___x_2958_);
return v___x_2959_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__0___boxed(lean_object* v_decl_2960_, lean_object* v_x_2961_, lean_object* v___y_2962_, lean_object* v___y_2963_, lean_object* v___y_2964_){
_start:
{
lean_object* v_res_2965_; 
v_res_2965_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__0(v_decl_2960_, v_x_2961_, v___y_2962_, v___y_2963_);
lean_dec(v___y_2963_);
lean_dec_ref(v___y_2962_);
lean_dec_ref(v_x_2961_);
return v_res_2965_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__2_spec__4(size_t v_sz_2966_, size_t v_i_2967_, lean_object* v_bs_2968_){
_start:
{
uint8_t v___x_2969_; 
v___x_2969_ = lean_usize_dec_lt(v_i_2967_, v_sz_2966_);
if (v___x_2969_ == 0)
{
return v_bs_2968_;
}
else
{
lean_object* v_v_2970_; lean_object* v_msg_2971_; lean_object* v___x_2972_; lean_object* v_bs_x27_2973_; size_t v___x_2974_; size_t v___x_2975_; lean_object* v___x_2976_; 
v_v_2970_ = lean_array_uget_borrowed(v_bs_2968_, v_i_2967_);
v_msg_2971_ = lean_ctor_get(v_v_2970_, 1);
lean_inc_ref(v_msg_2971_);
v___x_2972_ = lean_unsigned_to_nat(0u);
v_bs_x27_2973_ = lean_array_uset(v_bs_2968_, v_i_2967_, v___x_2972_);
v___x_2974_ = ((size_t)1ULL);
v___x_2975_ = lean_usize_add(v_i_2967_, v___x_2974_);
v___x_2976_ = lean_array_uset(v_bs_x27_2973_, v_i_2967_, v_msg_2971_);
v_i_2967_ = v___x_2975_;
v_bs_2968_ = v___x_2976_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__2_spec__4___boxed(lean_object* v_sz_2978_, lean_object* v_i_2979_, lean_object* v_bs_2980_){
_start:
{
size_t v_sz_boxed_2981_; size_t v_i_boxed_2982_; lean_object* v_res_2983_; 
v_sz_boxed_2981_ = lean_unbox_usize(v_sz_2978_);
lean_dec(v_sz_2978_);
v_i_boxed_2982_ = lean_unbox_usize(v_i_2979_);
lean_dec(v_i_2979_);
v_res_2983_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__2_spec__4(v_sz_boxed_2981_, v_i_boxed_2982_, v_bs_2980_);
return v_res_2983_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__2(lean_object* v_oldTraces_2984_, lean_object* v_data_2985_, lean_object* v_ref_2986_, lean_object* v_msg_2987_, lean_object* v___y_2988_, lean_object* v___y_2989_){
_start:
{
lean_object* v_toCold_2991_; lean_object* v_currRecDepth_2992_; lean_object* v_ref_2993_; uint16_t v_optionFlags_2994_; uint8_t v_suppressElabErrors_2995_; uint8_t v_checkDeprecated_2996_; uint8_t v_isRecordingDeps_2997_; lean_object* v_ref_2998_; lean_object* v___x_2999_; lean_object* v___x_3000_; lean_object* v_traceState_3001_; lean_object* v_traces_3002_; lean_object* v___x_3003_; size_t v_sz_3004_; size_t v___x_3005_; lean_object* v___x_3006_; lean_object* v_msg_3007_; lean_object* v___x_3008_; lean_object* v_a_3009_; lean_object* v___x_3011_; uint8_t v_isShared_3012_; uint8_t v_isSharedCheck_3047_; 
v_toCold_2991_ = lean_ctor_get(v___y_2988_, 0);
v_currRecDepth_2992_ = lean_ctor_get(v___y_2988_, 1);
v_ref_2993_ = lean_ctor_get(v___y_2988_, 2);
v_optionFlags_2994_ = lean_ctor_get_uint16(v___y_2988_, sizeof(void*)*3);
v_suppressElabErrors_2995_ = lean_ctor_get_uint8(v___y_2988_, sizeof(void*)*3 + 2);
v_checkDeprecated_2996_ = lean_ctor_get_uint8(v___y_2988_, sizeof(void*)*3 + 3);
v_isRecordingDeps_2997_ = lean_ctor_get_uint8(v___y_2988_, sizeof(void*)*3 + 4);
v_ref_2998_ = l_Lean_replaceRef(v_ref_2986_, v_ref_2993_);
lean_inc(v_currRecDepth_2992_);
lean_inc_ref(v_toCold_2991_);
v___x_2999_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_2999_, 0, v_toCold_2991_);
lean_ctor_set(v___x_2999_, 1, v_currRecDepth_2992_);
lean_ctor_set(v___x_2999_, 2, v_ref_2998_);
lean_ctor_set_uint16(v___x_2999_, sizeof(void*)*3, v_optionFlags_2994_);
lean_ctor_set_uint8(v___x_2999_, sizeof(void*)*3 + 2, v_suppressElabErrors_2995_);
lean_ctor_set_uint8(v___x_2999_, sizeof(void*)*3 + 3, v_checkDeprecated_2996_);
lean_ctor_set_uint8(v___x_2999_, sizeof(void*)*3 + 4, v_isRecordingDeps_2997_);
v___x_3000_ = lean_st_ref_get(v___y_2989_);
v_traceState_3001_ = lean_ctor_get(v___x_3000_, 4);
lean_inc_ref(v_traceState_3001_);
lean_dec(v___x_3000_);
v_traces_3002_ = lean_ctor_get(v_traceState_3001_, 0);
lean_inc_ref(v_traces_3002_);
lean_dec_ref(v_traceState_3001_);
v___x_3003_ = l_Lean_PersistentArray_toArray___redArg(v_traces_3002_);
lean_dec_ref(v_traces_3002_);
v_sz_3004_ = lean_array_size(v___x_3003_);
v___x_3005_ = ((size_t)0ULL);
v___x_3006_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__2_spec__4(v_sz_3004_, v___x_3005_, v___x_3003_);
v_msg_3007_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v_msg_3007_, 0, v_data_2985_);
lean_ctor_set(v_msg_3007_, 1, v_msg_2987_);
lean_ctor_set(v_msg_3007_, 2, v___x_3006_);
v___x_3008_ = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15(v_msg_3007_, v___x_2999_, v___y_2989_);
lean_dec_ref_known(v___x_2999_, 3);
v_a_3009_ = lean_ctor_get(v___x_3008_, 0);
v_isSharedCheck_3047_ = !lean_is_exclusive(v___x_3008_);
if (v_isSharedCheck_3047_ == 0)
{
v___x_3011_ = v___x_3008_;
v_isShared_3012_ = v_isSharedCheck_3047_;
goto v_resetjp_3010_;
}
else
{
lean_inc(v_a_3009_);
lean_dec(v___x_3008_);
v___x_3011_ = lean_box(0);
v_isShared_3012_ = v_isSharedCheck_3047_;
goto v_resetjp_3010_;
}
v_resetjp_3010_:
{
lean_object* v___x_3013_; lean_object* v_traceState_3014_; lean_object* v_env_3015_; lean_object* v_nextMacroScope_3016_; lean_object* v_ngen_3017_; lean_object* v_auxDeclNGen_3018_; lean_object* v_cache_3019_; lean_object* v_recordedDeps_3020_; lean_object* v_messages_3021_; lean_object* v_infoState_3022_; lean_object* v_snapshotTasks_3023_; lean_object* v___x_3025_; uint8_t v_isShared_3026_; uint8_t v_isSharedCheck_3046_; 
v___x_3013_ = lean_st_ref_take(v___y_2989_);
v_traceState_3014_ = lean_ctor_get(v___x_3013_, 4);
v_env_3015_ = lean_ctor_get(v___x_3013_, 0);
v_nextMacroScope_3016_ = lean_ctor_get(v___x_3013_, 1);
v_ngen_3017_ = lean_ctor_get(v___x_3013_, 2);
v_auxDeclNGen_3018_ = lean_ctor_get(v___x_3013_, 3);
v_cache_3019_ = lean_ctor_get(v___x_3013_, 5);
v_recordedDeps_3020_ = lean_ctor_get(v___x_3013_, 6);
v_messages_3021_ = lean_ctor_get(v___x_3013_, 7);
v_infoState_3022_ = lean_ctor_get(v___x_3013_, 8);
v_snapshotTasks_3023_ = lean_ctor_get(v___x_3013_, 9);
v_isSharedCheck_3046_ = !lean_is_exclusive(v___x_3013_);
if (v_isSharedCheck_3046_ == 0)
{
v___x_3025_ = v___x_3013_;
v_isShared_3026_ = v_isSharedCheck_3046_;
goto v_resetjp_3024_;
}
else
{
lean_inc(v_snapshotTasks_3023_);
lean_inc(v_infoState_3022_);
lean_inc(v_messages_3021_);
lean_inc(v_recordedDeps_3020_);
lean_inc(v_cache_3019_);
lean_inc(v_traceState_3014_);
lean_inc(v_auxDeclNGen_3018_);
lean_inc(v_ngen_3017_);
lean_inc(v_nextMacroScope_3016_);
lean_inc(v_env_3015_);
lean_dec(v___x_3013_);
v___x_3025_ = lean_box(0);
v_isShared_3026_ = v_isSharedCheck_3046_;
goto v_resetjp_3024_;
}
v_resetjp_3024_:
{
uint64_t v_tid_3027_; lean_object* v___x_3029_; uint8_t v_isShared_3030_; uint8_t v_isSharedCheck_3044_; 
v_tid_3027_ = lean_ctor_get_uint64(v_traceState_3014_, sizeof(void*)*1);
v_isSharedCheck_3044_ = !lean_is_exclusive(v_traceState_3014_);
if (v_isSharedCheck_3044_ == 0)
{
lean_object* v_unused_3045_; 
v_unused_3045_ = lean_ctor_get(v_traceState_3014_, 0);
lean_dec(v_unused_3045_);
v___x_3029_ = v_traceState_3014_;
v_isShared_3030_ = v_isSharedCheck_3044_;
goto v_resetjp_3028_;
}
else
{
lean_dec(v_traceState_3014_);
v___x_3029_ = lean_box(0);
v_isShared_3030_ = v_isSharedCheck_3044_;
goto v_resetjp_3028_;
}
v_resetjp_3028_:
{
lean_object* v___x_3031_; lean_object* v___x_3032_; lean_object* v___x_3033_; lean_object* v___x_3035_; 
v___x_3031_ = lean_box(0);
v___x_3032_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3032_, 0, v_ref_2986_);
lean_ctor_set(v___x_3032_, 1, v_a_3009_);
v___x_3033_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_2984_, v___x_3032_);
if (v_isShared_3030_ == 0)
{
lean_ctor_set(v___x_3029_, 0, v___x_3033_);
v___x_3035_ = v___x_3029_;
goto v_reusejp_3034_;
}
else
{
lean_object* v_reuseFailAlloc_3043_; 
v_reuseFailAlloc_3043_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_3043_, 0, v___x_3033_);
lean_ctor_set_uint64(v_reuseFailAlloc_3043_, sizeof(void*)*1, v_tid_3027_);
v___x_3035_ = v_reuseFailAlloc_3043_;
goto v_reusejp_3034_;
}
v_reusejp_3034_:
{
lean_object* v___x_3037_; 
if (v_isShared_3026_ == 0)
{
lean_ctor_set(v___x_3025_, 4, v___x_3035_);
v___x_3037_ = v___x_3025_;
goto v_reusejp_3036_;
}
else
{
lean_object* v_reuseFailAlloc_3042_; 
v_reuseFailAlloc_3042_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3042_, 0, v_env_3015_);
lean_ctor_set(v_reuseFailAlloc_3042_, 1, v_nextMacroScope_3016_);
lean_ctor_set(v_reuseFailAlloc_3042_, 2, v_ngen_3017_);
lean_ctor_set(v_reuseFailAlloc_3042_, 3, v_auxDeclNGen_3018_);
lean_ctor_set(v_reuseFailAlloc_3042_, 4, v___x_3035_);
lean_ctor_set(v_reuseFailAlloc_3042_, 5, v_cache_3019_);
lean_ctor_set(v_reuseFailAlloc_3042_, 6, v_recordedDeps_3020_);
lean_ctor_set(v_reuseFailAlloc_3042_, 7, v_messages_3021_);
lean_ctor_set(v_reuseFailAlloc_3042_, 8, v_infoState_3022_);
lean_ctor_set(v_reuseFailAlloc_3042_, 9, v_snapshotTasks_3023_);
v___x_3037_ = v_reuseFailAlloc_3042_;
goto v_reusejp_3036_;
}
v_reusejp_3036_:
{
lean_object* v___x_3038_; lean_object* v___x_3040_; 
v___x_3038_ = lean_st_ref_put(v___y_2989_, v___x_3037_);
if (v_isShared_3012_ == 0)
{
lean_ctor_set(v___x_3011_, 0, v___x_3031_);
v___x_3040_ = v___x_3011_;
goto v_reusejp_3039_;
}
else
{
lean_object* v_reuseFailAlloc_3041_; 
v_reuseFailAlloc_3041_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3041_, 0, v___x_3031_);
v___x_3040_ = v_reuseFailAlloc_3041_;
goto v_reusejp_3039_;
}
v_reusejp_3039_:
{
return v___x_3040_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__2___boxed(lean_object* v_oldTraces_3048_, lean_object* v_data_3049_, lean_object* v_ref_3050_, lean_object* v_msg_3051_, lean_object* v___y_3052_, lean_object* v___y_3053_, lean_object* v___y_3054_){
_start:
{
lean_object* v_res_3055_; 
v_res_3055_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__2(v_oldTraces_3048_, v_data_3049_, v_ref_3050_, v_msg_3051_, v___y_3052_, v___y_3053_);
lean_dec(v___y_3053_);
lean_dec_ref(v___y_3052_);
return v_res_3055_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__3___redArg(lean_object* v_x_3056_){
_start:
{
if (lean_obj_tag(v_x_3056_) == 0)
{
lean_object* v_a_3058_; lean_object* v___x_3060_; uint8_t v_isShared_3061_; uint8_t v_isSharedCheck_3065_; 
v_a_3058_ = lean_ctor_get(v_x_3056_, 0);
v_isSharedCheck_3065_ = !lean_is_exclusive(v_x_3056_);
if (v_isSharedCheck_3065_ == 0)
{
v___x_3060_ = v_x_3056_;
v_isShared_3061_ = v_isSharedCheck_3065_;
goto v_resetjp_3059_;
}
else
{
lean_inc(v_a_3058_);
lean_dec(v_x_3056_);
v___x_3060_ = lean_box(0);
v_isShared_3061_ = v_isSharedCheck_3065_;
goto v_resetjp_3059_;
}
v_resetjp_3059_:
{
lean_object* v___x_3063_; 
if (v_isShared_3061_ == 0)
{
lean_ctor_set_tag(v___x_3060_, 1);
v___x_3063_ = v___x_3060_;
goto v_reusejp_3062_;
}
else
{
lean_object* v_reuseFailAlloc_3064_; 
v_reuseFailAlloc_3064_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3064_, 0, v_a_3058_);
v___x_3063_ = v_reuseFailAlloc_3064_;
goto v_reusejp_3062_;
}
v_reusejp_3062_:
{
return v___x_3063_;
}
}
}
else
{
lean_object* v_a_3066_; lean_object* v___x_3068_; uint8_t v_isShared_3069_; uint8_t v_isSharedCheck_3073_; 
v_a_3066_ = lean_ctor_get(v_x_3056_, 0);
v_isSharedCheck_3073_ = !lean_is_exclusive(v_x_3056_);
if (v_isSharedCheck_3073_ == 0)
{
v___x_3068_ = v_x_3056_;
v_isShared_3069_ = v_isSharedCheck_3073_;
goto v_resetjp_3067_;
}
else
{
lean_inc(v_a_3066_);
lean_dec(v_x_3056_);
v___x_3068_ = lean_box(0);
v_isShared_3069_ = v_isSharedCheck_3073_;
goto v_resetjp_3067_;
}
v_resetjp_3067_:
{
lean_object* v___x_3071_; 
if (v_isShared_3069_ == 0)
{
lean_ctor_set_tag(v___x_3068_, 0);
v___x_3071_ = v___x_3068_;
goto v_reusejp_3070_;
}
else
{
lean_object* v_reuseFailAlloc_3072_; 
v_reuseFailAlloc_3072_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3072_, 0, v_a_3066_);
v___x_3071_ = v_reuseFailAlloc_3072_;
goto v_reusejp_3070_;
}
v_reusejp_3070_:
{
return v___x_3071_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__3___redArg___boxed(lean_object* v_x_3074_, lean_object* v___y_3075_){
_start:
{
lean_object* v_res_3076_; 
v_res_3076_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__3___redArg(v_x_3074_);
return v_res_3076_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__4(lean_object* v_e_3077_){
_start:
{
if (lean_obj_tag(v_e_3077_) == 0)
{
uint8_t v___x_3078_; 
v___x_3078_ = 2;
return v___x_3078_;
}
else
{
uint8_t v___x_3079_; 
v___x_3079_ = 0;
return v___x_3079_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__4___boxed(lean_object* v_e_3080_){
_start:
{
uint8_t v_res_3081_; lean_object* v_r_3082_; 
v_res_3081_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__4(v_e_3080_);
lean_dec_ref(v_e_3080_);
v_r_3082_ = lean_box(v_res_3081_);
return v_r_3082_;
}
}
static double _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__0(void){
_start:
{
lean_object* v___x_3083_; double v___x_3084_; 
v___x_3083_ = lean_unsigned_to_nat(0u);
v___x_3084_ = lean_float_of_nat(v___x_3083_);
return v___x_3084_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__2(void){
_start:
{
lean_object* v___x_3086_; lean_object* v___x_3087_; 
v___x_3086_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__1));
v___x_3087_ = l_Lean_stringToMessageData(v___x_3086_);
return v___x_3087_;
}
}
static double _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__3(void){
_start:
{
lean_object* v___x_3088_; double v___x_3089_; 
v___x_3088_ = lean_unsigned_to_nat(1000u);
v___x_3089_ = lean_float_of_nat(v___x_3088_);
return v___x_3089_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2(lean_object* v_cls_3090_, uint8_t v_collapsed_3091_, lean_object* v_tag_3092_, lean_object* v_opts_3093_, uint8_t v_clsEnabled_3094_, lean_object* v_oldTraces_3095_, lean_object* v_msg_3096_, lean_object* v_resStartStop_3097_, lean_object* v___y_3098_, lean_object* v___y_3099_){
_start:
{
lean_object* v_fst_3101_; lean_object* v_snd_3102_; lean_object* v___y_3104_; lean_object* v___y_3105_; lean_object* v_data_3106_; lean_object* v_fst_3109_; lean_object* v_snd_3110_; lean_object* v___x_3111_; uint8_t v___x_3112_; lean_object* v___y_3114_; lean_object* v_a_3115_; uint8_t v___y_3130_; double v___y_3162_; 
v_fst_3101_ = lean_ctor_get(v_resStartStop_3097_, 0);
lean_inc(v_fst_3101_);
v_snd_3102_ = lean_ctor_get(v_resStartStop_3097_, 1);
lean_inc(v_snd_3102_);
lean_dec_ref(v_resStartStop_3097_);
v_fst_3109_ = lean_ctor_get(v_snd_3102_, 0);
lean_inc(v_fst_3109_);
v_snd_3110_ = lean_ctor_get(v_snd_3102_, 1);
lean_inc(v_snd_3110_);
lean_dec(v_snd_3102_);
v___x_3111_ = l_Lean_trace_profiler;
v___x_3112_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v_opts_3093_, v___x_3111_);
if (v___x_3112_ == 0)
{
v___y_3130_ = v___x_3112_;
goto v___jp_3129_;
}
else
{
lean_object* v___x_3167_; uint8_t v___x_3168_; 
v___x_3167_ = l_Lean_trace_profiler_useHeartbeats;
v___x_3168_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v_opts_3093_, v___x_3167_);
if (v___x_3168_ == 0)
{
lean_object* v___x_3169_; lean_object* v___x_3170_; double v___x_3171_; double v___x_3172_; double v___x_3173_; 
v___x_3169_ = l_Lean_trace_profiler_threshold;
v___x_3170_ = l_Lean_Option_get___at___00__private_Lean_AddDecl_0__Lean_kernelMaxRecDepth_spec__0(v_opts_3093_, v___x_3169_);
v___x_3171_ = lean_float_of_nat(v___x_3170_);
lean_dec(v___x_3170_);
v___x_3172_ = lean_float_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__3, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__3_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__3);
v___x_3173_ = lean_float_div(v___x_3171_, v___x_3172_);
v___y_3162_ = v___x_3173_;
goto v___jp_3161_;
}
else
{
lean_object* v___x_3174_; lean_object* v___x_3175_; double v___x_3176_; 
v___x_3174_ = l_Lean_trace_profiler_threshold;
v___x_3175_ = l_Lean_Option_get___at___00__private_Lean_AddDecl_0__Lean_kernelMaxRecDepth_spec__0(v_opts_3093_, v___x_3174_);
v___x_3176_ = lean_float_of_nat(v___x_3175_);
lean_dec(v___x_3175_);
v___y_3162_ = v___x_3176_;
goto v___jp_3161_;
}
}
v___jp_3103_:
{
lean_object* v___x_3107_; 
lean_inc(v___y_3105_);
v___x_3107_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__2(v_oldTraces_3095_, v_data_3106_, v___y_3105_, v___y_3104_, v___y_3098_, v___y_3099_);
if (lean_obj_tag(v___x_3107_) == 0)
{
lean_object* v___x_3108_; 
lean_dec_ref_known(v___x_3107_, 1);
v___x_3108_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__3___redArg(v_fst_3101_);
return v___x_3108_;
}
else
{
lean_dec(v_fst_3101_);
return v___x_3107_;
}
}
v___jp_3113_:
{
uint8_t v_result_3116_; lean_object* v___x_3117_; lean_object* v___x_3118_; double v___x_3119_; lean_object* v_data_3120_; 
v_result_3116_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__4(v_fst_3101_);
v___x_3117_ = lean_box(v_result_3116_);
v___x_3118_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3118_, 0, v___x_3117_);
v___x_3119_ = lean_float_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__0, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__0);
lean_inc_ref(v_tag_3092_);
lean_inc_ref(v___x_3118_);
lean_inc(v_cls_3090_);
v_data_3120_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_3120_, 0, v_cls_3090_);
lean_ctor_set(v_data_3120_, 1, v___x_3118_);
lean_ctor_set(v_data_3120_, 2, v_tag_3092_);
lean_ctor_set_float(v_data_3120_, sizeof(void*)*3, v___x_3119_);
lean_ctor_set_float(v_data_3120_, sizeof(void*)*3 + 8, v___x_3119_);
lean_ctor_set_uint8(v_data_3120_, sizeof(void*)*3 + 16, v_collapsed_3091_);
if (v___x_3112_ == 0)
{
lean_dec_ref_known(v___x_3118_, 1);
lean_dec(v_snd_3110_);
lean_dec(v_fst_3109_);
lean_dec_ref(v_tag_3092_);
lean_dec(v_cls_3090_);
v___y_3104_ = v_a_3115_;
v___y_3105_ = v___y_3114_;
v_data_3106_ = v_data_3120_;
goto v___jp_3103_;
}
else
{
lean_object* v_data_3121_; double v___x_3122_; double v___x_3123_; 
lean_dec_ref_known(v_data_3120_, 3);
v_data_3121_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_3121_, 0, v_cls_3090_);
lean_ctor_set(v_data_3121_, 1, v___x_3118_);
lean_ctor_set(v_data_3121_, 2, v_tag_3092_);
v___x_3122_ = lean_unbox_float(v_fst_3109_);
lean_dec(v_fst_3109_);
lean_ctor_set_float(v_data_3121_, sizeof(void*)*3, v___x_3122_);
v___x_3123_ = lean_unbox_float(v_snd_3110_);
lean_dec(v_snd_3110_);
lean_ctor_set_float(v_data_3121_, sizeof(void*)*3 + 8, v___x_3123_);
lean_ctor_set_uint8(v_data_3121_, sizeof(void*)*3 + 16, v_collapsed_3091_);
v___y_3104_ = v_a_3115_;
v___y_3105_ = v___y_3114_;
v_data_3106_ = v_data_3121_;
goto v___jp_3103_;
}
}
v___jp_3124_:
{
lean_object* v_ref_3125_; lean_object* v___x_3126_; 
v_ref_3125_ = lean_ctor_get(v___y_3098_, 2);
lean_inc(v___y_3099_);
lean_inc_ref(v___y_3098_);
lean_inc(v_fst_3101_);
v___x_3126_ = lean_apply_4(v_msg_3096_, v_fst_3101_, v___y_3098_, v___y_3099_, lean_box(0));
if (lean_obj_tag(v___x_3126_) == 0)
{
lean_object* v_a_3127_; 
v_a_3127_ = lean_ctor_get(v___x_3126_, 0);
lean_inc(v_a_3127_);
lean_dec_ref_known(v___x_3126_, 1);
v___y_3114_ = v_ref_3125_;
v_a_3115_ = v_a_3127_;
goto v___jp_3113_;
}
else
{
lean_object* v___x_3128_; 
lean_dec_ref_known(v___x_3126_, 1);
v___x_3128_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__2, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__2_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__2);
v___y_3114_ = v_ref_3125_;
v_a_3115_ = v___x_3128_;
goto v___jp_3113_;
}
}
v___jp_3129_:
{
if (v_clsEnabled_3094_ == 0)
{
if (v___y_3130_ == 0)
{
lean_object* v___x_3131_; lean_object* v_traceState_3132_; lean_object* v_env_3133_; lean_object* v_nextMacroScope_3134_; lean_object* v_ngen_3135_; lean_object* v_auxDeclNGen_3136_; lean_object* v_cache_3137_; lean_object* v_recordedDeps_3138_; lean_object* v_messages_3139_; lean_object* v_infoState_3140_; lean_object* v_snapshotTasks_3141_; lean_object* v___x_3143_; uint8_t v_isShared_3144_; uint8_t v_isSharedCheck_3160_; 
lean_dec(v_snd_3110_);
lean_dec(v_fst_3109_);
lean_dec_ref(v_msg_3096_);
lean_dec_ref(v_tag_3092_);
lean_dec(v_cls_3090_);
v___x_3131_ = lean_st_ref_take(v___y_3099_);
v_traceState_3132_ = lean_ctor_get(v___x_3131_, 4);
v_env_3133_ = lean_ctor_get(v___x_3131_, 0);
v_nextMacroScope_3134_ = lean_ctor_get(v___x_3131_, 1);
v_ngen_3135_ = lean_ctor_get(v___x_3131_, 2);
v_auxDeclNGen_3136_ = lean_ctor_get(v___x_3131_, 3);
v_cache_3137_ = lean_ctor_get(v___x_3131_, 5);
v_recordedDeps_3138_ = lean_ctor_get(v___x_3131_, 6);
v_messages_3139_ = lean_ctor_get(v___x_3131_, 7);
v_infoState_3140_ = lean_ctor_get(v___x_3131_, 8);
v_snapshotTasks_3141_ = lean_ctor_get(v___x_3131_, 9);
v_isSharedCheck_3160_ = !lean_is_exclusive(v___x_3131_);
if (v_isSharedCheck_3160_ == 0)
{
v___x_3143_ = v___x_3131_;
v_isShared_3144_ = v_isSharedCheck_3160_;
goto v_resetjp_3142_;
}
else
{
lean_inc(v_snapshotTasks_3141_);
lean_inc(v_infoState_3140_);
lean_inc(v_messages_3139_);
lean_inc(v_recordedDeps_3138_);
lean_inc(v_cache_3137_);
lean_inc(v_traceState_3132_);
lean_inc(v_auxDeclNGen_3136_);
lean_inc(v_ngen_3135_);
lean_inc(v_nextMacroScope_3134_);
lean_inc(v_env_3133_);
lean_dec(v___x_3131_);
v___x_3143_ = lean_box(0);
v_isShared_3144_ = v_isSharedCheck_3160_;
goto v_resetjp_3142_;
}
v_resetjp_3142_:
{
uint64_t v_tid_3145_; lean_object* v_traces_3146_; lean_object* v___x_3148_; uint8_t v_isShared_3149_; uint8_t v_isSharedCheck_3159_; 
v_tid_3145_ = lean_ctor_get_uint64(v_traceState_3132_, sizeof(void*)*1);
v_traces_3146_ = lean_ctor_get(v_traceState_3132_, 0);
v_isSharedCheck_3159_ = !lean_is_exclusive(v_traceState_3132_);
if (v_isSharedCheck_3159_ == 0)
{
v___x_3148_ = v_traceState_3132_;
v_isShared_3149_ = v_isSharedCheck_3159_;
goto v_resetjp_3147_;
}
else
{
lean_inc(v_traces_3146_);
lean_dec(v_traceState_3132_);
v___x_3148_ = lean_box(0);
v_isShared_3149_ = v_isSharedCheck_3159_;
goto v_resetjp_3147_;
}
v_resetjp_3147_:
{
lean_object* v___x_3150_; lean_object* v___x_3152_; 
v___x_3150_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_3095_, v_traces_3146_);
lean_dec_ref(v_traces_3146_);
if (v_isShared_3149_ == 0)
{
lean_ctor_set(v___x_3148_, 0, v___x_3150_);
v___x_3152_ = v___x_3148_;
goto v_reusejp_3151_;
}
else
{
lean_object* v_reuseFailAlloc_3158_; 
v_reuseFailAlloc_3158_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_3158_, 0, v___x_3150_);
lean_ctor_set_uint64(v_reuseFailAlloc_3158_, sizeof(void*)*1, v_tid_3145_);
v___x_3152_ = v_reuseFailAlloc_3158_;
goto v_reusejp_3151_;
}
v_reusejp_3151_:
{
lean_object* v___x_3154_; 
if (v_isShared_3144_ == 0)
{
lean_ctor_set(v___x_3143_, 4, v___x_3152_);
v___x_3154_ = v___x_3143_;
goto v_reusejp_3153_;
}
else
{
lean_object* v_reuseFailAlloc_3157_; 
v_reuseFailAlloc_3157_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3157_, 0, v_env_3133_);
lean_ctor_set(v_reuseFailAlloc_3157_, 1, v_nextMacroScope_3134_);
lean_ctor_set(v_reuseFailAlloc_3157_, 2, v_ngen_3135_);
lean_ctor_set(v_reuseFailAlloc_3157_, 3, v_auxDeclNGen_3136_);
lean_ctor_set(v_reuseFailAlloc_3157_, 4, v___x_3152_);
lean_ctor_set(v_reuseFailAlloc_3157_, 5, v_cache_3137_);
lean_ctor_set(v_reuseFailAlloc_3157_, 6, v_recordedDeps_3138_);
lean_ctor_set(v_reuseFailAlloc_3157_, 7, v_messages_3139_);
lean_ctor_set(v_reuseFailAlloc_3157_, 8, v_infoState_3140_);
lean_ctor_set(v_reuseFailAlloc_3157_, 9, v_snapshotTasks_3141_);
v___x_3154_ = v_reuseFailAlloc_3157_;
goto v_reusejp_3153_;
}
v_reusejp_3153_:
{
lean_object* v___x_3155_; lean_object* v___x_3156_; 
v___x_3155_ = lean_st_ref_put(v___y_3099_, v___x_3154_);
v___x_3156_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__3___redArg(v_fst_3101_);
return v___x_3156_;
}
}
}
}
}
else
{
goto v___jp_3124_;
}
}
else
{
goto v___jp_3124_;
}
}
v___jp_3161_:
{
double v___x_3163_; double v___x_3164_; double v___x_3165_; uint8_t v___x_3166_; 
v___x_3163_ = lean_unbox_float(v_snd_3110_);
v___x_3164_ = lean_unbox_float(v_fst_3109_);
v___x_3165_ = lean_float_sub(v___x_3163_, v___x_3164_);
v___x_3166_ = lean_float_decLt(v___y_3162_, v___x_3165_);
v___y_3130_ = v___x_3166_;
goto v___jp_3129_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___boxed(lean_object* v_cls_3177_, lean_object* v_collapsed_3178_, lean_object* v_tag_3179_, lean_object* v_opts_3180_, lean_object* v_clsEnabled_3181_, lean_object* v_oldTraces_3182_, lean_object* v_msg_3183_, lean_object* v_resStartStop_3184_, lean_object* v___y_3185_, lean_object* v___y_3186_, lean_object* v___y_3187_){
_start:
{
uint8_t v_collapsed_boxed_3188_; uint8_t v_clsEnabled_boxed_3189_; lean_object* v_res_3190_; 
v_collapsed_boxed_3188_ = lean_unbox(v_collapsed_3178_);
v_clsEnabled_boxed_3189_ = lean_unbox(v_clsEnabled_3181_);
v_res_3190_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2(v_cls_3177_, v_collapsed_boxed_3188_, v_tag_3179_, v_opts_3180_, v_clsEnabled_boxed_3189_, v_oldTraces_3182_, v_msg_3183_, v_resStartStop_3184_, v___y_3185_, v___y_3186_);
lean_dec(v___y_3186_);
lean_dec_ref(v___y_3185_);
lean_dec_ref(v_opts_3180_);
return v_res_3190_;
}
}
static double _init_l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__1(void){
_start:
{
lean_object* v___x_3193_; double v___x_3194_; 
v___x_3193_ = lean_unsigned_to_nat(1000000000u);
v___x_3194_ = lean_float_of_nat(v___x_3193_);
return v___x_3194_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1(lean_object* v_decl_3195_, lean_object* v___x_3196_, uint8_t v___x_3197_, lean_object* v___x_3198_, lean_object* v___f_3199_, lean_object* v___y_3200_, lean_object* v___y_3201_){
_start:
{
lean_object* v___y_3204_; lean_object* v_a_3205_; lean_object* v___y_3218_; lean_object* v_a_3219_; lean_object* v_toCold_3231_; lean_object* v_options_3232_; uint8_t v_hasTrace_3233_; 
v_toCold_3231_ = lean_ctor_get(v___y_3200_, 0);
v_options_3232_ = lean_ctor_get(v_toCold_3231_, 2);
v_hasTrace_3233_ = lean_ctor_get_uint8(v_options_3232_, sizeof(void*)*1);
if (v_hasTrace_3233_ == 0)
{
lean_object* v_cancelTk_x3f_3234_; lean_object* v___x_3235_; 
lean_dec_ref(v___f_3199_);
lean_dec_ref(v___x_3198_);
lean_dec(v___x_3196_);
v_cancelTk_x3f_3234_ = lean_ctor_get(v_toCold_3231_, 10);
lean_inc(v_decl_3195_);
v___x_3235_ = l_Lean_warnIfUsesSorry(v_decl_3195_, v___y_3200_, v___y_3201_);
if (lean_obj_tag(v___x_3235_) == 0)
{
lean_object* v___x_3236_; 
lean_dec_ref_known(v___x_3235_, 1);
lean_inc(v_decl_3195_);
v___x_3236_ = l_Lean_checkTrustEvalAsAxioms(v_decl_3195_, v___y_3200_, v___y_3201_);
if (lean_obj_tag(v___x_3236_) == 0)
{
lean_object* v___x_3237_; lean_object* v_env_3238_; lean_object* v___x_3239_; lean_object* v___x_3240_; lean_object* v___x_3241_; 
lean_dec_ref_known(v___x_3236_, 1);
v___x_3237_ = lean_st_ref_get(v___y_3201_);
v_env_3238_ = lean_ctor_get(v___x_3237_, 0);
lean_inc_ref(v_env_3238_);
lean_dec(v___x_3237_);
v___x_3239_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_3200_);
v___x_3240_ = l___private_Lean_AddDecl_0__Lean_Environment_addDeclAux(v_env_3238_, v___x_3239_, v_decl_3195_, v_cancelTk_x3f_3234_);
lean_dec_ref(v___x_3239_);
v___x_3241_ = l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___redArg(v___x_3240_, v___y_3200_, v___y_3201_);
if (lean_obj_tag(v___x_3241_) == 0)
{
lean_object* v_a_3242_; lean_object* v___x_3243_; 
lean_dec(v_decl_3195_);
v_a_3242_ = lean_ctor_get(v___x_3241_, 0);
lean_inc(v_a_3242_);
lean_dec_ref_known(v___x_3241_, 1);
v___x_3243_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v_a_3242_, v___y_3201_);
return v___x_3243_;
}
else
{
lean_object* v_a_3244_; lean_object* v___x_3246_; uint8_t v_isShared_3247_; uint8_t v_isSharedCheck_3251_; 
v_a_3244_ = lean_ctor_get(v___x_3241_, 0);
v_isSharedCheck_3251_ = !lean_is_exclusive(v___x_3241_);
if (v_isSharedCheck_3251_ == 0)
{
v___x_3246_ = v___x_3241_;
v_isShared_3247_ = v_isSharedCheck_3251_;
goto v_resetjp_3245_;
}
else
{
lean_inc(v_a_3244_);
lean_dec(v___x_3241_);
v___x_3246_ = lean_box(0);
v_isShared_3247_ = v_isSharedCheck_3251_;
goto v_resetjp_3245_;
}
v_resetjp_3245_:
{
lean_object* v___x_3249_; 
lean_inc(v_a_3244_);
if (v_isShared_3247_ == 0)
{
v___x_3249_ = v___x_3246_;
goto v_reusejp_3248_;
}
else
{
lean_object* v_reuseFailAlloc_3250_; 
v_reuseFailAlloc_3250_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3250_, 0, v_a_3244_);
v___x_3249_ = v_reuseFailAlloc_3250_;
goto v_reusejp_3248_;
}
v_reusejp_3248_:
{
v___y_3218_ = v___x_3249_;
v_a_3219_ = v_a_3244_;
goto v___jp_3217_;
}
}
}
}
else
{
lean_dec(v_decl_3195_);
return v___x_3236_;
}
}
else
{
lean_dec(v_decl_3195_);
return v___x_3235_;
}
}
else
{
lean_object* v_cancelTk_x3f_3252_; lean_object* v_inheritedTraceOptions_3253_; lean_object* v___x_3254_; lean_object* v___x_3255_; uint8_t v___x_3256_; lean_object* v___y_3258_; lean_object* v___y_3259_; lean_object* v_a_3260_; lean_object* v___y_3273_; lean_object* v___y_3274_; lean_object* v_a_3275_; lean_object* v___y_3278_; lean_object* v___y_3279_; lean_object* v_a_3280_; lean_object* v___y_3286_; lean_object* v___y_3287_; lean_object* v_a_3288_; lean_object* v___y_3298_; lean_object* v___y_3299_; lean_object* v_a_3300_; lean_object* v___y_3303_; lean_object* v___y_3304_; lean_object* v_a_3305_; 
v_cancelTk_x3f_3252_ = lean_ctor_get(v_toCold_3231_, 10);
v_inheritedTraceOptions_3253_ = lean_ctor_get(v_toCold_3231_, 11);
v___x_3254_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0));
lean_inc(v___x_3196_);
v___x_3255_ = l_Lean_Name_append(v___x_3254_, v___x_3196_);
v___x_3256_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3253_, v_options_3232_, v___x_3255_);
lean_dec(v___x_3255_);
if (v___x_3256_ == 0)
{
lean_object* v___x_3357_; uint8_t v___x_3358_; 
v___x_3357_ = l_Lean_trace_profiler;
v___x_3358_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v_options_3232_, v___x_3357_);
if (v___x_3358_ == 0)
{
lean_object* v___x_3359_; 
lean_dec_ref(v___f_3199_);
lean_dec_ref(v___x_3198_);
lean_dec(v___x_3196_);
lean_inc(v_decl_3195_);
v___x_3359_ = l_Lean_warnIfUsesSorry(v_decl_3195_, v___y_3200_, v___y_3201_);
if (lean_obj_tag(v___x_3359_) == 0)
{
lean_object* v___x_3360_; 
lean_dec_ref_known(v___x_3359_, 1);
lean_inc(v_decl_3195_);
v___x_3360_ = l_Lean_checkTrustEvalAsAxioms(v_decl_3195_, v___y_3200_, v___y_3201_);
if (lean_obj_tag(v___x_3360_) == 0)
{
lean_object* v___x_3361_; lean_object* v_env_3362_; lean_object* v___x_3363_; lean_object* v___x_3364_; lean_object* v___x_3365_; 
lean_dec_ref_known(v___x_3360_, 1);
v___x_3361_ = lean_st_ref_get(v___y_3201_);
v_env_3362_ = lean_ctor_get(v___x_3361_, 0);
lean_inc_ref(v_env_3362_);
lean_dec(v___x_3361_);
v___x_3363_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_3200_);
v___x_3364_ = l___private_Lean_AddDecl_0__Lean_Environment_addDeclAux(v_env_3362_, v___x_3363_, v_decl_3195_, v_cancelTk_x3f_3252_);
lean_dec_ref(v___x_3363_);
v___x_3365_ = l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___redArg(v___x_3364_, v___y_3200_, v___y_3201_);
if (lean_obj_tag(v___x_3365_) == 0)
{
lean_object* v_a_3366_; lean_object* v___x_3367_; 
lean_dec(v_decl_3195_);
v_a_3366_ = lean_ctor_get(v___x_3365_, 0);
lean_inc(v_a_3366_);
lean_dec_ref_known(v___x_3365_, 1);
v___x_3367_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v_a_3366_, v___y_3201_);
return v___x_3367_;
}
else
{
lean_object* v_a_3368_; lean_object* v___x_3370_; uint8_t v_isShared_3371_; uint8_t v_isSharedCheck_3375_; 
v_a_3368_ = lean_ctor_get(v___x_3365_, 0);
v_isSharedCheck_3375_ = !lean_is_exclusive(v___x_3365_);
if (v_isSharedCheck_3375_ == 0)
{
v___x_3370_ = v___x_3365_;
v_isShared_3371_ = v_isSharedCheck_3375_;
goto v_resetjp_3369_;
}
else
{
lean_inc(v_a_3368_);
lean_dec(v___x_3365_);
v___x_3370_ = lean_box(0);
v_isShared_3371_ = v_isSharedCheck_3375_;
goto v_resetjp_3369_;
}
v_resetjp_3369_:
{
lean_object* v___x_3373_; 
lean_inc(v_a_3368_);
if (v_isShared_3371_ == 0)
{
v___x_3373_ = v___x_3370_;
goto v_reusejp_3372_;
}
else
{
lean_object* v_reuseFailAlloc_3374_; 
v_reuseFailAlloc_3374_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3374_, 0, v_a_3368_);
v___x_3373_ = v_reuseFailAlloc_3374_;
goto v_reusejp_3372_;
}
v_reusejp_3372_:
{
v___y_3204_ = v___x_3373_;
v_a_3205_ = v_a_3368_;
goto v___jp_3203_;
}
}
}
}
else
{
lean_dec(v_decl_3195_);
return v___x_3360_;
}
}
else
{
lean_dec(v_decl_3195_);
return v___x_3359_;
}
}
else
{
goto v___jp_3310_;
}
}
else
{
goto v___jp_3310_;
}
v___jp_3257_:
{
lean_object* v___x_3261_; double v___x_3262_; double v___x_3263_; double v___x_3264_; double v___x_3265_; double v___x_3266_; lean_object* v___x_3267_; lean_object* v___x_3268_; lean_object* v___x_3269_; lean_object* v___x_3270_; lean_object* v___x_3271_; 
v___x_3261_ = lean_io_mono_nanos_now();
v___x_3262_ = lean_float_of_nat(v___y_3259_);
lean_dec(v___y_3259_);
v___x_3263_ = lean_float_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__1, &l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__1_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__1);
v___x_3264_ = lean_float_div(v___x_3262_, v___x_3263_);
v___x_3265_ = lean_float_of_nat(v___x_3261_);
lean_dec(v___x_3261_);
v___x_3266_ = lean_float_div(v___x_3265_, v___x_3263_);
v___x_3267_ = lean_box_float(v___x_3264_);
v___x_3268_ = lean_box_float(v___x_3266_);
v___x_3269_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3269_, 0, v___x_3267_);
lean_ctor_set(v___x_3269_, 1, v___x_3268_);
v___x_3270_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3270_, 0, v_a_3260_);
lean_ctor_set(v___x_3270_, 1, v___x_3269_);
v___x_3271_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2(v___x_3196_, v___x_3197_, v___x_3198_, v_options_3232_, v___x_3256_, v___y_3258_, v___f_3199_, v___x_3270_, v___y_3200_, v___y_3201_);
return v___x_3271_;
}
v___jp_3272_:
{
lean_object* v___x_3276_; 
v___x_3276_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3276_, 0, v_a_3275_);
v___y_3258_ = v___y_3274_;
v___y_3259_ = v___y_3273_;
v_a_3260_ = v___x_3276_;
goto v___jp_3257_;
}
v___jp_3277_:
{
uint8_t v___x_3281_; 
v___x_3281_ = l_Lean_Exception_isInterrupt(v_a_3280_);
if (v___x_3281_ == 0)
{
uint8_t v___x_3282_; 
lean_inc_ref(v_a_3280_);
v___x_3282_ = l_Lean_Exception_isRuntime(v_a_3280_);
if (v___x_3282_ == 0)
{
lean_object* v___x_3283_; 
v___x_3283_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom(v_decl_3195_, v___y_3200_, v___y_3201_);
if (lean_obj_tag(v___x_3283_) == 0)
{
lean_dec_ref_known(v___x_3283_, 1);
v___y_3273_ = v___y_3279_;
v___y_3274_ = v___y_3278_;
v_a_3275_ = v_a_3280_;
goto v___jp_3272_;
}
else
{
lean_object* v_a_3284_; 
lean_dec_ref(v_a_3280_);
v_a_3284_ = lean_ctor_get(v___x_3283_, 0);
lean_inc(v_a_3284_);
lean_dec_ref_known(v___x_3283_, 1);
v___y_3273_ = v___y_3279_;
v___y_3274_ = v___y_3278_;
v_a_3275_ = v_a_3284_;
goto v___jp_3272_;
}
}
else
{
lean_dec(v_decl_3195_);
v___y_3273_ = v___y_3279_;
v___y_3274_ = v___y_3278_;
v_a_3275_ = v_a_3280_;
goto v___jp_3272_;
}
}
else
{
lean_dec(v_decl_3195_);
v___y_3273_ = v___y_3279_;
v___y_3274_ = v___y_3278_;
v_a_3275_ = v_a_3280_;
goto v___jp_3272_;
}
}
v___jp_3285_:
{
lean_object* v___x_3289_; double v___x_3290_; double v___x_3291_; lean_object* v___x_3292_; lean_object* v___x_3293_; lean_object* v___x_3294_; lean_object* v___x_3295_; lean_object* v___x_3296_; 
v___x_3289_ = lean_io_get_num_heartbeats();
v___x_3290_ = lean_float_of_nat(v___y_3287_);
lean_dec(v___y_3287_);
v___x_3291_ = lean_float_of_nat(v___x_3289_);
lean_dec(v___x_3289_);
v___x_3292_ = lean_box_float(v___x_3290_);
v___x_3293_ = lean_box_float(v___x_3291_);
v___x_3294_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3294_, 0, v___x_3292_);
lean_ctor_set(v___x_3294_, 1, v___x_3293_);
v___x_3295_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3295_, 0, v_a_3288_);
lean_ctor_set(v___x_3295_, 1, v___x_3294_);
v___x_3296_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2(v___x_3196_, v___x_3197_, v___x_3198_, v_options_3232_, v___x_3256_, v___y_3286_, v___f_3199_, v___x_3295_, v___y_3200_, v___y_3201_);
return v___x_3296_;
}
v___jp_3297_:
{
lean_object* v___x_3301_; 
v___x_3301_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3301_, 0, v_a_3300_);
v___y_3286_ = v___y_3298_;
v___y_3287_ = v___y_3299_;
v_a_3288_ = v___x_3301_;
goto v___jp_3285_;
}
v___jp_3302_:
{
uint8_t v___x_3306_; 
v___x_3306_ = l_Lean_Exception_isInterrupt(v_a_3305_);
if (v___x_3306_ == 0)
{
uint8_t v___x_3307_; 
lean_inc_ref(v_a_3305_);
v___x_3307_ = l_Lean_Exception_isRuntime(v_a_3305_);
if (v___x_3307_ == 0)
{
lean_object* v___x_3308_; 
v___x_3308_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom(v_decl_3195_, v___y_3200_, v___y_3201_);
if (lean_obj_tag(v___x_3308_) == 0)
{
lean_dec_ref_known(v___x_3308_, 1);
v___y_3298_ = v___y_3303_;
v___y_3299_ = v___y_3304_;
v_a_3300_ = v_a_3305_;
goto v___jp_3297_;
}
else
{
lean_object* v_a_3309_; 
lean_dec_ref(v_a_3305_);
v_a_3309_ = lean_ctor_get(v___x_3308_, 0);
lean_inc(v_a_3309_);
lean_dec_ref_known(v___x_3308_, 1);
v___y_3298_ = v___y_3303_;
v___y_3299_ = v___y_3304_;
v_a_3300_ = v_a_3309_;
goto v___jp_3297_;
}
}
else
{
lean_dec(v_decl_3195_);
v___y_3298_ = v___y_3303_;
v___y_3299_ = v___y_3304_;
v_a_3300_ = v_a_3305_;
goto v___jp_3297_;
}
}
else
{
lean_dec(v_decl_3195_);
v___y_3298_ = v___y_3303_;
v___y_3299_ = v___y_3304_;
v_a_3300_ = v_a_3305_;
goto v___jp_3297_;
}
}
v___jp_3310_:
{
lean_object* v___x_3311_; lean_object* v_a_3312_; lean_object* v___x_3313_; uint8_t v___x_3314_; 
v___x_3311_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg(v___y_3201_);
v_a_3312_ = lean_ctor_get(v___x_3311_, 0);
lean_inc(v_a_3312_);
lean_dec_ref(v___x_3311_);
v___x_3313_ = l_Lean_trace_profiler_useHeartbeats;
v___x_3314_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v_options_3232_, v___x_3313_);
if (v___x_3314_ == 0)
{
lean_object* v___x_3315_; lean_object* v___x_3316_; 
v___x_3315_ = lean_io_mono_nanos_now();
lean_inc(v_decl_3195_);
v___x_3316_ = l_Lean_warnIfUsesSorry(v_decl_3195_, v___y_3200_, v___y_3201_);
if (lean_obj_tag(v___x_3316_) == 0)
{
lean_object* v___x_3317_; 
lean_dec_ref_known(v___x_3316_, 1);
lean_inc(v_decl_3195_);
v___x_3317_ = l_Lean_checkTrustEvalAsAxioms(v_decl_3195_, v___y_3200_, v___y_3201_);
if (lean_obj_tag(v___x_3317_) == 0)
{
lean_object* v___x_3318_; lean_object* v_env_3319_; lean_object* v___x_3320_; lean_object* v___x_3321_; lean_object* v___x_3322_; 
lean_dec_ref_known(v___x_3317_, 1);
v___x_3318_ = lean_st_ref_get(v___y_3201_);
v_env_3319_ = lean_ctor_get(v___x_3318_, 0);
lean_inc_ref(v_env_3319_);
lean_dec(v___x_3318_);
v___x_3320_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_3200_);
v___x_3321_ = l___private_Lean_AddDecl_0__Lean_Environment_addDeclAux(v_env_3319_, v___x_3320_, v_decl_3195_, v_cancelTk_x3f_3252_);
lean_dec_ref(v___x_3320_);
v___x_3322_ = l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___redArg(v___x_3321_, v___y_3200_, v___y_3201_);
if (lean_obj_tag(v___x_3322_) == 0)
{
lean_object* v_a_3323_; lean_object* v___x_3324_; lean_object* v_a_3325_; lean_object* v___x_3327_; uint8_t v_isShared_3328_; uint8_t v_isSharedCheck_3332_; 
lean_dec(v_decl_3195_);
v_a_3323_ = lean_ctor_get(v___x_3322_, 0);
lean_inc(v_a_3323_);
lean_dec_ref_known(v___x_3322_, 1);
v___x_3324_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v_a_3323_, v___y_3201_);
v_a_3325_ = lean_ctor_get(v___x_3324_, 0);
v_isSharedCheck_3332_ = !lean_is_exclusive(v___x_3324_);
if (v_isSharedCheck_3332_ == 0)
{
v___x_3327_ = v___x_3324_;
v_isShared_3328_ = v_isSharedCheck_3332_;
goto v_resetjp_3326_;
}
else
{
lean_inc(v_a_3325_);
lean_dec(v___x_3324_);
v___x_3327_ = lean_box(0);
v_isShared_3328_ = v_isSharedCheck_3332_;
goto v_resetjp_3326_;
}
v_resetjp_3326_:
{
lean_object* v___x_3330_; 
if (v_isShared_3328_ == 0)
{
lean_ctor_set_tag(v___x_3327_, 1);
v___x_3330_ = v___x_3327_;
goto v_reusejp_3329_;
}
else
{
lean_object* v_reuseFailAlloc_3331_; 
v_reuseFailAlloc_3331_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3331_, 0, v_a_3325_);
v___x_3330_ = v_reuseFailAlloc_3331_;
goto v_reusejp_3329_;
}
v_reusejp_3329_:
{
v___y_3258_ = v_a_3312_;
v___y_3259_ = v___x_3315_;
v_a_3260_ = v___x_3330_;
goto v___jp_3257_;
}
}
}
else
{
lean_object* v_a_3333_; 
v_a_3333_ = lean_ctor_get(v___x_3322_, 0);
lean_inc(v_a_3333_);
lean_dec_ref_known(v___x_3322_, 1);
v___y_3278_ = v_a_3312_;
v___y_3279_ = v___x_3315_;
v_a_3280_ = v_a_3333_;
goto v___jp_3277_;
}
}
else
{
lean_object* v_a_3334_; 
lean_dec(v_decl_3195_);
v_a_3334_ = lean_ctor_get(v___x_3317_, 0);
lean_inc(v_a_3334_);
lean_dec_ref_known(v___x_3317_, 1);
v___y_3273_ = v___x_3315_;
v___y_3274_ = v_a_3312_;
v_a_3275_ = v_a_3334_;
goto v___jp_3272_;
}
}
else
{
lean_object* v_a_3335_; 
lean_dec(v_decl_3195_);
v_a_3335_ = lean_ctor_get(v___x_3316_, 0);
lean_inc(v_a_3335_);
lean_dec_ref_known(v___x_3316_, 1);
v___y_3273_ = v___x_3315_;
v___y_3274_ = v_a_3312_;
v_a_3275_ = v_a_3335_;
goto v___jp_3272_;
}
}
else
{
lean_object* v___x_3336_; lean_object* v___x_3337_; 
v___x_3336_ = lean_io_get_num_heartbeats();
lean_inc(v_decl_3195_);
v___x_3337_ = l_Lean_warnIfUsesSorry(v_decl_3195_, v___y_3200_, v___y_3201_);
if (lean_obj_tag(v___x_3337_) == 0)
{
lean_object* v___x_3338_; 
lean_dec_ref_known(v___x_3337_, 1);
lean_inc(v_decl_3195_);
v___x_3338_ = l_Lean_checkTrustEvalAsAxioms(v_decl_3195_, v___y_3200_, v___y_3201_);
if (lean_obj_tag(v___x_3338_) == 0)
{
lean_object* v___x_3339_; lean_object* v_env_3340_; lean_object* v___x_3341_; lean_object* v___x_3342_; lean_object* v___x_3343_; 
lean_dec_ref_known(v___x_3338_, 1);
v___x_3339_ = lean_st_ref_get(v___y_3201_);
v_env_3340_ = lean_ctor_get(v___x_3339_, 0);
lean_inc_ref(v_env_3340_);
lean_dec(v___x_3339_);
v___x_3341_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_3200_);
v___x_3342_ = l___private_Lean_AddDecl_0__Lean_Environment_addDeclAux(v_env_3340_, v___x_3341_, v_decl_3195_, v_cancelTk_x3f_3252_);
lean_dec_ref(v___x_3341_);
v___x_3343_ = l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___redArg(v___x_3342_, v___y_3200_, v___y_3201_);
if (lean_obj_tag(v___x_3343_) == 0)
{
lean_object* v_a_3344_; lean_object* v___x_3345_; lean_object* v_a_3346_; lean_object* v___x_3348_; uint8_t v_isShared_3349_; uint8_t v_isSharedCheck_3353_; 
lean_dec(v_decl_3195_);
v_a_3344_ = lean_ctor_get(v___x_3343_, 0);
lean_inc(v_a_3344_);
lean_dec_ref_known(v___x_3343_, 1);
v___x_3345_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v_a_3344_, v___y_3201_);
v_a_3346_ = lean_ctor_get(v___x_3345_, 0);
v_isSharedCheck_3353_ = !lean_is_exclusive(v___x_3345_);
if (v_isSharedCheck_3353_ == 0)
{
v___x_3348_ = v___x_3345_;
v_isShared_3349_ = v_isSharedCheck_3353_;
goto v_resetjp_3347_;
}
else
{
lean_inc(v_a_3346_);
lean_dec(v___x_3345_);
v___x_3348_ = lean_box(0);
v_isShared_3349_ = v_isSharedCheck_3353_;
goto v_resetjp_3347_;
}
v_resetjp_3347_:
{
lean_object* v___x_3351_; 
if (v_isShared_3349_ == 0)
{
lean_ctor_set_tag(v___x_3348_, 1);
v___x_3351_ = v___x_3348_;
goto v_reusejp_3350_;
}
else
{
lean_object* v_reuseFailAlloc_3352_; 
v_reuseFailAlloc_3352_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3352_, 0, v_a_3346_);
v___x_3351_ = v_reuseFailAlloc_3352_;
goto v_reusejp_3350_;
}
v_reusejp_3350_:
{
v___y_3286_ = v_a_3312_;
v___y_3287_ = v___x_3336_;
v_a_3288_ = v___x_3351_;
goto v___jp_3285_;
}
}
}
else
{
lean_object* v_a_3354_; 
v_a_3354_ = lean_ctor_get(v___x_3343_, 0);
lean_inc(v_a_3354_);
lean_dec_ref_known(v___x_3343_, 1);
v___y_3303_ = v_a_3312_;
v___y_3304_ = v___x_3336_;
v_a_3305_ = v_a_3354_;
goto v___jp_3302_;
}
}
else
{
lean_object* v_a_3355_; 
lean_dec(v_decl_3195_);
v_a_3355_ = lean_ctor_get(v___x_3338_, 0);
lean_inc(v_a_3355_);
lean_dec_ref_known(v___x_3338_, 1);
v___y_3298_ = v_a_3312_;
v___y_3299_ = v___x_3336_;
v_a_3300_ = v_a_3355_;
goto v___jp_3297_;
}
}
else
{
lean_object* v_a_3356_; 
lean_dec(v_decl_3195_);
v_a_3356_ = lean_ctor_get(v___x_3337_, 0);
lean_inc(v_a_3356_);
lean_dec_ref_known(v___x_3337_, 1);
v___y_3298_ = v_a_3312_;
v___y_3299_ = v___x_3336_;
v_a_3300_ = v_a_3356_;
goto v___jp_3297_;
}
}
}
}
v___jp_3203_:
{
uint8_t v___x_3206_; 
v___x_3206_ = l_Lean_Exception_isInterrupt(v_a_3205_);
if (v___x_3206_ == 0)
{
uint8_t v___x_3207_; 
lean_inc_ref(v_a_3205_);
v___x_3207_ = l_Lean_Exception_isRuntime(v_a_3205_);
if (v___x_3207_ == 0)
{
lean_object* v___x_3208_; 
lean_dec_ref(v___y_3204_);
v___x_3208_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom(v_decl_3195_, v___y_3200_, v___y_3201_);
if (lean_obj_tag(v___x_3208_) == 0)
{
lean_object* v___x_3210_; uint8_t v_isShared_3211_; uint8_t v_isSharedCheck_3215_; 
v_isSharedCheck_3215_ = !lean_is_exclusive(v___x_3208_);
if (v_isSharedCheck_3215_ == 0)
{
lean_object* v_unused_3216_; 
v_unused_3216_ = lean_ctor_get(v___x_3208_, 0);
lean_dec(v_unused_3216_);
v___x_3210_ = v___x_3208_;
v_isShared_3211_ = v_isSharedCheck_3215_;
goto v_resetjp_3209_;
}
else
{
lean_dec(v___x_3208_);
v___x_3210_ = lean_box(0);
v_isShared_3211_ = v_isSharedCheck_3215_;
goto v_resetjp_3209_;
}
v_resetjp_3209_:
{
lean_object* v___x_3213_; 
if (v_isShared_3211_ == 0)
{
lean_ctor_set_tag(v___x_3210_, 1);
lean_ctor_set(v___x_3210_, 0, v_a_3205_);
v___x_3213_ = v___x_3210_;
goto v_reusejp_3212_;
}
else
{
lean_object* v_reuseFailAlloc_3214_; 
v_reuseFailAlloc_3214_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3214_, 0, v_a_3205_);
v___x_3213_ = v_reuseFailAlloc_3214_;
goto v_reusejp_3212_;
}
v_reusejp_3212_:
{
return v___x_3213_;
}
}
}
else
{
lean_dec_ref(v_a_3205_);
return v___x_3208_;
}
}
else
{
lean_dec_ref(v_a_3205_);
lean_dec(v_decl_3195_);
return v___y_3204_;
}
}
else
{
lean_dec_ref(v_a_3205_);
lean_dec(v_decl_3195_);
return v___y_3204_;
}
}
v___jp_3217_:
{
uint8_t v___x_3220_; 
v___x_3220_ = l_Lean_Exception_isInterrupt(v_a_3219_);
if (v___x_3220_ == 0)
{
uint8_t v___x_3221_; 
lean_inc_ref(v_a_3219_);
v___x_3221_ = l_Lean_Exception_isRuntime(v_a_3219_);
if (v___x_3221_ == 0)
{
lean_object* v___x_3222_; 
lean_dec_ref(v___y_3218_);
v___x_3222_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom(v_decl_3195_, v___y_3200_, v___y_3201_);
if (lean_obj_tag(v___x_3222_) == 0)
{
lean_object* v___x_3224_; uint8_t v_isShared_3225_; uint8_t v_isSharedCheck_3229_; 
v_isSharedCheck_3229_ = !lean_is_exclusive(v___x_3222_);
if (v_isSharedCheck_3229_ == 0)
{
lean_object* v_unused_3230_; 
v_unused_3230_ = lean_ctor_get(v___x_3222_, 0);
lean_dec(v_unused_3230_);
v___x_3224_ = v___x_3222_;
v_isShared_3225_ = v_isSharedCheck_3229_;
goto v_resetjp_3223_;
}
else
{
lean_dec(v___x_3222_);
v___x_3224_ = lean_box(0);
v_isShared_3225_ = v_isSharedCheck_3229_;
goto v_resetjp_3223_;
}
v_resetjp_3223_:
{
lean_object* v___x_3227_; 
if (v_isShared_3225_ == 0)
{
lean_ctor_set_tag(v___x_3224_, 1);
lean_ctor_set(v___x_3224_, 0, v_a_3219_);
v___x_3227_ = v___x_3224_;
goto v_reusejp_3226_;
}
else
{
lean_object* v_reuseFailAlloc_3228_; 
v_reuseFailAlloc_3228_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3228_, 0, v_a_3219_);
v___x_3227_ = v_reuseFailAlloc_3228_;
goto v_reusejp_3226_;
}
v_reusejp_3226_:
{
return v___x_3227_;
}
}
}
else
{
lean_dec_ref(v_a_3219_);
return v___x_3222_;
}
}
else
{
lean_dec_ref(v_a_3219_);
lean_dec(v_decl_3195_);
return v___y_3218_;
}
}
else
{
lean_dec_ref(v_a_3219_);
lean_dec(v_decl_3195_);
return v___y_3218_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___boxed(lean_object* v_decl_3376_, lean_object* v___x_3377_, lean_object* v___x_3378_, lean_object* v___x_3379_, lean_object* v___f_3380_, lean_object* v___y_3381_, lean_object* v___y_3382_, lean_object* v___y_3383_){
_start:
{
uint8_t v___x_8092__boxed_3384_; lean_object* v_res_3385_; 
v___x_8092__boxed_3384_ = lean_unbox(v___x_3378_);
v_res_3385_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1(v_decl_3376_, v___x_3377_, v___x_8092__boxed_3384_, v___x_3379_, v___f_3380_, v___y_3381_, v___y_3382_);
lean_dec(v___y_3382_);
lean_dec_ref(v___y_3381_);
return v_res_3385_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(lean_object* v_decl_3390_, lean_object* v_a_3391_, lean_object* v_a_3392_){
_start:
{
lean_object* v___f_3394_; lean_object* v___x_3395_; lean_object* v___x_3396_; lean_object* v___x_3397_; uint8_t v___x_3398_; lean_object* v___x_3399_; lean_object* v___x_3400_; lean_object* v___f_3401_; lean_object* v___x_3402_; lean_object* v___x_3403_; 
lean_inc(v_decl_3390_);
v___f_3394_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__0___boxed), 5, 1);
lean_closure_set(v___f_3394_, 0, v_decl_3390_);
v___x_3395_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_3391_);
v___x_3396_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___closed__0));
v___x_3397_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___closed__2));
v___x_3398_ = 1;
v___x_3399_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___closed__0));
v___x_3400_ = lean_box(v___x_3398_);
v___f_3401_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___boxed), 8, 5);
lean_closure_set(v___f_3401_, 0, v_decl_3390_);
lean_closure_set(v___f_3401_, 1, v___x_3397_);
lean_closure_set(v___f_3401_, 2, v___x_3400_);
lean_closure_set(v___f_3401_, 3, v___x_3399_);
lean_closure_set(v___f_3401_, 4, v___f_3394_);
v___x_3402_ = lean_box(0);
v___x_3403_ = l_Lean_profileitM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__3___redArg(v___x_3396_, v___x_3395_, v___f_3401_, v___x_3402_, v_a_3391_, v_a_3392_);
lean_dec_ref(v___x_3395_);
return v___x_3403_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___boxed(lean_object* v_decl_3404_, lean_object* v_a_3405_, lean_object* v_a_3406_, lean_object* v_a_3407_){
_start:
{
lean_object* v_res_3408_; 
v_res_3408_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_3404_, v_a_3405_, v_a_3406_);
lean_dec(v_a_3406_);
lean_dec_ref(v_a_3405_);
return v_res_3408_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__3(lean_object* v_00_u03b1_3409_, lean_object* v_x_3410_, lean_object* v___y_3411_, lean_object* v___y_3412_){
_start:
{
lean_object* v___x_3414_; 
v___x_3414_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__3___redArg(v_x_3410_);
return v___x_3414_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__3___boxed(lean_object* v_00_u03b1_3415_, lean_object* v_x_3416_, lean_object* v___y_3417_, lean_object* v___y_3418_, lean_object* v___y_3419_){
_start:
{
lean_object* v_res_3420_; 
v_res_3420_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__3(v_00_u03b1_3415_, v_x_3416_, v___y_3417_, v___y_3418_);
lean_dec(v___y_3418_);
lean_dec_ref(v___y_3417_);
return v_res_3420_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__0(lean_object* v___y_3421_, lean_object* v_a_3422_, lean_object* v_ref_3423_, lean_object* v_a_x3f_3424_){
_start:
{
lean_object* v___x_3426_; lean_object* v_env_3427_; lean_object* v___x_3428_; 
v___x_3426_ = lean_st_ref_get(v___y_3421_);
v_env_3427_ = lean_ctor_get(v___x_3426_, 0);
lean_inc_ref(v_env_3427_);
lean_dec(v___x_3426_);
v___x_3428_ = l_Lean_Environment_AddConstAsyncResult_commitCheckEnv(v_a_3422_, v_env_3427_);
if (lean_obj_tag(v___x_3428_) == 0)
{
lean_object* v_a_3429_; lean_object* v___x_3431_; uint8_t v_isShared_3432_; uint8_t v_isSharedCheck_3436_; 
lean_dec(v_ref_3423_);
v_a_3429_ = lean_ctor_get(v___x_3428_, 0);
v_isSharedCheck_3436_ = !lean_is_exclusive(v___x_3428_);
if (v_isSharedCheck_3436_ == 0)
{
v___x_3431_ = v___x_3428_;
v_isShared_3432_ = v_isSharedCheck_3436_;
goto v_resetjp_3430_;
}
else
{
lean_inc(v_a_3429_);
lean_dec(v___x_3428_);
v___x_3431_ = lean_box(0);
v_isShared_3432_ = v_isSharedCheck_3436_;
goto v_resetjp_3430_;
}
v_resetjp_3430_:
{
lean_object* v___x_3434_; 
if (v_isShared_3432_ == 0)
{
v___x_3434_ = v___x_3431_;
goto v_reusejp_3433_;
}
else
{
lean_object* v_reuseFailAlloc_3435_; 
v_reuseFailAlloc_3435_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3435_, 0, v_a_3429_);
v___x_3434_ = v_reuseFailAlloc_3435_;
goto v_reusejp_3433_;
}
v_reusejp_3433_:
{
return v___x_3434_;
}
}
}
else
{
lean_object* v_a_3437_; lean_object* v___x_3439_; uint8_t v_isShared_3440_; uint8_t v_isSharedCheck_3448_; 
v_a_3437_ = lean_ctor_get(v___x_3428_, 0);
v_isSharedCheck_3448_ = !lean_is_exclusive(v___x_3428_);
if (v_isSharedCheck_3448_ == 0)
{
v___x_3439_ = v___x_3428_;
v_isShared_3440_ = v_isSharedCheck_3448_;
goto v_resetjp_3438_;
}
else
{
lean_inc(v_a_3437_);
lean_dec(v___x_3428_);
v___x_3439_ = lean_box(0);
v_isShared_3440_ = v_isSharedCheck_3448_;
goto v_resetjp_3438_;
}
v_resetjp_3438_:
{
lean_object* v___x_3441_; lean_object* v___x_3442_; lean_object* v___x_3443_; lean_object* v___x_3444_; lean_object* v___x_3446_; 
v___x_3441_ = lean_io_error_to_string(v_a_3437_);
v___x_3442_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3442_, 0, v___x_3441_);
v___x_3443_ = l_Lean_MessageData_ofFormat(v___x_3442_);
v___x_3444_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3444_, 0, v_ref_3423_);
lean_ctor_set(v___x_3444_, 1, v___x_3443_);
if (v_isShared_3440_ == 0)
{
lean_ctor_set(v___x_3439_, 0, v___x_3444_);
v___x_3446_ = v___x_3439_;
goto v_reusejp_3445_;
}
else
{
lean_object* v_reuseFailAlloc_3447_; 
v_reuseFailAlloc_3447_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3447_, 0, v___x_3444_);
v___x_3446_ = v_reuseFailAlloc_3447_;
goto v_reusejp_3445_;
}
v_reusejp_3445_:
{
return v___x_3446_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__0___boxed(lean_object* v___y_3449_, lean_object* v_a_3450_, lean_object* v_ref_3451_, lean_object* v_a_x3f_3452_, lean_object* v___y_3453_){
_start:
{
lean_object* v_res_3454_; 
v_res_3454_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__0(v___y_3449_, v_a_3450_, v_ref_3451_, v_a_x3f_3452_);
lean_dec(v_a_x3f_3452_);
lean_dec(v___y_3449_);
return v_res_3454_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__1(lean_object* v___y_3455_, lean_object* v___y_3456_, lean_object* v_a_3457_, lean_object* v_a_x3f_3458_){
_start:
{
lean_object* v___x_3460_; lean_object* v_env_3461_; lean_object* v_ref_3462_; lean_object* v___x_3463_; 
v___x_3460_ = lean_st_ref_get(v___y_3455_);
v_env_3461_ = lean_ctor_get(v___x_3460_, 0);
lean_inc_ref(v_env_3461_);
lean_dec(v___x_3460_);
v_ref_3462_ = lean_ctor_get(v___y_3456_, 2);
v___x_3463_ = l_Lean_Environment_AddConstAsyncResult_commitCheckEnv(v_a_3457_, v_env_3461_);
if (lean_obj_tag(v___x_3463_) == 0)
{
lean_object* v_a_3464_; lean_object* v___x_3466_; uint8_t v_isShared_3467_; uint8_t v_isSharedCheck_3471_; 
v_a_3464_ = lean_ctor_get(v___x_3463_, 0);
v_isSharedCheck_3471_ = !lean_is_exclusive(v___x_3463_);
if (v_isSharedCheck_3471_ == 0)
{
v___x_3466_ = v___x_3463_;
v_isShared_3467_ = v_isSharedCheck_3471_;
goto v_resetjp_3465_;
}
else
{
lean_inc(v_a_3464_);
lean_dec(v___x_3463_);
v___x_3466_ = lean_box(0);
v_isShared_3467_ = v_isSharedCheck_3471_;
goto v_resetjp_3465_;
}
v_resetjp_3465_:
{
lean_object* v___x_3469_; 
if (v_isShared_3467_ == 0)
{
v___x_3469_ = v___x_3466_;
goto v_reusejp_3468_;
}
else
{
lean_object* v_reuseFailAlloc_3470_; 
v_reuseFailAlloc_3470_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3470_, 0, v_a_3464_);
v___x_3469_ = v_reuseFailAlloc_3470_;
goto v_reusejp_3468_;
}
v_reusejp_3468_:
{
return v___x_3469_;
}
}
}
else
{
lean_object* v_a_3472_; lean_object* v___x_3474_; uint8_t v_isShared_3475_; uint8_t v_isSharedCheck_3483_; 
v_a_3472_ = lean_ctor_get(v___x_3463_, 0);
v_isSharedCheck_3483_ = !lean_is_exclusive(v___x_3463_);
if (v_isSharedCheck_3483_ == 0)
{
v___x_3474_ = v___x_3463_;
v_isShared_3475_ = v_isSharedCheck_3483_;
goto v_resetjp_3473_;
}
else
{
lean_inc(v_a_3472_);
lean_dec(v___x_3463_);
v___x_3474_ = lean_box(0);
v_isShared_3475_ = v_isSharedCheck_3483_;
goto v_resetjp_3473_;
}
v_resetjp_3473_:
{
lean_object* v___x_3476_; lean_object* v___x_3477_; lean_object* v___x_3478_; lean_object* v___x_3479_; lean_object* v___x_3481_; 
v___x_3476_ = lean_io_error_to_string(v_a_3472_);
v___x_3477_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3477_, 0, v___x_3476_);
v___x_3478_ = l_Lean_MessageData_ofFormat(v___x_3477_);
lean_inc(v_ref_3462_);
v___x_3479_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3479_, 0, v_ref_3462_);
lean_ctor_set(v___x_3479_, 1, v___x_3478_);
if (v_isShared_3475_ == 0)
{
lean_ctor_set(v___x_3474_, 0, v___x_3479_);
v___x_3481_ = v___x_3474_;
goto v_reusejp_3480_;
}
else
{
lean_object* v_reuseFailAlloc_3482_; 
v_reuseFailAlloc_3482_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3482_, 0, v___x_3479_);
v___x_3481_ = v_reuseFailAlloc_3482_;
goto v_reusejp_3480_;
}
v_reusejp_3480_:
{
return v___x_3481_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__1___boxed(lean_object* v___y_3484_, lean_object* v___y_3485_, lean_object* v_a_3486_, lean_object* v_a_x3f_3487_, lean_object* v___y_3488_){
_start:
{
lean_object* v_res_3489_; 
v_res_3489_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__1(v___y_3484_, v___y_3485_, v_a_3486_, v_a_x3f_3487_);
lean_dec(v_a_x3f_3487_);
lean_dec_ref(v___y_3485_);
lean_dec(v___y_3484_);
return v_res_3489_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__2(lean_object* v_a_3490_, lean_object* v_asyncEnv_3491_, lean_object* v_decl_3492_, lean_object* v_x_3493_, lean_object* v___y_3494_, lean_object* v___y_3495_){
_start:
{
lean_object* v___x_3497_; lean_object* v_r_3498_; 
v___x_3497_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v_asyncEnv_3491_, v___y_3495_);
lean_dec_ref(v___x_3497_);
v_r_3498_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_3492_, v___y_3494_, v___y_3495_);
if (lean_obj_tag(v_r_3498_) == 0)
{
lean_object* v_a_3499_; lean_object* v___x_3501_; uint8_t v_isShared_3502_; uint8_t v_isSharedCheck_3515_; 
v_a_3499_ = lean_ctor_get(v_r_3498_, 0);
v_isSharedCheck_3515_ = !lean_is_exclusive(v_r_3498_);
if (v_isSharedCheck_3515_ == 0)
{
v___x_3501_ = v_r_3498_;
v_isShared_3502_ = v_isSharedCheck_3515_;
goto v_resetjp_3500_;
}
else
{
lean_inc(v_a_3499_);
lean_dec(v_r_3498_);
v___x_3501_ = lean_box(0);
v_isShared_3502_ = v_isSharedCheck_3515_;
goto v_resetjp_3500_;
}
v_resetjp_3500_:
{
lean_object* v___x_3504_; 
lean_inc(v_a_3499_);
if (v_isShared_3502_ == 0)
{
lean_ctor_set_tag(v___x_3501_, 1);
v___x_3504_ = v___x_3501_;
goto v_reusejp_3503_;
}
else
{
lean_object* v_reuseFailAlloc_3514_; 
v_reuseFailAlloc_3514_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3514_, 0, v_a_3499_);
v___x_3504_ = v_reuseFailAlloc_3514_;
goto v_reusejp_3503_;
}
v_reusejp_3503_:
{
lean_object* v___x_3505_; 
v___x_3505_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__1(v___y_3495_, v___y_3494_, v_a_3490_, v___x_3504_);
lean_dec_ref(v___x_3504_);
if (lean_obj_tag(v___x_3505_) == 0)
{
lean_object* v___x_3507_; uint8_t v_isShared_3508_; uint8_t v_isSharedCheck_3512_; 
v_isSharedCheck_3512_ = !lean_is_exclusive(v___x_3505_);
if (v_isSharedCheck_3512_ == 0)
{
lean_object* v_unused_3513_; 
v_unused_3513_ = lean_ctor_get(v___x_3505_, 0);
lean_dec(v_unused_3513_);
v___x_3507_ = v___x_3505_;
v_isShared_3508_ = v_isSharedCheck_3512_;
goto v_resetjp_3506_;
}
else
{
lean_dec(v___x_3505_);
v___x_3507_ = lean_box(0);
v_isShared_3508_ = v_isSharedCheck_3512_;
goto v_resetjp_3506_;
}
v_resetjp_3506_:
{
lean_object* v___x_3510_; 
if (v_isShared_3508_ == 0)
{
lean_ctor_set(v___x_3507_, 0, v_a_3499_);
v___x_3510_ = v___x_3507_;
goto v_reusejp_3509_;
}
else
{
lean_object* v_reuseFailAlloc_3511_; 
v_reuseFailAlloc_3511_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3511_, 0, v_a_3499_);
v___x_3510_ = v_reuseFailAlloc_3511_;
goto v_reusejp_3509_;
}
v_reusejp_3509_:
{
return v___x_3510_;
}
}
}
else
{
lean_dec(v_a_3499_);
return v___x_3505_;
}
}
}
}
else
{
lean_object* v_a_3516_; lean_object* v___x_3517_; lean_object* v___x_3518_; 
v_a_3516_ = lean_ctor_get(v_r_3498_, 0);
lean_inc(v_a_3516_);
lean_dec_ref_known(v_r_3498_, 1);
v___x_3517_ = lean_box(0);
v___x_3518_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__1(v___y_3495_, v___y_3494_, v_a_3490_, v___x_3517_);
if (lean_obj_tag(v___x_3518_) == 0)
{
lean_object* v___x_3520_; uint8_t v_isShared_3521_; uint8_t v_isSharedCheck_3525_; 
v_isSharedCheck_3525_ = !lean_is_exclusive(v___x_3518_);
if (v_isSharedCheck_3525_ == 0)
{
lean_object* v_unused_3526_; 
v_unused_3526_ = lean_ctor_get(v___x_3518_, 0);
lean_dec(v_unused_3526_);
v___x_3520_ = v___x_3518_;
v_isShared_3521_ = v_isSharedCheck_3525_;
goto v_resetjp_3519_;
}
else
{
lean_dec(v___x_3518_);
v___x_3520_ = lean_box(0);
v_isShared_3521_ = v_isSharedCheck_3525_;
goto v_resetjp_3519_;
}
v_resetjp_3519_:
{
lean_object* v___x_3523_; 
if (v_isShared_3521_ == 0)
{
lean_ctor_set_tag(v___x_3520_, 1);
lean_ctor_set(v___x_3520_, 0, v_a_3516_);
v___x_3523_ = v___x_3520_;
goto v_reusejp_3522_;
}
else
{
lean_object* v_reuseFailAlloc_3524_; 
v_reuseFailAlloc_3524_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3524_, 0, v_a_3516_);
v___x_3523_ = v_reuseFailAlloc_3524_;
goto v_reusejp_3522_;
}
v_reusejp_3522_:
{
return v___x_3523_;
}
}
}
else
{
lean_dec(v_a_3516_);
return v___x_3518_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__2___boxed(lean_object* v_a_3527_, lean_object* v_asyncEnv_3528_, lean_object* v_decl_3529_, lean_object* v_x_3530_, lean_object* v___y_3531_, lean_object* v___y_3532_, lean_object* v___y_3533_){
_start:
{
lean_object* v_res_3534_; 
v_res_3534_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__2(v_a_3527_, v_asyncEnv_3528_, v_decl_3529_, v_x_3530_, v___y_3531_, v___y_3532_);
lean_dec(v___y_3532_);
lean_dec_ref(v___y_3531_);
lean_dec_ref(v_x_3530_);
return v_res_3534_;
}
}
static lean_object* _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__3___closed__1(void){
_start:
{
lean_object* v___x_3536_; lean_object* v___x_3537_; 
v___x_3536_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__3___closed__0));
v___x_3537_ = l_Lean_stringToMessageData(v___x_3536_);
return v___x_3537_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__3(lean_object* v_decl_3538_, lean_object* v_x_3539_, lean_object* v___y_3540_, lean_object* v___y_3541_){
_start:
{
lean_object* v___x_3543_; lean_object* v___x_3544_; lean_object* v___x_3545_; lean_object* v___x_3546_; lean_object* v___x_3547_; lean_object* v___x_3548_; lean_object* v___x_3549_; 
v___x_3543_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__3___closed__1, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__3___closed__1_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__3___closed__1);
v___x_3544_ = l_Lean_Declaration_getNames(v_decl_3538_);
v___x_3545_ = lean_box(0);
v___x_3546_ = l_List_mapTR_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__0(v___x_3544_, v___x_3545_);
v___x_3547_ = l_Lean_MessageData_ofList(v___x_3546_);
v___x_3548_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3548_, 0, v___x_3543_);
lean_ctor_set(v___x_3548_, 1, v___x_3547_);
v___x_3549_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3549_, 0, v___x_3548_);
return v___x_3549_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__3___boxed(lean_object* v_decl_3550_, lean_object* v_x_3551_, lean_object* v___y_3552_, lean_object* v___y_3553_, lean_object* v___y_3554_){
_start:
{
lean_object* v_res_3555_; 
v_res_3555_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__3(v_decl_3550_, v_x_3551_, v___y_3552_, v___y_3553_);
lean_dec(v___y_3553_);
lean_dec_ref(v___y_3552_);
lean_dec_ref(v_x_3551_);
return v_res_3555_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(lean_object* v_cls_3558_, lean_object* v_msg_3559_, lean_object* v___y_3560_, lean_object* v___y_3561_){
_start:
{
lean_object* v_ref_3563_; lean_object* v___x_3564_; lean_object* v_a_3565_; lean_object* v___x_3567_; uint8_t v_isShared_3568_; uint8_t v_isSharedCheck_3610_; 
v_ref_3563_ = lean_ctor_get(v___y_3560_, 2);
v___x_3564_ = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12_spec__15(v_msg_3559_, v___y_3560_, v___y_3561_);
v_a_3565_ = lean_ctor_get(v___x_3564_, 0);
v_isSharedCheck_3610_ = !lean_is_exclusive(v___x_3564_);
if (v_isSharedCheck_3610_ == 0)
{
v___x_3567_ = v___x_3564_;
v_isShared_3568_ = v_isSharedCheck_3610_;
goto v_resetjp_3566_;
}
else
{
lean_inc(v_a_3565_);
lean_dec(v___x_3564_);
v___x_3567_ = lean_box(0);
v_isShared_3568_ = v_isSharedCheck_3610_;
goto v_resetjp_3566_;
}
v_resetjp_3566_:
{
lean_object* v___x_3569_; lean_object* v_traceState_3570_; lean_object* v_env_3571_; lean_object* v_nextMacroScope_3572_; lean_object* v_ngen_3573_; lean_object* v_auxDeclNGen_3574_; lean_object* v_cache_3575_; lean_object* v_recordedDeps_3576_; lean_object* v_messages_3577_; lean_object* v_infoState_3578_; lean_object* v_snapshotTasks_3579_; lean_object* v___x_3581_; uint8_t v_isShared_3582_; uint8_t v_isSharedCheck_3609_; 
v___x_3569_ = lean_st_ref_take(v___y_3561_);
v_traceState_3570_ = lean_ctor_get(v___x_3569_, 4);
v_env_3571_ = lean_ctor_get(v___x_3569_, 0);
v_nextMacroScope_3572_ = lean_ctor_get(v___x_3569_, 1);
v_ngen_3573_ = lean_ctor_get(v___x_3569_, 2);
v_auxDeclNGen_3574_ = lean_ctor_get(v___x_3569_, 3);
v_cache_3575_ = lean_ctor_get(v___x_3569_, 5);
v_recordedDeps_3576_ = lean_ctor_get(v___x_3569_, 6);
v_messages_3577_ = lean_ctor_get(v___x_3569_, 7);
v_infoState_3578_ = lean_ctor_get(v___x_3569_, 8);
v_snapshotTasks_3579_ = lean_ctor_get(v___x_3569_, 9);
v_isSharedCheck_3609_ = !lean_is_exclusive(v___x_3569_);
if (v_isSharedCheck_3609_ == 0)
{
v___x_3581_ = v___x_3569_;
v_isShared_3582_ = v_isSharedCheck_3609_;
goto v_resetjp_3580_;
}
else
{
lean_inc(v_snapshotTasks_3579_);
lean_inc(v_infoState_3578_);
lean_inc(v_messages_3577_);
lean_inc(v_recordedDeps_3576_);
lean_inc(v_cache_3575_);
lean_inc(v_traceState_3570_);
lean_inc(v_auxDeclNGen_3574_);
lean_inc(v_ngen_3573_);
lean_inc(v_nextMacroScope_3572_);
lean_inc(v_env_3571_);
lean_dec(v___x_3569_);
v___x_3581_ = lean_box(0);
v_isShared_3582_ = v_isSharedCheck_3609_;
goto v_resetjp_3580_;
}
v_resetjp_3580_:
{
uint64_t v_tid_3583_; lean_object* v_traces_3584_; lean_object* v___x_3586_; uint8_t v_isShared_3587_; uint8_t v_isSharedCheck_3608_; 
v_tid_3583_ = lean_ctor_get_uint64(v_traceState_3570_, sizeof(void*)*1);
v_traces_3584_ = lean_ctor_get(v_traceState_3570_, 0);
v_isSharedCheck_3608_ = !lean_is_exclusive(v_traceState_3570_);
if (v_isSharedCheck_3608_ == 0)
{
v___x_3586_ = v_traceState_3570_;
v_isShared_3587_ = v_isSharedCheck_3608_;
goto v_resetjp_3585_;
}
else
{
lean_inc(v_traces_3584_);
lean_dec(v_traceState_3570_);
v___x_3586_ = lean_box(0);
v_isShared_3587_ = v_isSharedCheck_3608_;
goto v_resetjp_3585_;
}
v_resetjp_3585_:
{
lean_object* v___x_3588_; lean_object* v___x_3589_; double v___x_3590_; uint8_t v___x_3591_; lean_object* v___x_3592_; lean_object* v___x_3593_; lean_object* v___x_3594_; lean_object* v___x_3595_; lean_object* v___x_3596_; lean_object* v___x_3597_; lean_object* v___x_3599_; 
v___x_3588_ = lean_box(0);
v___x_3589_ = lean_box(0);
v___x_3590_ = lean_float_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__0, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__0);
v___x_3591_ = 0;
v___x_3592_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___closed__0));
v___x_3593_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_3593_, 0, v_cls_3558_);
lean_ctor_set(v___x_3593_, 1, v___x_3589_);
lean_ctor_set(v___x_3593_, 2, v___x_3592_);
lean_ctor_set_float(v___x_3593_, sizeof(void*)*3, v___x_3590_);
lean_ctor_set_float(v___x_3593_, sizeof(void*)*3 + 8, v___x_3590_);
lean_ctor_set_uint8(v___x_3593_, sizeof(void*)*3 + 16, v___x_3591_);
v___x_3594_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0___closed__0));
v___x_3595_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v___x_3595_, 0, v___x_3593_);
lean_ctor_set(v___x_3595_, 1, v_a_3565_);
lean_ctor_set(v___x_3595_, 2, v___x_3594_);
lean_inc(v_ref_3563_);
v___x_3596_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3596_, 0, v_ref_3563_);
lean_ctor_set(v___x_3596_, 1, v___x_3595_);
v___x_3597_ = l_Lean_PersistentArray_push___redArg(v_traces_3584_, v___x_3596_);
if (v_isShared_3587_ == 0)
{
lean_ctor_set(v___x_3586_, 0, v___x_3597_);
v___x_3599_ = v___x_3586_;
goto v_reusejp_3598_;
}
else
{
lean_object* v_reuseFailAlloc_3607_; 
v_reuseFailAlloc_3607_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_3607_, 0, v___x_3597_);
lean_ctor_set_uint64(v_reuseFailAlloc_3607_, sizeof(void*)*1, v_tid_3583_);
v___x_3599_ = v_reuseFailAlloc_3607_;
goto v_reusejp_3598_;
}
v_reusejp_3598_:
{
lean_object* v___x_3601_; 
if (v_isShared_3582_ == 0)
{
lean_ctor_set(v___x_3581_, 4, v___x_3599_);
v___x_3601_ = v___x_3581_;
goto v_reusejp_3600_;
}
else
{
lean_object* v_reuseFailAlloc_3606_; 
v_reuseFailAlloc_3606_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3606_, 0, v_env_3571_);
lean_ctor_set(v_reuseFailAlloc_3606_, 1, v_nextMacroScope_3572_);
lean_ctor_set(v_reuseFailAlloc_3606_, 2, v_ngen_3573_);
lean_ctor_set(v_reuseFailAlloc_3606_, 3, v_auxDeclNGen_3574_);
lean_ctor_set(v_reuseFailAlloc_3606_, 4, v___x_3599_);
lean_ctor_set(v_reuseFailAlloc_3606_, 5, v_cache_3575_);
lean_ctor_set(v_reuseFailAlloc_3606_, 6, v_recordedDeps_3576_);
lean_ctor_set(v_reuseFailAlloc_3606_, 7, v_messages_3577_);
lean_ctor_set(v_reuseFailAlloc_3606_, 8, v_infoState_3578_);
lean_ctor_set(v_reuseFailAlloc_3606_, 9, v_snapshotTasks_3579_);
v___x_3601_ = v_reuseFailAlloc_3606_;
goto v_reusejp_3600_;
}
v_reusejp_3600_:
{
lean_object* v___x_3602_; lean_object* v___x_3604_; 
v___x_3602_ = lean_st_ref_put(v___y_3561_, v___x_3601_);
if (v_isShared_3568_ == 0)
{
lean_ctor_set(v___x_3567_, 0, v___x_3588_);
v___x_3604_ = v___x_3567_;
goto v_reusejp_3603_;
}
else
{
lean_object* v_reuseFailAlloc_3605_; 
v_reuseFailAlloc_3605_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3605_, 0, v___x_3588_);
v___x_3604_ = v_reuseFailAlloc_3605_;
goto v_reusejp_3603_;
}
v_reusejp_3603_:
{
return v___x_3604_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0___boxed(lean_object* v_cls_3611_, lean_object* v_msg_3612_, lean_object* v___y_3613_, lean_object* v___y_3614_, lean_object* v___y_3615_){
_start:
{
lean_object* v_res_3616_; 
v_res_3616_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_3611_, v_msg_3612_, v___y_3613_, v___y_3614_);
lean_dec(v___y_3614_);
lean_dec_ref(v___y_3613_);
return v_res_3616_;
}
}
static lean_object* _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4___closed__1(void){
_start:
{
lean_object* v___x_3618_; lean_object* v___x_3619_; 
v___x_3618_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4___closed__0));
v___x_3619_ = l_Lean_stringToMessageData(v___x_3618_);
return v___x_3619_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4(lean_object* v_decl_3620_, lean_object* v_cls_3621_, lean_object* v_x_3622_, lean_object* v___y_3623_, lean_object* v___y_3624_){
_start:
{
lean_object* v_toCold_3626_; lean_object* v_options_3627_; uint8_t v_hasTrace_3628_; 
v_toCold_3626_ = lean_ctor_get(v___y_3623_, 0);
v_options_3627_ = lean_ctor_get(v_toCold_3626_, 2);
v_hasTrace_3628_ = lean_ctor_get_uint8(v_options_3627_, sizeof(void*)*1);
if (v_hasTrace_3628_ == 0)
{
lean_object* v___x_3629_; 
lean_dec(v_cls_3621_);
v___x_3629_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_3620_, v___y_3623_, v___y_3624_);
return v___x_3629_;
}
else
{
lean_object* v_inheritedTraceOptions_3630_; lean_object* v___x_3631_; lean_object* v___x_3632_; uint8_t v___x_3633_; 
v_inheritedTraceOptions_3630_ = lean_ctor_get(v_toCold_3626_, 11);
v___x_3631_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0));
lean_inc(v_cls_3621_);
v___x_3632_ = l_Lean_Name_append(v___x_3631_, v_cls_3621_);
v___x_3633_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3630_, v_options_3627_, v___x_3632_);
lean_dec(v___x_3632_);
if (v___x_3633_ == 0)
{
lean_object* v___x_3634_; 
lean_dec(v_cls_3621_);
v___x_3634_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_3620_, v___y_3623_, v___y_3624_);
return v___x_3634_;
}
else
{
lean_object* v___x_3635_; lean_object* v___x_3636_; 
v___x_3635_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4___closed__1, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4___closed__1_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4___closed__1);
v___x_3636_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_3621_, v___x_3635_, v___y_3623_, v___y_3624_);
if (lean_obj_tag(v___x_3636_) == 0)
{
lean_object* v___x_3637_; 
lean_dec_ref_known(v___x_3636_, 1);
v___x_3637_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_3620_, v___y_3623_, v___y_3624_);
return v___x_3637_;
}
else
{
lean_dec(v_decl_3620_);
return v___x_3636_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4___boxed(lean_object* v_decl_3638_, lean_object* v_cls_3639_, lean_object* v_x_3640_, lean_object* v___y_3641_, lean_object* v___y_3642_, lean_object* v___y_3643_){
_start:
{
lean_object* v_res_3644_; 
v_res_3644_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4(v_decl_3638_, v_cls_3639_, v_x_3640_, v___y_3641_, v___y_3642_);
lean_dec(v___y_3642_);
lean_dec_ref(v___y_3641_);
lean_dec(v_x_3640_);
return v_res_3644_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3___redArg(lean_object* v_opt_3645_, lean_object* v___y_3646_){
_start:
{
lean_object* v___x_3648_; uint8_t v___x_3649_; lean_object* v___x_3650_; lean_object* v___x_3651_; 
v___x_3648_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_3646_);
v___x_3649_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v___x_3648_, v_opt_3645_);
lean_dec_ref(v___x_3648_);
v___x_3650_ = lean_box(v___x_3649_);
v___x_3651_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3651_, 0, v___x_3650_);
return v___x_3651_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3___redArg___boxed(lean_object* v_opt_3652_, lean_object* v___y_3653_, lean_object* v___y_3654_){
_start:
{
lean_object* v_res_3655_; 
v_res_3655_ = l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3___redArg(v_opt_3652_, v___y_3653_);
lean_dec_ref(v___y_3653_);
lean_dec_ref(v_opt_3652_);
return v_res_3655_;
}
}
LEAN_EXPORT uint8_t l_List_all___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__2(lean_object* v_x_3656_){
_start:
{
if (lean_obj_tag(v_x_3656_) == 0)
{
uint8_t v___x_3657_; 
v___x_3657_ = 1;
return v___x_3657_;
}
else
{
lean_object* v_head_3658_; lean_object* v_tail_3659_; uint8_t v___x_3660_; 
v_head_3658_ = lean_ctor_get(v_x_3656_, 0);
v_tail_3659_ = lean_ctor_get(v_x_3656_, 1);
v___x_3660_ = l_Lean_isPrivateName(v_head_3658_);
if (v___x_3660_ == 0)
{
return v___x_3660_;
}
else
{
v_x_3656_ = v_tail_3659_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_all___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__2___boxed(lean_object* v_x_3662_){
_start:
{
uint8_t v_res_3663_; lean_object* v_r_3664_; 
v_res_3663_ = l_List_all___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__2(v_x_3662_);
lean_dec(v_x_3662_);
v_r_3664_ = lean_box(v_res_3663_);
return v_r_3664_;
}
}
static lean_object* _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3(void){
_start:
{
lean_object* v___x_3670_; lean_object* v___x_3671_; 
v___x_3670_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__2));
v___x_3671_ = l_Lean_stringToMessageData(v___x_3670_);
return v___x_3671_;
}
}
static lean_object* _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5(void){
_start:
{
lean_object* v___x_3673_; lean_object* v___x_3674_; 
v___x_3673_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__4));
v___x_3674_ = l_Lean_stringToMessageData(v___x_3673_);
return v___x_3674_;
}
}
static lean_object* _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7(void){
_start:
{
lean_object* v___x_3676_; lean_object* v___x_3677_; 
v___x_3676_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__6));
v___x_3677_ = l_Lean_stringToMessageData(v___x_3676_);
return v___x_3677_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9(lean_object* v_decl_3678_, uint8_t v_hasTrace_3679_, uint8_t v___x_3680_, lean_object* v_cls_3681_, lean_object* v___x_3682_, lean_object* v___x_3683_, lean_object* v_____x_3684_, lean_object* v_exportedInfo_x3f_3685_, lean_object* v___y_3686_, lean_object* v___y_3687_){
_start:
{
lean_object* v___y_3690_; lean_object* v___y_3691_; lean_object* v_a_3692_; lean_object* v___y_3703_; lean_object* v___y_3704_; lean_object* v___y_3705_; lean_object* v___y_3706_; lean_object* v___y_3707_; lean_object* v___y_3708_; lean_object* v___y_3709_; lean_object* v___y_3710_; lean_object* v___y_3711_; lean_object* v___y_3712_; lean_object* v___y_3713_; lean_object* v_snd_3784_; lean_object* v_fst_3785_; lean_object* v___x_3787_; uint8_t v_isShared_3788_; uint8_t v_isSharedCheck_3916_; 
v_snd_3784_ = lean_ctor_get(v_____x_3684_, 1);
v_fst_3785_ = lean_ctor_get(v_____x_3684_, 0);
v_isSharedCheck_3916_ = !lean_is_exclusive(v_____x_3684_);
if (v_isSharedCheck_3916_ == 0)
{
v___x_3787_ = v_____x_3684_;
v_isShared_3788_ = v_isSharedCheck_3916_;
goto v_resetjp_3786_;
}
else
{
lean_inc(v_snd_3784_);
lean_inc(v_fst_3785_);
lean_dec(v_____x_3684_);
v___x_3787_ = lean_box(0);
v_isShared_3788_ = v_isSharedCheck_3916_;
goto v_resetjp_3786_;
}
v___jp_3689_:
{
lean_object* v___x_3693_; lean_object* v___x_3695_; uint8_t v_isShared_3696_; uint8_t v_isSharedCheck_3700_; 
v___x_3693_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_3690_, v___y_3691_);
v_isSharedCheck_3700_ = !lean_is_exclusive(v___x_3693_);
if (v_isSharedCheck_3700_ == 0)
{
lean_object* v_unused_3701_; 
v_unused_3701_ = lean_ctor_get(v___x_3693_, 0);
lean_dec(v_unused_3701_);
v___x_3695_ = v___x_3693_;
v_isShared_3696_ = v_isSharedCheck_3700_;
goto v_resetjp_3694_;
}
else
{
lean_dec(v___x_3693_);
v___x_3695_ = lean_box(0);
v_isShared_3696_ = v_isSharedCheck_3700_;
goto v_resetjp_3694_;
}
v_resetjp_3694_:
{
lean_object* v___x_3698_; 
if (v_isShared_3696_ == 0)
{
lean_ctor_set_tag(v___x_3695_, 1);
lean_ctor_set(v___x_3695_, 0, v_a_3692_);
v___x_3698_ = v___x_3695_;
goto v_reusejp_3697_;
}
else
{
lean_object* v_reuseFailAlloc_3699_; 
v_reuseFailAlloc_3699_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3699_, 0, v_a_3692_);
v___x_3698_ = v_reuseFailAlloc_3699_;
goto v_reusejp_3697_;
}
v_reusejp_3697_:
{
return v___x_3698_;
}
}
}
v___jp_3702_:
{
lean_object* v___x_3714_; 
lean_inc_ref(v___y_3703_);
v___x_3714_ = l_Lean_Environment_AddConstAsyncResult_commitConst(v___y_3704_, v___y_3703_, v___y_3712_, v___y_3713_);
if (lean_obj_tag(v___x_3714_) == 0)
{
lean_object* v___x_3715_; lean_object* v___x_3717_; uint8_t v_isShared_3718_; uint8_t v_isSharedCheck_3770_; 
lean_dec_ref_known(v___x_3714_, 1);
lean_dec(v___y_3708_);
lean_inc_ref(v___y_3709_);
v___x_3715_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_3709_, v___y_3711_);
v_isSharedCheck_3770_ = !lean_is_exclusive(v___x_3715_);
if (v_isSharedCheck_3770_ == 0)
{
lean_object* v_unused_3771_; 
v_unused_3771_ = lean_ctor_get(v___x_3715_, 0);
lean_dec(v_unused_3771_);
v___x_3717_ = v___x_3715_;
v_isShared_3718_ = v_isSharedCheck_3770_;
goto v_resetjp_3716_;
}
else
{
lean_dec(v___x_3715_);
v___x_3717_ = lean_box(0);
v_isShared_3718_ = v_isSharedCheck_3770_;
goto v_resetjp_3716_;
}
v_resetjp_3716_:
{
lean_object* v___x_3719_; lean_object* v___x_3720_; uint8_t v___x_3721_; 
v___x_3719_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_3707_);
v___x_3720_ = l_Lean_Elab_async;
v___x_3721_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v___x_3719_, v___x_3720_);
lean_dec_ref(v___x_3719_);
if (v___x_3721_ == 0)
{
lean_object* v___x_3722_; lean_object* v_r_3723_; 
lean_del_object(v___x_3717_);
lean_dec_ref(v___y_3706_);
lean_dec_ref(v___y_3705_);
v___x_3722_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_3703_, v___y_3711_);
lean_dec_ref(v___x_3722_);
v_r_3723_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_3678_, v___y_3707_, v___y_3711_);
if (lean_obj_tag(v_r_3723_) == 0)
{
lean_object* v_a_3724_; lean_object* v___x_3726_; uint8_t v_isShared_3727_; uint8_t v_isSharedCheck_3742_; 
v_a_3724_ = lean_ctor_get(v_r_3723_, 0);
v_isSharedCheck_3742_ = !lean_is_exclusive(v_r_3723_);
if (v_isSharedCheck_3742_ == 0)
{
v___x_3726_ = v_r_3723_;
v_isShared_3727_ = v_isSharedCheck_3742_;
goto v_resetjp_3725_;
}
else
{
lean_inc(v_a_3724_);
lean_dec(v_r_3723_);
v___x_3726_ = lean_box(0);
v_isShared_3727_ = v_isSharedCheck_3742_;
goto v_resetjp_3725_;
}
v_resetjp_3725_:
{
lean_object* v___x_3729_; 
lean_inc(v_a_3724_);
if (v_isShared_3727_ == 0)
{
lean_ctor_set_tag(v___x_3726_, 1);
v___x_3729_ = v___x_3726_;
goto v_reusejp_3728_;
}
else
{
lean_object* v_reuseFailAlloc_3741_; 
v_reuseFailAlloc_3741_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3741_, 0, v_a_3724_);
v___x_3729_ = v_reuseFailAlloc_3741_;
goto v_reusejp_3728_;
}
v_reusejp_3728_:
{
lean_object* v___x_3730_; 
v___x_3730_ = lean_apply_2(v___y_3710_, v___x_3729_, lean_box(0));
if (lean_obj_tag(v___x_3730_) == 0)
{
lean_object* v___x_3731_; lean_object* v___x_3733_; uint8_t v_isShared_3734_; uint8_t v_isSharedCheck_3738_; 
lean_dec_ref_known(v___x_3730_, 1);
v___x_3731_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_3709_, v___y_3711_);
v_isSharedCheck_3738_ = !lean_is_exclusive(v___x_3731_);
if (v_isSharedCheck_3738_ == 0)
{
lean_object* v_unused_3739_; 
v_unused_3739_ = lean_ctor_get(v___x_3731_, 0);
lean_dec(v_unused_3739_);
v___x_3733_ = v___x_3731_;
v_isShared_3734_ = v_isSharedCheck_3738_;
goto v_resetjp_3732_;
}
else
{
lean_dec(v___x_3731_);
v___x_3733_ = lean_box(0);
v_isShared_3734_ = v_isSharedCheck_3738_;
goto v_resetjp_3732_;
}
v_resetjp_3732_:
{
lean_object* v___x_3736_; 
if (v_isShared_3734_ == 0)
{
lean_ctor_set(v___x_3733_, 0, v_a_3724_);
v___x_3736_ = v___x_3733_;
goto v_reusejp_3735_;
}
else
{
lean_object* v_reuseFailAlloc_3737_; 
v_reuseFailAlloc_3737_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3737_, 0, v_a_3724_);
v___x_3736_ = v_reuseFailAlloc_3737_;
goto v_reusejp_3735_;
}
v_reusejp_3735_:
{
return v___x_3736_;
}
}
}
else
{
lean_object* v_a_3740_; 
lean_dec(v_a_3724_);
v_a_3740_ = lean_ctor_get(v___x_3730_, 0);
lean_inc(v_a_3740_);
lean_dec_ref_known(v___x_3730_, 1);
v___y_3690_ = v___y_3709_;
v___y_3691_ = v___y_3711_;
v_a_3692_ = v_a_3740_;
goto v___jp_3689_;
}
}
}
}
else
{
lean_object* v_a_3743_; lean_object* v___x_3744_; lean_object* v___x_3745_; 
v_a_3743_ = lean_ctor_get(v_r_3723_, 0);
lean_inc(v_a_3743_);
lean_dec_ref_known(v_r_3723_, 1);
v___x_3744_ = lean_box(0);
v___x_3745_ = lean_apply_2(v___y_3710_, v___x_3744_, lean_box(0));
if (lean_obj_tag(v___x_3745_) == 0)
{
lean_dec_ref_known(v___x_3745_, 1);
v___y_3690_ = v___y_3709_;
v___y_3691_ = v___y_3711_;
v_a_3692_ = v_a_3743_;
goto v___jp_3689_;
}
else
{
lean_object* v_a_3746_; 
lean_dec(v_a_3743_);
v_a_3746_ = lean_ctor_get(v___x_3745_, 0);
lean_inc(v_a_3746_);
lean_dec_ref_known(v___x_3745_, 1);
v___y_3690_ = v___y_3709_;
v___y_3691_ = v___y_3711_;
v_a_3692_ = v_a_3746_;
goto v___jp_3689_;
}
}
}
else
{
lean_object* v___x_3747_; lean_object* v___x_3749_; 
lean_dec_ref(v___y_3710_);
lean_dec_ref(v___y_3709_);
lean_dec_ref(v___y_3703_);
lean_dec(v_decl_3678_);
v___x_3747_ = l_IO_CancelToken_new();
if (v_isShared_3718_ == 0)
{
lean_ctor_set_tag(v___x_3717_, 1);
lean_ctor_set(v___x_3717_, 0, v___x_3747_);
v___x_3749_ = v___x_3717_;
goto v_reusejp_3748_;
}
else
{
lean_object* v_reuseFailAlloc_3769_; 
v_reuseFailAlloc_3769_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3769_, 0, v___x_3747_);
v___x_3749_ = v_reuseFailAlloc_3769_;
goto v_reusejp_3748_;
}
v_reusejp_3748_:
{
lean_object* v___x_3750_; lean_object* v___x_3751_; lean_object* v___x_3752_; lean_object* v___x_3753_; 
v___x_3750_ = lean_unsigned_to_nat(0u);
v___x_3751_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__1));
v___x_3752_ = l_Lean_Name_toString(v___x_3751_, v_hasTrace_3679_);
lean_inc_ref(v___x_3749_);
v___x_3753_ = l_Lean_Core_wrapAsyncAsSnapshot___redArg(v___y_3705_, v___x_3749_, v___x_3752_, v___y_3707_, v___y_3711_);
if (lean_obj_tag(v___x_3753_) == 0)
{
lean_object* v_a_3754_; lean_object* v_checked_3755_; lean_object* v___x_3756_; lean_object* v___x_3757_; lean_object* v___x_3758_; lean_object* v___x_3759_; lean_object* v___x_3760_; 
v_a_3754_ = lean_ctor_get(v___x_3753_, 0);
lean_inc(v_a_3754_);
lean_dec_ref_known(v___x_3753_, 1);
v_checked_3755_ = lean_ctor_get(v___y_3706_, 2);
lean_inc_ref(v_checked_3755_);
lean_dec_ref(v___y_3706_);
v___x_3756_ = lean_io_map_task(v_a_3754_, v_checked_3755_, v___x_3750_, v___x_3680_);
v___x_3757_ = lean_box(0);
v___x_3758_ = lean_box(2);
v___x_3759_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3759_, 0, v___x_3757_);
lean_ctor_set(v___x_3759_, 1, v___x_3758_);
lean_ctor_set(v___x_3759_, 2, v___x_3749_);
lean_ctor_set(v___x_3759_, 3, v___x_3756_);
v___x_3760_ = l_Lean_Core_logSnapshotTask___redArg(v___x_3759_, v___y_3711_);
return v___x_3760_;
}
else
{
lean_object* v_a_3761_; lean_object* v___x_3763_; uint8_t v_isShared_3764_; uint8_t v_isSharedCheck_3768_; 
lean_dec_ref(v___x_3749_);
lean_dec_ref(v___y_3706_);
v_a_3761_ = lean_ctor_get(v___x_3753_, 0);
v_isSharedCheck_3768_ = !lean_is_exclusive(v___x_3753_);
if (v_isSharedCheck_3768_ == 0)
{
v___x_3763_ = v___x_3753_;
v_isShared_3764_ = v_isSharedCheck_3768_;
goto v_resetjp_3762_;
}
else
{
lean_inc(v_a_3761_);
lean_dec(v___x_3753_);
v___x_3763_ = lean_box(0);
v_isShared_3764_ = v_isSharedCheck_3768_;
goto v_resetjp_3762_;
}
v_resetjp_3762_:
{
lean_object* v___x_3766_; 
if (v_isShared_3764_ == 0)
{
v___x_3766_ = v___x_3763_;
goto v_reusejp_3765_;
}
else
{
lean_object* v_reuseFailAlloc_3767_; 
v_reuseFailAlloc_3767_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3767_, 0, v_a_3761_);
v___x_3766_ = v_reuseFailAlloc_3767_;
goto v_reusejp_3765_;
}
v_reusejp_3765_:
{
return v___x_3766_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_3772_; lean_object* v___x_3774_; uint8_t v_isShared_3775_; uint8_t v_isSharedCheck_3783_; 
lean_dec_ref(v___y_3710_);
lean_dec_ref(v___y_3709_);
lean_dec_ref(v___y_3706_);
lean_dec_ref(v___y_3705_);
lean_dec_ref(v___y_3703_);
lean_dec(v_decl_3678_);
v_a_3772_ = lean_ctor_get(v___x_3714_, 0);
v_isSharedCheck_3783_ = !lean_is_exclusive(v___x_3714_);
if (v_isSharedCheck_3783_ == 0)
{
v___x_3774_ = v___x_3714_;
v_isShared_3775_ = v_isSharedCheck_3783_;
goto v_resetjp_3773_;
}
else
{
lean_inc(v_a_3772_);
lean_dec(v___x_3714_);
v___x_3774_ = lean_box(0);
v_isShared_3775_ = v_isSharedCheck_3783_;
goto v_resetjp_3773_;
}
v_resetjp_3773_:
{
lean_object* v___x_3776_; lean_object* v___x_3777_; lean_object* v___x_3778_; lean_object* v___x_3779_; lean_object* v___x_3781_; 
v___x_3776_ = lean_io_error_to_string(v_a_3772_);
v___x_3777_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3777_, 0, v___x_3776_);
v___x_3778_ = l_Lean_MessageData_ofFormat(v___x_3777_);
v___x_3779_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3779_, 0, v___y_3708_);
lean_ctor_set(v___x_3779_, 1, v___x_3778_);
if (v_isShared_3775_ == 0)
{
lean_ctor_set(v___x_3774_, 0, v___x_3779_);
v___x_3781_ = v___x_3774_;
goto v_reusejp_3780_;
}
else
{
lean_object* v_reuseFailAlloc_3782_; 
v_reuseFailAlloc_3782_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3782_, 0, v___x_3779_);
v___x_3781_ = v_reuseFailAlloc_3782_;
goto v_reusejp_3780_;
}
v_reusejp_3780_:
{
return v___x_3781_;
}
}
}
}
v_resetjp_3786_:
{
lean_object* v_fst_3789_; lean_object* v_snd_3790_; lean_object* v___x_3792_; uint8_t v_isShared_3793_; uint8_t v_isSharedCheck_3915_; 
v_fst_3789_ = lean_ctor_get(v_snd_3784_, 0);
v_snd_3790_ = lean_ctor_get(v_snd_3784_, 1);
v_isSharedCheck_3915_ = !lean_is_exclusive(v_snd_3784_);
if (v_isSharedCheck_3915_ == 0)
{
v___x_3792_ = v_snd_3784_;
v_isShared_3793_ = v_isSharedCheck_3915_;
goto v_resetjp_3791_;
}
else
{
lean_inc(v_snd_3790_);
lean_inc(v_fst_3789_);
lean_dec(v_snd_3784_);
v___x_3792_ = lean_box(0);
v_isShared_3793_ = v_isSharedCheck_3915_;
goto v_resetjp_3791_;
}
v_resetjp_3791_:
{
lean_object* v___y_3795_; lean_object* v___y_3796_; lean_object* v___y_3797_; lean_object* v___y_3798_; lean_object* v___y_3799_; lean_object* v_exportedInfo_x3f_3824_; lean_object* v___y_3825_; lean_object* v___y_3826_; lean_object* v___y_3836_; lean_object* v___y_3837_; lean_object* v___y_3840_; lean_object* v___y_3841_; lean_object* v___y_3844_; lean_object* v___y_3845_; lean_object* v___x_3905_; lean_object* v_env_3906_; uint8_t v___x_3907_; 
v___x_3905_ = lean_st_ref_get(v___y_3687_);
v_env_3906_ = lean_ctor_get(v___x_3905_, 0);
lean_inc_ref(v_env_3906_);
lean_dec(v___x_3905_);
v___x_3907_ = l_Lean_Environment_containsOnBranch(v_env_3906_, v_fst_3785_);
lean_dec_ref(v_env_3906_);
if (v___x_3907_ == 0)
{
lean_del_object(v___x_3787_);
v___y_3844_ = v___y_3686_;
v___y_3845_ = v___y_3687_;
goto v___jp_3843_;
}
else
{
lean_object* v___x_3908_; lean_object* v_env_3909_; lean_object* v___x_3910_; lean_object* v___x_3912_; 
lean_del_object(v___x_3792_);
lean_dec(v_snd_3790_);
lean_dec(v_fst_3789_);
lean_dec(v_exportedInfo_x3f_3685_);
lean_dec(v___x_3683_);
lean_dec_ref(v___x_3682_);
lean_dec(v_cls_3681_);
lean_dec(v_decl_3678_);
v___x_3908_ = lean_st_ref_get(v___y_3687_);
v_env_3909_ = lean_ctor_get(v___x_3908_, 0);
lean_inc_ref(v_env_3909_);
lean_dec(v___x_3908_);
v___x_3910_ = lean_elab_environment_to_kernel_env(v_env_3909_);
lean_dec_ref(v_env_3909_);
if (v_isShared_3788_ == 0)
{
lean_ctor_set_tag(v___x_3787_, 1);
lean_ctor_set(v___x_3787_, 1, v_fst_3785_);
lean_ctor_set(v___x_3787_, 0, v___x_3910_);
v___x_3912_ = v___x_3787_;
goto v_reusejp_3911_;
}
else
{
lean_object* v_reuseFailAlloc_3914_; 
v_reuseFailAlloc_3914_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3914_, 0, v___x_3910_);
lean_ctor_set(v_reuseFailAlloc_3914_, 1, v_fst_3785_);
v___x_3912_ = v_reuseFailAlloc_3914_;
goto v_reusejp_3911_;
}
v_reusejp_3911_:
{
lean_object* v___x_3913_; 
v___x_3913_ = l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0___redArg(v___x_3912_, v___y_3686_, v___y_3687_);
return v___x_3913_;
}
}
v___jp_3794_:
{
lean_object* v_ref_3800_; uint8_t v___x_3801_; lean_object* v___x_3802_; 
v_ref_3800_ = lean_ctor_get(v___y_3796_, 2);
v___x_3801_ = lean_unbox(v_snd_3790_);
lean_dec(v_snd_3790_);
lean_inc_ref(v___y_3798_);
v___x_3802_ = l_Lean_Environment_addConstAsync(v___y_3798_, v_fst_3785_, v___x_3801_, v___y_3799_, v___x_3680_, v_hasTrace_3679_);
if (lean_obj_tag(v___x_3802_) == 0)
{
lean_object* v_a_3803_; lean_object* v_mainEnv_3804_; lean_object* v_asyncEnv_3805_; lean_object* v___f_3806_; lean_object* v___f_3807_; lean_object* v___x_3808_; 
lean_del_object(v___x_3792_);
v_a_3803_ = lean_ctor_get(v___x_3802_, 0);
lean_inc_n(v_a_3803_, 3);
lean_dec_ref_known(v___x_3802_, 1);
v_mainEnv_3804_ = lean_ctor_get(v_a_3803_, 0);
lean_inc_ref(v_mainEnv_3804_);
v_asyncEnv_3805_ = lean_ctor_get(v_a_3803_, 1);
lean_inc_ref_n(v_asyncEnv_3805_, 2);
lean_inc(v_ref_3800_);
lean_inc(v___y_3797_);
v___f_3806_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__0___boxed), 5, 3);
lean_closure_set(v___f_3806_, 0, v___y_3797_);
lean_closure_set(v___f_3806_, 1, v_a_3803_);
lean_closure_set(v___f_3806_, 2, v_ref_3800_);
lean_inc(v_decl_3678_);
v___f_3807_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__2___boxed), 7, 3);
lean_closure_set(v___f_3807_, 0, v_a_3803_);
lean_closure_set(v___f_3807_, 1, v_asyncEnv_3805_);
lean_closure_set(v___f_3807_, 2, v_decl_3678_);
v___x_3808_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3808_, 0, v_fst_3789_);
if (lean_obj_tag(v___y_3795_) == 0)
{
lean_inc_ref(v___x_3808_);
lean_inc(v_ref_3800_);
v___y_3703_ = v_asyncEnv_3805_;
v___y_3704_ = v_a_3803_;
v___y_3705_ = v___f_3807_;
v___y_3706_ = v___y_3798_;
v___y_3707_ = v___y_3796_;
v___y_3708_ = v_ref_3800_;
v___y_3709_ = v_mainEnv_3804_;
v___y_3710_ = v___f_3806_;
v___y_3711_ = v___y_3797_;
v___y_3712_ = v___x_3808_;
v___y_3713_ = v___x_3808_;
goto v___jp_3702_;
}
else
{
lean_inc(v_ref_3800_);
v___y_3703_ = v_asyncEnv_3805_;
v___y_3704_ = v_a_3803_;
v___y_3705_ = v___f_3807_;
v___y_3706_ = v___y_3798_;
v___y_3707_ = v___y_3796_;
v___y_3708_ = v_ref_3800_;
v___y_3709_ = v_mainEnv_3804_;
v___y_3710_ = v___f_3806_;
v___y_3711_ = v___y_3797_;
v___y_3712_ = v___x_3808_;
v___y_3713_ = v___y_3795_;
goto v___jp_3702_;
}
}
else
{
lean_object* v_a_3809_; lean_object* v___x_3811_; uint8_t v_isShared_3812_; uint8_t v_isSharedCheck_3822_; 
lean_dec_ref(v___y_3798_);
lean_dec(v___y_3795_);
lean_dec(v_fst_3789_);
lean_dec(v_decl_3678_);
v_a_3809_ = lean_ctor_get(v___x_3802_, 0);
v_isSharedCheck_3822_ = !lean_is_exclusive(v___x_3802_);
if (v_isSharedCheck_3822_ == 0)
{
v___x_3811_ = v___x_3802_;
v_isShared_3812_ = v_isSharedCheck_3822_;
goto v_resetjp_3810_;
}
else
{
lean_inc(v_a_3809_);
lean_dec(v___x_3802_);
v___x_3811_ = lean_box(0);
v_isShared_3812_ = v_isSharedCheck_3822_;
goto v_resetjp_3810_;
}
v_resetjp_3810_:
{
lean_object* v___x_3813_; lean_object* v___x_3814_; lean_object* v___x_3815_; lean_object* v___x_3817_; 
v___x_3813_ = lean_io_error_to_string(v_a_3809_);
v___x_3814_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3814_, 0, v___x_3813_);
v___x_3815_ = l_Lean_MessageData_ofFormat(v___x_3814_);
lean_inc(v_ref_3800_);
if (v_isShared_3793_ == 0)
{
lean_ctor_set(v___x_3792_, 1, v___x_3815_);
lean_ctor_set(v___x_3792_, 0, v_ref_3800_);
v___x_3817_ = v___x_3792_;
goto v_reusejp_3816_;
}
else
{
lean_object* v_reuseFailAlloc_3821_; 
v_reuseFailAlloc_3821_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3821_, 0, v_ref_3800_);
lean_ctor_set(v_reuseFailAlloc_3821_, 1, v___x_3815_);
v___x_3817_ = v_reuseFailAlloc_3821_;
goto v_reusejp_3816_;
}
v_reusejp_3816_:
{
lean_object* v___x_3819_; 
if (v_isShared_3812_ == 0)
{
lean_ctor_set(v___x_3811_, 0, v___x_3817_);
v___x_3819_ = v___x_3811_;
goto v_reusejp_3818_;
}
else
{
lean_object* v_reuseFailAlloc_3820_; 
v_reuseFailAlloc_3820_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3820_, 0, v___x_3817_);
v___x_3819_ = v_reuseFailAlloc_3820_;
goto v_reusejp_3818_;
}
v_reusejp_3818_:
{
return v___x_3819_;
}
}
}
}
}
v___jp_3823_:
{
lean_object* v___x_3827_; 
v___x_3827_ = lean_st_ref_get(v___y_3826_);
if (lean_obj_tag(v_exportedInfo_x3f_3824_) == 0)
{
lean_object* v_env_3828_; lean_object* v___x_3829_; 
v_env_3828_ = lean_ctor_get(v___x_3827_, 0);
lean_inc_ref(v_env_3828_);
lean_dec(v___x_3827_);
v___x_3829_ = lean_box(0);
v___y_3795_ = v_exportedInfo_x3f_3824_;
v___y_3796_ = v___y_3825_;
v___y_3797_ = v___y_3826_;
v___y_3798_ = v_env_3828_;
v___y_3799_ = v___x_3829_;
goto v___jp_3794_;
}
else
{
lean_object* v_env_3830_; lean_object* v_val_3831_; uint8_t v___x_3832_; lean_object* v___x_3833_; lean_object* v___x_3834_; 
v_env_3830_ = lean_ctor_get(v___x_3827_, 0);
lean_inc_ref(v_env_3830_);
lean_dec(v___x_3827_);
v_val_3831_ = lean_ctor_get(v_exportedInfo_x3f_3824_, 0);
v___x_3832_ = l_Lean_ConstantKind_ofConstantInfo(v_val_3831_);
v___x_3833_ = lean_box(v___x_3832_);
v___x_3834_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3834_, 0, v___x_3833_);
v___y_3795_ = v_exportedInfo_x3f_3824_;
v___y_3796_ = v___y_3825_;
v___y_3797_ = v___y_3826_;
v___y_3798_ = v_env_3830_;
v___y_3799_ = v___x_3834_;
goto v___jp_3794_;
}
}
v___jp_3835_:
{
lean_object* v___x_3838_; 
lean_inc(v_fst_3789_);
v___x_3838_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3838_, 0, v_fst_3789_);
v_exportedInfo_x3f_3824_ = v___x_3838_;
v___y_3825_ = v___y_3836_;
v___y_3826_ = v___y_3837_;
goto v___jp_3823_;
}
v___jp_3839_:
{
lean_object* v___x_3842_; 
lean_inc(v_fst_3789_);
v___x_3842_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3842_, 0, v_fst_3789_);
v_exportedInfo_x3f_3824_ = v___x_3842_;
v___y_3825_ = v___y_3840_;
v___y_3826_ = v___y_3841_;
goto v___jp_3823_;
}
v___jp_3843_:
{
lean_object* v___x_3846_; uint8_t v___x_3847_; 
lean_inc(v_decl_3678_);
v___x_3846_ = l_Lean_Declaration_getTopLevelNames(v_decl_3678_);
v___x_3847_ = l_List_all___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__2(v___x_3846_);
lean_dec(v___x_3846_);
if (v___x_3847_ == 0)
{
lean_dec(v___x_3683_);
if (lean_obj_tag(v_exportedInfo_x3f_3685_) == 0)
{
lean_object* v_toCold_3848_; lean_object* v_options_3849_; uint8_t v_hasTrace_3850_; 
lean_dec_ref(v___x_3682_);
v_toCold_3848_ = lean_ctor_get(v___y_3844_, 0);
v_options_3849_ = lean_ctor_get(v_toCold_3848_, 2);
v_hasTrace_3850_ = lean_ctor_get_uint8(v_options_3849_, sizeof(void*)*1);
if (v_hasTrace_3850_ == 0)
{
lean_dec(v_cls_3681_);
v___y_3836_ = v___y_3844_;
v___y_3837_ = v___y_3845_;
goto v___jp_3835_;
}
else
{
lean_object* v_inheritedTraceOptions_3851_; lean_object* v___x_3852_; lean_object* v___x_3853_; uint8_t v___x_3854_; 
v_inheritedTraceOptions_3851_ = lean_ctor_get(v_toCold_3848_, 11);
v___x_3852_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0));
lean_inc(v_cls_3681_);
v___x_3853_ = l_Lean_Name_append(v___x_3852_, v_cls_3681_);
v___x_3854_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3851_, v_options_3849_, v___x_3853_);
lean_dec(v___x_3853_);
if (v___x_3854_ == 0)
{
lean_dec(v_cls_3681_);
v___y_3836_ = v___y_3844_;
v___y_3837_ = v___y_3845_;
goto v___jp_3835_;
}
else
{
lean_object* v___x_3855_; lean_object* v___x_3856_; 
v___x_3855_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3);
v___x_3856_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_3681_, v___x_3855_, v___y_3844_, v___y_3845_);
if (lean_obj_tag(v___x_3856_) == 0)
{
lean_dec_ref_known(v___x_3856_, 1);
v___y_3836_ = v___y_3844_;
v___y_3837_ = v___y_3845_;
goto v___jp_3835_;
}
else
{
lean_del_object(v___x_3792_);
lean_dec(v_snd_3790_);
lean_dec(v_fst_3789_);
lean_dec(v_fst_3785_);
lean_dec(v_decl_3678_);
return v___x_3856_;
}
}
}
}
else
{
lean_object* v___x_3857_; lean_object* v_env_3858_; lean_object* v___x_3859_; lean_object* v___x_3860_; uint8_t v___x_3861_; lean_object* v___x_3862_; 
lean_dec(v_cls_3681_);
v___x_3857_ = lean_st_ref_get(v___y_3845_);
v_env_3858_ = lean_ctor_get(v___x_3857_, 0);
lean_inc_ref(v_env_3858_);
lean_dec(v___x_3857_);
v___x_3859_ = l___private_Lean_OriginalConstKind_0__Lean_privateConstKindsExt;
v___x_3860_ = lean_box(1);
v___x_3861_ = 0;
lean_inc(v_fst_3785_);
v___x_3862_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v___x_3859_, v_env_3858_, v_fst_3785_, v___x_3860_, v___x_3861_);
if (lean_obj_tag(v___x_3862_) == 0)
{
lean_object* v___x_3863_; lean_object* v_env_3864_; lean_object* v_nextMacroScope_3865_; lean_object* v_ngen_3866_; lean_object* v_auxDeclNGen_3867_; lean_object* v_traceState_3868_; lean_object* v_recordedDeps_3869_; lean_object* v_messages_3870_; lean_object* v_infoState_3871_; lean_object* v_snapshotTasks_3872_; lean_object* v___x_3874_; uint8_t v_isShared_3875_; uint8_t v_isSharedCheck_3881_; 
v___x_3863_ = lean_st_ref_take(v___y_3845_);
v_env_3864_ = lean_ctor_get(v___x_3863_, 0);
v_nextMacroScope_3865_ = lean_ctor_get(v___x_3863_, 1);
v_ngen_3866_ = lean_ctor_get(v___x_3863_, 2);
v_auxDeclNGen_3867_ = lean_ctor_get(v___x_3863_, 3);
v_traceState_3868_ = lean_ctor_get(v___x_3863_, 4);
v_recordedDeps_3869_ = lean_ctor_get(v___x_3863_, 6);
v_messages_3870_ = lean_ctor_get(v___x_3863_, 7);
v_infoState_3871_ = lean_ctor_get(v___x_3863_, 8);
v_snapshotTasks_3872_ = lean_ctor_get(v___x_3863_, 9);
v_isSharedCheck_3881_ = !lean_is_exclusive(v___x_3863_);
if (v_isSharedCheck_3881_ == 0)
{
lean_object* v_unused_3882_; 
v_unused_3882_ = lean_ctor_get(v___x_3863_, 5);
lean_dec(v_unused_3882_);
v___x_3874_ = v___x_3863_;
v_isShared_3875_ = v_isSharedCheck_3881_;
goto v_resetjp_3873_;
}
else
{
lean_inc(v_snapshotTasks_3872_);
lean_inc(v_infoState_3871_);
lean_inc(v_messages_3870_);
lean_inc(v_recordedDeps_3869_);
lean_inc(v_traceState_3868_);
lean_inc(v_auxDeclNGen_3867_);
lean_inc(v_ngen_3866_);
lean_inc(v_nextMacroScope_3865_);
lean_inc(v_env_3864_);
lean_dec(v___x_3863_);
v___x_3874_ = lean_box(0);
v_isShared_3875_ = v_isSharedCheck_3881_;
goto v_resetjp_3873_;
}
v_resetjp_3873_:
{
lean_object* v___x_3876_; lean_object* v___x_3878_; 
lean_inc(v_snd_3790_);
lean_inc(v_fst_3785_);
v___x_3876_ = l_Lean_MapDeclarationExtension_insert___redArg(v___x_3859_, v_env_3864_, v_fst_3785_, v_snd_3790_, v___x_3847_);
if (v_isShared_3875_ == 0)
{
lean_ctor_set(v___x_3874_, 5, v___x_3682_);
lean_ctor_set(v___x_3874_, 0, v___x_3876_);
v___x_3878_ = v___x_3874_;
goto v_reusejp_3877_;
}
else
{
lean_object* v_reuseFailAlloc_3880_; 
v_reuseFailAlloc_3880_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3880_, 0, v___x_3876_);
lean_ctor_set(v_reuseFailAlloc_3880_, 1, v_nextMacroScope_3865_);
lean_ctor_set(v_reuseFailAlloc_3880_, 2, v_ngen_3866_);
lean_ctor_set(v_reuseFailAlloc_3880_, 3, v_auxDeclNGen_3867_);
lean_ctor_set(v_reuseFailAlloc_3880_, 4, v_traceState_3868_);
lean_ctor_set(v_reuseFailAlloc_3880_, 5, v___x_3682_);
lean_ctor_set(v_reuseFailAlloc_3880_, 6, v_recordedDeps_3869_);
lean_ctor_set(v_reuseFailAlloc_3880_, 7, v_messages_3870_);
lean_ctor_set(v_reuseFailAlloc_3880_, 8, v_infoState_3871_);
lean_ctor_set(v_reuseFailAlloc_3880_, 9, v_snapshotTasks_3872_);
v___x_3878_ = v_reuseFailAlloc_3880_;
goto v_reusejp_3877_;
}
v_reusejp_3877_:
{
lean_object* v___x_3879_; 
v___x_3879_ = lean_st_ref_put(v___y_3845_, v___x_3878_);
v_exportedInfo_x3f_3824_ = v_exportedInfo_x3f_3685_;
v___y_3825_ = v___y_3844_;
v___y_3826_ = v___y_3845_;
goto v___jp_3823_;
}
}
}
else
{
lean_dec_ref_known(v___x_3862_, 1);
lean_dec_ref(v___x_3682_);
v_exportedInfo_x3f_3824_ = v_exportedInfo_x3f_3685_;
v___y_3825_ = v___y_3844_;
v___y_3826_ = v___y_3845_;
goto v___jp_3823_;
}
}
}
else
{
lean_object* v___x_3883_; lean_object* v___x_3884_; lean_object* v_a_3885_; uint8_t v___x_3886_; 
lean_dec(v_exportedInfo_x3f_3685_);
lean_dec_ref(v___x_3682_);
v___x_3883_ = l_Lean_ResolveName_backward_privateInPublic;
v___x_3884_ = l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3___redArg(v___x_3883_, v___y_3844_);
v_a_3885_ = lean_ctor_get(v___x_3884_, 0);
lean_inc(v_a_3885_);
lean_dec_ref(v___x_3884_);
v___x_3886_ = lean_unbox(v_a_3885_);
lean_dec(v_a_3885_);
if (v___x_3886_ == 0)
{
lean_object* v_toCold_3887_; lean_object* v_options_3888_; uint8_t v_hasTrace_3889_; 
v_toCold_3887_ = lean_ctor_get(v___y_3844_, 0);
v_options_3888_ = lean_ctor_get(v_toCold_3887_, 2);
v_hasTrace_3889_ = lean_ctor_get_uint8(v_options_3888_, sizeof(void*)*1);
if (v_hasTrace_3889_ == 0)
{
lean_dec(v_cls_3681_);
v_exportedInfo_x3f_3824_ = v___x_3683_;
v___y_3825_ = v___y_3844_;
v___y_3826_ = v___y_3845_;
goto v___jp_3823_;
}
else
{
lean_object* v_inheritedTraceOptions_3890_; lean_object* v___x_3891_; lean_object* v___x_3892_; uint8_t v___x_3893_; 
v_inheritedTraceOptions_3890_ = lean_ctor_get(v_toCold_3887_, 11);
v___x_3891_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0));
lean_inc(v_cls_3681_);
v___x_3892_ = l_Lean_Name_append(v___x_3891_, v_cls_3681_);
v___x_3893_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3890_, v_options_3888_, v___x_3892_);
lean_dec(v___x_3892_);
if (v___x_3893_ == 0)
{
lean_dec(v_cls_3681_);
v_exportedInfo_x3f_3824_ = v___x_3683_;
v___y_3825_ = v___y_3844_;
v___y_3826_ = v___y_3845_;
goto v___jp_3823_;
}
else
{
lean_object* v___x_3894_; lean_object* v___x_3895_; 
v___x_3894_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5);
v___x_3895_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_3681_, v___x_3894_, v___y_3844_, v___y_3845_);
if (lean_obj_tag(v___x_3895_) == 0)
{
lean_dec_ref_known(v___x_3895_, 1);
v_exportedInfo_x3f_3824_ = v___x_3683_;
v___y_3825_ = v___y_3844_;
v___y_3826_ = v___y_3845_;
goto v___jp_3823_;
}
else
{
lean_del_object(v___x_3792_);
lean_dec(v_snd_3790_);
lean_dec(v_fst_3789_);
lean_dec(v_fst_3785_);
lean_dec(v___x_3683_);
lean_dec(v_decl_3678_);
return v___x_3895_;
}
}
}
}
else
{
lean_object* v_toCold_3896_; lean_object* v_options_3897_; uint8_t v_hasTrace_3898_; 
lean_dec(v___x_3683_);
v_toCold_3896_ = lean_ctor_get(v___y_3844_, 0);
v_options_3897_ = lean_ctor_get(v_toCold_3896_, 2);
v_hasTrace_3898_ = lean_ctor_get_uint8(v_options_3897_, sizeof(void*)*1);
if (v_hasTrace_3898_ == 0)
{
lean_dec(v_cls_3681_);
v___y_3840_ = v___y_3844_;
v___y_3841_ = v___y_3845_;
goto v___jp_3839_;
}
else
{
lean_object* v_inheritedTraceOptions_3899_; lean_object* v___x_3900_; lean_object* v___x_3901_; uint8_t v___x_3902_; 
v_inheritedTraceOptions_3899_ = lean_ctor_get(v_toCold_3896_, 11);
v___x_3900_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0));
lean_inc(v_cls_3681_);
v___x_3901_ = l_Lean_Name_append(v___x_3900_, v_cls_3681_);
v___x_3902_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3899_, v_options_3897_, v___x_3901_);
lean_dec(v___x_3901_);
if (v___x_3902_ == 0)
{
lean_dec(v_cls_3681_);
v___y_3840_ = v___y_3844_;
v___y_3841_ = v___y_3845_;
goto v___jp_3839_;
}
else
{
lean_object* v___x_3903_; lean_object* v___x_3904_; 
v___x_3903_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7);
v___x_3904_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_3681_, v___x_3903_, v___y_3844_, v___y_3845_);
if (lean_obj_tag(v___x_3904_) == 0)
{
lean_dec_ref_known(v___x_3904_, 1);
v___y_3840_ = v___y_3844_;
v___y_3841_ = v___y_3845_;
goto v___jp_3839_;
}
else
{
lean_del_object(v___x_3792_);
lean_dec(v_snd_3790_);
lean_dec(v_fst_3789_);
lean_dec(v_fst_3785_);
lean_dec(v_decl_3678_);
return v___x_3904_;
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
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___boxed(lean_object* v_decl_3917_, lean_object* v_hasTrace_3918_, lean_object* v___x_3919_, lean_object* v_cls_3920_, lean_object* v___x_3921_, lean_object* v___x_3922_, lean_object* v_____x_3923_, lean_object* v_exportedInfo_x3f_3924_, lean_object* v___y_3925_, lean_object* v___y_3926_, lean_object* v___y_3927_){
_start:
{
uint8_t v_hasTrace_boxed_3928_; uint8_t v___x_54786__boxed_3929_; lean_object* v_res_3930_; 
v_hasTrace_boxed_3928_ = lean_unbox(v_hasTrace_3918_);
v___x_54786__boxed_3929_ = lean_unbox(v___x_3919_);
v_res_3930_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9(v_decl_3917_, v_hasTrace_boxed_3928_, v___x_54786__boxed_3929_, v_cls_3920_, v___x_3921_, v___x_3922_, v_____x_3923_, v_exportedInfo_x3f_3924_, v___y_3925_, v___y_3926_);
lean_dec(v___y_3926_);
lean_dec_ref(v___y_3925_);
return v_res_3930_;
}
}
static lean_object* _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1(void){
_start:
{
lean_object* v___x_3932_; lean_object* v___x_3933_; 
v___x_3932_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__0));
v___x_3933_ = l_Lean_stringToMessageData(v___x_3932_);
return v___x_3933_;
}
}
static lean_object* _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3(void){
_start:
{
lean_object* v___x_3935_; lean_object* v___x_3936_; 
v___x_3935_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__2));
v___x_3936_ = l_Lean_stringToMessageData(v___x_3935_);
return v___x_3936_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5(lean_object* v___f_3937_, uint8_t v___x_3938_, uint8_t v_forceExpose_3939_, lean_object* v___x_3940_, lean_object* v_cls_3941_, lean_object* v_defn_3942_, lean_object* v___y_3943_, lean_object* v___y_3944_){
_start:
{
lean_object* v_exportedInfo_x3f_3947_; lean_object* v___y_3948_; lean_object* v___y_3949_; lean_object* v___y_3959_; lean_object* v___y_3960_; lean_object* v___y_3961_; uint8_t v___y_3962_; uint8_t v___y_3967_; lean_object* v___x_3972_; lean_object* v_env_3973_; lean_object* v___x_3974_; 
v___x_3972_ = lean_st_ref_get(v___y_3944_);
v_env_3973_ = lean_ctor_get(v___x_3972_, 0);
lean_inc_ref(v_env_3973_);
lean_dec(v___x_3972_);
v___x_3974_ = lean_st_ref_get(v___y_3944_);
if (v_forceExpose_3939_ == 0)
{
lean_object* v_env_3975_; lean_object* v___x_3976_; uint8_t v_isModule_3977_; 
v_env_3975_ = lean_ctor_get(v___x_3974_, 0);
lean_inc_ref(v_env_3975_);
lean_dec(v___x_3974_);
v___x_3976_ = l_Lean_Environment_header(v_env_3973_);
lean_dec_ref(v_env_3973_);
v_isModule_3977_ = lean_ctor_get_uint8(v___x_3976_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_3976_);
if (v_isModule_3977_ == 0)
{
lean_dec_ref(v_env_3975_);
lean_dec(v_cls_3941_);
v_exportedInfo_x3f_3947_ = v___x_3940_;
v___y_3948_ = v___y_3943_;
v___y_3949_ = v___y_3944_;
goto v___jp_3946_;
}
else
{
uint8_t v_isExporting_3978_; 
v_isExporting_3978_ = lean_ctor_get_uint8(v_env_3975_, sizeof(void*)*13);
lean_dec_ref(v_env_3975_);
if (v_isExporting_3978_ == 0)
{
lean_object* v_toCold_3979_; lean_object* v_options_3980_; uint8_t v_hasTrace_3981_; 
lean_dec(v___x_3940_);
v_toCold_3979_ = lean_ctor_get(v___y_3943_, 0);
v_options_3980_ = lean_ctor_get(v_toCold_3979_, 2);
v_hasTrace_3981_ = lean_ctor_get_uint8(v_options_3980_, sizeof(void*)*1);
if (v_hasTrace_3981_ == 0)
{
lean_dec(v_cls_3941_);
v___y_3967_ = v_isModule_3977_;
goto v___jp_3966_;
}
else
{
lean_object* v_inheritedTraceOptions_3982_; lean_object* v___x_3983_; lean_object* v___x_3984_; uint8_t v___x_3985_; 
v_inheritedTraceOptions_3982_ = lean_ctor_get(v_toCold_3979_, 11);
v___x_3983_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0));
lean_inc(v_cls_3941_);
v___x_3984_ = l_Lean_Name_append(v___x_3983_, v_cls_3941_);
v___x_3985_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3982_, v_options_3980_, v___x_3984_);
lean_dec(v___x_3984_);
if (v___x_3985_ == 0)
{
lean_dec(v_cls_3941_);
v___y_3967_ = v_isModule_3977_;
goto v___jp_3966_;
}
else
{
lean_object* v_toConstantVal_3986_; lean_object* v_name_3987_; lean_object* v___x_3988_; lean_object* v___x_3989_; lean_object* v___x_3990_; lean_object* v___x_3991_; lean_object* v___x_3992_; lean_object* v___x_3993_; 
v_toConstantVal_3986_ = lean_ctor_get(v_defn_3942_, 0);
v_name_3987_ = lean_ctor_get(v_toConstantVal_3986_, 0);
v___x_3988_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1);
lean_inc(v_name_3987_);
v___x_3989_ = l_Lean_MessageData_ofName(v_name_3987_);
v___x_3990_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3990_, 0, v___x_3988_);
lean_ctor_set(v___x_3990_, 1, v___x_3989_);
v___x_3991_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3);
v___x_3992_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3992_, 0, v___x_3990_);
lean_ctor_set(v___x_3992_, 1, v___x_3991_);
v___x_3993_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_3941_, v___x_3992_, v___y_3943_, v___y_3944_);
if (lean_obj_tag(v___x_3993_) == 0)
{
lean_dec_ref_known(v___x_3993_, 1);
v___y_3967_ = v_isModule_3977_;
goto v___jp_3966_;
}
else
{
lean_dec_ref(v_defn_3942_);
lean_dec_ref(v___f_3937_);
return v___x_3993_;
}
}
}
}
else
{
lean_dec(v_cls_3941_);
v_exportedInfo_x3f_3947_ = v___x_3940_;
v___y_3948_ = v___y_3943_;
v___y_3949_ = v___y_3944_;
goto v___jp_3946_;
}
}
}
else
{
lean_dec(v___x_3974_);
lean_dec_ref(v_env_3973_);
lean_dec(v_cls_3941_);
v_exportedInfo_x3f_3947_ = v___x_3940_;
v___y_3948_ = v___y_3943_;
v___y_3949_ = v___y_3944_;
goto v___jp_3946_;
}
v___jp_3946_:
{
lean_object* v_toConstantVal_3950_; lean_object* v_name_3951_; lean_object* v___x_3952_; uint8_t v___x_3953_; lean_object* v___x_3954_; lean_object* v___x_3955_; lean_object* v___x_3956_; lean_object* v___x_3957_; 
v_toConstantVal_3950_ = lean_ctor_get(v_defn_3942_, 0);
v_name_3951_ = lean_ctor_get(v_toConstantVal_3950_, 0);
lean_inc(v_name_3951_);
v___x_3952_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3952_, 0, v_defn_3942_);
v___x_3953_ = 0;
v___x_3954_ = lean_box(v___x_3953_);
v___x_3955_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3955_, 0, v___x_3952_);
lean_ctor_set(v___x_3955_, 1, v___x_3954_);
v___x_3956_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3956_, 0, v_name_3951_);
lean_ctor_set(v___x_3956_, 1, v___x_3955_);
lean_inc(v___y_3949_);
lean_inc_ref(v___y_3948_);
v___x_3957_ = lean_apply_5(v___f_3937_, v___x_3956_, v_exportedInfo_x3f_3947_, v___y_3948_, v___y_3949_, lean_box(0));
return v___x_3957_;
}
v___jp_3958_:
{
lean_object* v___x_3963_; lean_object* v___x_3964_; lean_object* v___x_3965_; 
v___x_3963_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3963_, 0, v___y_3960_);
lean_ctor_set_uint8(v___x_3963_, sizeof(void*)*1, v___y_3962_);
v___x_3964_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3964_, 0, v___x_3963_);
v___x_3965_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3965_, 0, v___x_3964_);
v_exportedInfo_x3f_3947_ = v___x_3965_;
v___y_3948_ = v___y_3959_;
v___y_3949_ = v___y_3961_;
goto v___jp_3946_;
}
v___jp_3966_:
{
lean_object* v_toConstantVal_3968_; uint8_t v_safety_3969_; uint8_t v___x_3970_; uint8_t v___x_3971_; 
v_toConstantVal_3968_ = lean_ctor_get(v_defn_3942_, 0);
v_safety_3969_ = lean_ctor_get_uint8(v_defn_3942_, sizeof(void*)*4);
v___x_3970_ = 1;
v___x_3971_ = l_Lean_instBEqDefinitionSafety_beq(v_safety_3969_, v___x_3970_);
if (v___x_3971_ == 0)
{
lean_inc_ref(v_toConstantVal_3968_);
v___y_3959_ = v___y_3943_;
v___y_3960_ = v_toConstantVal_3968_;
v___y_3961_ = v___y_3944_;
v___y_3962_ = v___y_3967_;
goto v___jp_3958_;
}
else
{
lean_inc_ref(v_toConstantVal_3968_);
v___y_3959_ = v___y_3943_;
v___y_3960_ = v_toConstantVal_3968_;
v___y_3961_ = v___y_3944_;
v___y_3962_ = v___x_3938_;
goto v___jp_3958_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___boxed(lean_object* v___f_3994_, lean_object* v___x_3995_, lean_object* v_forceExpose_3996_, lean_object* v___x_3997_, lean_object* v_cls_3998_, lean_object* v_defn_3999_, lean_object* v___y_4000_, lean_object* v___y_4001_, lean_object* v___y_4002_){
_start:
{
uint8_t v___x_55254__boxed_4003_; uint8_t v_forceExpose_boxed_4004_; lean_object* v_res_4005_; 
v___x_55254__boxed_4003_ = lean_unbox(v___x_3995_);
v_forceExpose_boxed_4004_ = lean_unbox(v_forceExpose_3996_);
v_res_4005_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5(v___f_3994_, v___x_55254__boxed_4003_, v_forceExpose_boxed_4004_, v___x_3997_, v_cls_3998_, v_defn_3999_, v___y_4000_, v___y_4001_);
lean_dec(v___y_4001_);
lean_dec_ref(v___y_4000_);
return v_res_4005_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__6(lean_object* v_val_4006_, lean_object* v___f_4007_, lean_object* v_____r_4008_, lean_object* v_exportedInfo_x3f_4009_, lean_object* v___y_4010_, lean_object* v___y_4011_){
_start:
{
lean_object* v_toConstantVal_4013_; lean_object* v_name_4014_; lean_object* v___x_4015_; uint8_t v___x_4016_; lean_object* v___x_4017_; lean_object* v___x_4018_; lean_object* v___x_4019_; lean_object* v___x_4020_; 
v_toConstantVal_4013_ = lean_ctor_get(v_val_4006_, 0);
v_name_4014_ = lean_ctor_get(v_toConstantVal_4013_, 0);
lean_inc(v_name_4014_);
v___x_4015_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_4015_, 0, v_val_4006_);
v___x_4016_ = 1;
v___x_4017_ = lean_box(v___x_4016_);
v___x_4018_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4018_, 0, v___x_4015_);
lean_ctor_set(v___x_4018_, 1, v___x_4017_);
v___x_4019_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4019_, 0, v_name_4014_);
lean_ctor_set(v___x_4019_, 1, v___x_4018_);
lean_inc(v___y_4011_);
lean_inc_ref(v___y_4010_);
v___x_4020_ = lean_apply_5(v___f_4007_, v___x_4019_, v_exportedInfo_x3f_4009_, v___y_4010_, v___y_4011_, lean_box(0));
return v___x_4020_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__6___boxed(lean_object* v_val_4021_, lean_object* v___f_4022_, lean_object* v_____r_4023_, lean_object* v_exportedInfo_x3f_4024_, lean_object* v___y_4025_, lean_object* v___y_4026_, lean_object* v___y_4027_){
_start:
{
lean_object* v_res_4028_; 
v_res_4028_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__6(v_val_4021_, v___f_4022_, v_____r_4023_, v_exportedInfo_x3f_4024_, v___y_4025_, v___y_4026_);
lean_dec(v___y_4026_);
lean_dec_ref(v___y_4025_);
return v_res_4028_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__7(lean_object* v_val_4029_, uint8_t v___x_4030_, lean_object* v___f_4031_, lean_object* v_____r_4032_, lean_object* v___y_4033_, lean_object* v___y_4034_){
_start:
{
lean_object* v_toConstantVal_4036_; lean_object* v___x_4037_; lean_object* v___x_4038_; lean_object* v___x_4039_; lean_object* v___x_4040_; lean_object* v___x_4041_; 
v_toConstantVal_4036_ = lean_ctor_get(v_val_4029_, 0);
lean_inc_ref(v_toConstantVal_4036_);
v___x_4037_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4037_, 0, v_toConstantVal_4036_);
lean_ctor_set_uint8(v___x_4037_, sizeof(void*)*1, v___x_4030_);
v___x_4038_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4038_, 0, v___x_4037_);
v___x_4039_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4039_, 0, v___x_4038_);
v___x_4040_ = lean_box(0);
lean_inc(v___y_4034_);
lean_inc_ref(v___y_4033_);
v___x_4041_ = lean_apply_5(v___f_4031_, v___x_4040_, v___x_4039_, v___y_4033_, v___y_4034_, lean_box(0));
return v___x_4041_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__7___boxed(lean_object* v_val_4042_, lean_object* v___x_4043_, lean_object* v___f_4044_, lean_object* v_____r_4045_, lean_object* v___y_4046_, lean_object* v___y_4047_, lean_object* v___y_4048_){
_start:
{
uint8_t v___x_55379__boxed_4049_; lean_object* v_res_4050_; 
v___x_55379__boxed_4049_ = lean_unbox(v___x_4043_);
v_res_4050_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__7(v_val_4042_, v___x_55379__boxed_4049_, v___f_4044_, v_____r_4045_, v___y_4046_, v___y_4047_);
lean_dec(v___y_4047_);
lean_dec_ref(v___y_4046_);
lean_dec_ref(v_val_4042_);
return v_res_4050_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__8(lean_object* v_val_4051_, lean_object* v___f_4052_, lean_object* v_____r_4053_, lean_object* v_exportedInfo_x3f_4054_, lean_object* v___y_4055_, lean_object* v___y_4056_){
_start:
{
lean_object* v_toConstantVal_4058_; lean_object* v_name_4059_; lean_object* v___x_4060_; uint8_t v___x_4061_; lean_object* v___x_4062_; lean_object* v___x_4063_; lean_object* v___x_4064_; lean_object* v___x_4065_; 
v_toConstantVal_4058_ = lean_ctor_get(v_val_4051_, 0);
v_name_4059_ = lean_ctor_get(v_toConstantVal_4058_, 0);
lean_inc(v_name_4059_);
v___x_4060_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4060_, 0, v_val_4051_);
v___x_4061_ = 3;
v___x_4062_ = lean_box(v___x_4061_);
v___x_4063_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4063_, 0, v___x_4060_);
lean_ctor_set(v___x_4063_, 1, v___x_4062_);
v___x_4064_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4064_, 0, v_name_4059_);
lean_ctor_set(v___x_4064_, 1, v___x_4063_);
lean_inc(v___y_4056_);
lean_inc_ref(v___y_4055_);
v___x_4065_ = lean_apply_5(v___f_4052_, v___x_4064_, v_exportedInfo_x3f_4054_, v___y_4055_, v___y_4056_, lean_box(0));
return v___x_4065_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__8___boxed(lean_object* v_val_4066_, lean_object* v___f_4067_, lean_object* v_____r_4068_, lean_object* v_exportedInfo_x3f_4069_, lean_object* v___y_4070_, lean_object* v___y_4071_, lean_object* v___y_4072_){
_start:
{
lean_object* v_res_4073_; 
v_res_4073_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__8(v_val_4066_, v___f_4067_, v_____r_4068_, v_exportedInfo_x3f_4069_, v___y_4070_, v___y_4071_);
lean_dec(v___y_4071_);
lean_dec_ref(v___y_4070_);
return v_res_4073_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__10(lean_object* v_val_4074_, lean_object* v___f_4075_, lean_object* v_____r_4076_, lean_object* v___y_4077_, lean_object* v___y_4078_){
_start:
{
lean_object* v_toConstantVal_4080_; uint8_t v_isUnsafe_4081_; lean_object* v___x_4082_; lean_object* v___x_4083_; lean_object* v___x_4084_; lean_object* v___x_4085_; lean_object* v___x_4086_; 
v_toConstantVal_4080_ = lean_ctor_get(v_val_4074_, 0);
v_isUnsafe_4081_ = lean_ctor_get_uint8(v_val_4074_, sizeof(void*)*3);
lean_inc_ref(v_toConstantVal_4080_);
v___x_4082_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4082_, 0, v_toConstantVal_4080_);
lean_ctor_set_uint8(v___x_4082_, sizeof(void*)*1, v_isUnsafe_4081_);
v___x_4083_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4083_, 0, v___x_4082_);
v___x_4084_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4084_, 0, v___x_4083_);
v___x_4085_ = lean_box(0);
lean_inc(v___y_4078_);
lean_inc_ref(v___y_4077_);
v___x_4086_ = lean_apply_5(v___f_4075_, v___x_4085_, v___x_4084_, v___y_4077_, v___y_4078_, lean_box(0));
return v___x_4086_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__10___boxed(lean_object* v_val_4087_, lean_object* v___f_4088_, lean_object* v_____r_4089_, lean_object* v___y_4090_, lean_object* v___y_4091_, lean_object* v___y_4092_){
_start:
{
lean_object* v_res_4093_; 
v_res_4093_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__10(v_val_4087_, v___f_4088_, v_____r_4089_, v___y_4090_, v___y_4091_);
lean_dec(v___y_4091_);
lean_dec_ref(v___y_4090_);
lean_dec_ref(v_val_4087_);
return v_res_4093_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__14(lean_object* v_decl_4094_, uint8_t v___x_4095_, lean_object* v_cls_4096_, lean_object* v___x_4097_, lean_object* v___x_4098_, lean_object* v_____x_4099_, lean_object* v_exportedInfo_x3f_4100_, lean_object* v___y_4101_, lean_object* v___y_4102_){
_start:
{
lean_object* v___y_4105_; lean_object* v___y_4106_; lean_object* v_a_4107_; uint8_t v___y_4118_; lean_object* v___y_4119_; lean_object* v___y_4120_; lean_object* v___y_4121_; lean_object* v___y_4122_; lean_object* v___y_4123_; lean_object* v___y_4124_; lean_object* v___y_4125_; lean_object* v___y_4126_; lean_object* v___y_4127_; lean_object* v___y_4128_; lean_object* v___y_4129_; lean_object* v_snd_4200_; lean_object* v_fst_4201_; lean_object* v___x_4203_; uint8_t v_isShared_4204_; uint8_t v_isSharedCheck_4333_; 
v_snd_4200_ = lean_ctor_get(v_____x_4099_, 1);
v_fst_4201_ = lean_ctor_get(v_____x_4099_, 0);
v_isSharedCheck_4333_ = !lean_is_exclusive(v_____x_4099_);
if (v_isSharedCheck_4333_ == 0)
{
v___x_4203_ = v_____x_4099_;
v_isShared_4204_ = v_isSharedCheck_4333_;
goto v_resetjp_4202_;
}
else
{
lean_inc(v_snd_4200_);
lean_inc(v_fst_4201_);
lean_dec(v_____x_4099_);
v___x_4203_ = lean_box(0);
v_isShared_4204_ = v_isSharedCheck_4333_;
goto v_resetjp_4202_;
}
v___jp_4104_:
{
lean_object* v___x_4108_; lean_object* v___x_4110_; uint8_t v_isShared_4111_; uint8_t v_isSharedCheck_4115_; 
v___x_4108_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_4105_, v___y_4106_);
v_isSharedCheck_4115_ = !lean_is_exclusive(v___x_4108_);
if (v_isSharedCheck_4115_ == 0)
{
lean_object* v_unused_4116_; 
v_unused_4116_ = lean_ctor_get(v___x_4108_, 0);
lean_dec(v_unused_4116_);
v___x_4110_ = v___x_4108_;
v_isShared_4111_ = v_isSharedCheck_4115_;
goto v_resetjp_4109_;
}
else
{
lean_dec(v___x_4108_);
v___x_4110_ = lean_box(0);
v_isShared_4111_ = v_isSharedCheck_4115_;
goto v_resetjp_4109_;
}
v_resetjp_4109_:
{
lean_object* v___x_4113_; 
if (v_isShared_4111_ == 0)
{
lean_ctor_set_tag(v___x_4110_, 1);
lean_ctor_set(v___x_4110_, 0, v_a_4107_);
v___x_4113_ = v___x_4110_;
goto v_reusejp_4112_;
}
else
{
lean_object* v_reuseFailAlloc_4114_; 
v_reuseFailAlloc_4114_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4114_, 0, v_a_4107_);
v___x_4113_ = v_reuseFailAlloc_4114_;
goto v_reusejp_4112_;
}
v_reusejp_4112_:
{
return v___x_4113_;
}
}
}
v___jp_4117_:
{
lean_object* v___x_4130_; 
lean_inc_ref(v___y_4120_);
v___x_4130_ = l_Lean_Environment_AddConstAsyncResult_commitConst(v___y_4121_, v___y_4120_, v___y_4126_, v___y_4129_);
if (lean_obj_tag(v___x_4130_) == 0)
{
lean_object* v___x_4131_; lean_object* v___x_4133_; uint8_t v_isShared_4134_; uint8_t v_isSharedCheck_4186_; 
lean_dec_ref_known(v___x_4130_, 1);
lean_dec(v___y_4122_);
lean_inc_ref(v___y_4119_);
v___x_4131_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_4119_, v___y_4125_);
v_isSharedCheck_4186_ = !lean_is_exclusive(v___x_4131_);
if (v_isSharedCheck_4186_ == 0)
{
lean_object* v_unused_4187_; 
v_unused_4187_ = lean_ctor_get(v___x_4131_, 0);
lean_dec(v_unused_4187_);
v___x_4133_ = v___x_4131_;
v_isShared_4134_ = v_isSharedCheck_4186_;
goto v_resetjp_4132_;
}
else
{
lean_dec(v___x_4131_);
v___x_4133_ = lean_box(0);
v_isShared_4134_ = v_isSharedCheck_4186_;
goto v_resetjp_4132_;
}
v_resetjp_4132_:
{
lean_object* v___x_4135_; lean_object* v___x_4136_; uint8_t v___x_4137_; 
v___x_4135_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_4127_);
v___x_4136_ = l_Lean_Elab_async;
v___x_4137_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v___x_4135_, v___x_4136_);
lean_dec_ref(v___x_4135_);
if (v___x_4137_ == 0)
{
lean_object* v___x_4138_; lean_object* v_r_4139_; 
lean_del_object(v___x_4133_);
lean_dec_ref(v___y_4128_);
lean_dec_ref(v___y_4123_);
v___x_4138_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_4120_, v___y_4125_);
lean_dec_ref(v___x_4138_);
v_r_4139_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_4094_, v___y_4127_, v___y_4125_);
if (lean_obj_tag(v_r_4139_) == 0)
{
lean_object* v_a_4140_; lean_object* v___x_4142_; uint8_t v_isShared_4143_; uint8_t v_isSharedCheck_4158_; 
v_a_4140_ = lean_ctor_get(v_r_4139_, 0);
v_isSharedCheck_4158_ = !lean_is_exclusive(v_r_4139_);
if (v_isSharedCheck_4158_ == 0)
{
v___x_4142_ = v_r_4139_;
v_isShared_4143_ = v_isSharedCheck_4158_;
goto v_resetjp_4141_;
}
else
{
lean_inc(v_a_4140_);
lean_dec(v_r_4139_);
v___x_4142_ = lean_box(0);
v_isShared_4143_ = v_isSharedCheck_4158_;
goto v_resetjp_4141_;
}
v_resetjp_4141_:
{
lean_object* v___x_4145_; 
lean_inc(v_a_4140_);
if (v_isShared_4143_ == 0)
{
lean_ctor_set_tag(v___x_4142_, 1);
v___x_4145_ = v___x_4142_;
goto v_reusejp_4144_;
}
else
{
lean_object* v_reuseFailAlloc_4157_; 
v_reuseFailAlloc_4157_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4157_, 0, v_a_4140_);
v___x_4145_ = v_reuseFailAlloc_4157_;
goto v_reusejp_4144_;
}
v_reusejp_4144_:
{
lean_object* v___x_4146_; 
v___x_4146_ = lean_apply_2(v___y_4124_, v___x_4145_, lean_box(0));
if (lean_obj_tag(v___x_4146_) == 0)
{
lean_object* v___x_4147_; lean_object* v___x_4149_; uint8_t v_isShared_4150_; uint8_t v_isSharedCheck_4154_; 
lean_dec_ref_known(v___x_4146_, 1);
v___x_4147_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_4119_, v___y_4125_);
v_isSharedCheck_4154_ = !lean_is_exclusive(v___x_4147_);
if (v_isSharedCheck_4154_ == 0)
{
lean_object* v_unused_4155_; 
v_unused_4155_ = lean_ctor_get(v___x_4147_, 0);
lean_dec(v_unused_4155_);
v___x_4149_ = v___x_4147_;
v_isShared_4150_ = v_isSharedCheck_4154_;
goto v_resetjp_4148_;
}
else
{
lean_dec(v___x_4147_);
v___x_4149_ = lean_box(0);
v_isShared_4150_ = v_isSharedCheck_4154_;
goto v_resetjp_4148_;
}
v_resetjp_4148_:
{
lean_object* v___x_4152_; 
if (v_isShared_4150_ == 0)
{
lean_ctor_set(v___x_4149_, 0, v_a_4140_);
v___x_4152_ = v___x_4149_;
goto v_reusejp_4151_;
}
else
{
lean_object* v_reuseFailAlloc_4153_; 
v_reuseFailAlloc_4153_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4153_, 0, v_a_4140_);
v___x_4152_ = v_reuseFailAlloc_4153_;
goto v_reusejp_4151_;
}
v_reusejp_4151_:
{
return v___x_4152_;
}
}
}
else
{
lean_object* v_a_4156_; 
lean_dec(v_a_4140_);
v_a_4156_ = lean_ctor_get(v___x_4146_, 0);
lean_inc(v_a_4156_);
lean_dec_ref_known(v___x_4146_, 1);
v___y_4105_ = v___y_4119_;
v___y_4106_ = v___y_4125_;
v_a_4107_ = v_a_4156_;
goto v___jp_4104_;
}
}
}
}
else
{
lean_object* v_a_4159_; lean_object* v___x_4160_; lean_object* v___x_4161_; 
v_a_4159_ = lean_ctor_get(v_r_4139_, 0);
lean_inc(v_a_4159_);
lean_dec_ref_known(v_r_4139_, 1);
v___x_4160_ = lean_box(0);
v___x_4161_ = lean_apply_2(v___y_4124_, v___x_4160_, lean_box(0));
if (lean_obj_tag(v___x_4161_) == 0)
{
lean_dec_ref_known(v___x_4161_, 1);
v___y_4105_ = v___y_4119_;
v___y_4106_ = v___y_4125_;
v_a_4107_ = v_a_4159_;
goto v___jp_4104_;
}
else
{
lean_object* v_a_4162_; 
lean_dec(v_a_4159_);
v_a_4162_ = lean_ctor_get(v___x_4161_, 0);
lean_inc(v_a_4162_);
lean_dec_ref_known(v___x_4161_, 1);
v___y_4105_ = v___y_4119_;
v___y_4106_ = v___y_4125_;
v_a_4107_ = v_a_4162_;
goto v___jp_4104_;
}
}
}
else
{
lean_object* v___x_4163_; lean_object* v___x_4165_; 
lean_dec_ref(v___y_4124_);
lean_dec_ref(v___y_4120_);
lean_dec_ref(v___y_4119_);
lean_dec(v_decl_4094_);
v___x_4163_ = l_IO_CancelToken_new();
if (v_isShared_4134_ == 0)
{
lean_ctor_set_tag(v___x_4133_, 1);
lean_ctor_set(v___x_4133_, 0, v___x_4163_);
v___x_4165_ = v___x_4133_;
goto v_reusejp_4164_;
}
else
{
lean_object* v_reuseFailAlloc_4185_; 
v_reuseFailAlloc_4185_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4185_, 0, v___x_4163_);
v___x_4165_ = v_reuseFailAlloc_4185_;
goto v_reusejp_4164_;
}
v_reusejp_4164_:
{
lean_object* v___x_4166_; lean_object* v___x_4167_; lean_object* v___x_4168_; lean_object* v___x_4169_; 
v___x_4166_ = lean_unsigned_to_nat(0u);
v___x_4167_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__1));
v___x_4168_ = l_Lean_Name_toString(v___x_4167_, v___x_4095_);
lean_inc_ref(v___x_4165_);
v___x_4169_ = l_Lean_Core_wrapAsyncAsSnapshot___redArg(v___y_4128_, v___x_4165_, v___x_4168_, v___y_4127_, v___y_4125_);
if (lean_obj_tag(v___x_4169_) == 0)
{
lean_object* v_a_4170_; lean_object* v_checked_4171_; lean_object* v___x_4172_; lean_object* v___x_4173_; lean_object* v___x_4174_; lean_object* v___x_4175_; lean_object* v___x_4176_; 
v_a_4170_ = lean_ctor_get(v___x_4169_, 0);
lean_inc(v_a_4170_);
lean_dec_ref_known(v___x_4169_, 1);
v_checked_4171_ = lean_ctor_get(v___y_4123_, 2);
lean_inc_ref(v_checked_4171_);
lean_dec_ref(v___y_4123_);
v___x_4172_ = lean_io_map_task(v_a_4170_, v_checked_4171_, v___x_4166_, v___y_4118_);
v___x_4173_ = lean_box(0);
v___x_4174_ = lean_box(2);
v___x_4175_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_4175_, 0, v___x_4173_);
lean_ctor_set(v___x_4175_, 1, v___x_4174_);
lean_ctor_set(v___x_4175_, 2, v___x_4165_);
lean_ctor_set(v___x_4175_, 3, v___x_4172_);
v___x_4176_ = l_Lean_Core_logSnapshotTask___redArg(v___x_4175_, v___y_4125_);
return v___x_4176_;
}
else
{
lean_object* v_a_4177_; lean_object* v___x_4179_; uint8_t v_isShared_4180_; uint8_t v_isSharedCheck_4184_; 
lean_dec_ref(v___x_4165_);
lean_dec_ref(v___y_4123_);
v_a_4177_ = lean_ctor_get(v___x_4169_, 0);
v_isSharedCheck_4184_ = !lean_is_exclusive(v___x_4169_);
if (v_isSharedCheck_4184_ == 0)
{
v___x_4179_ = v___x_4169_;
v_isShared_4180_ = v_isSharedCheck_4184_;
goto v_resetjp_4178_;
}
else
{
lean_inc(v_a_4177_);
lean_dec(v___x_4169_);
v___x_4179_ = lean_box(0);
v_isShared_4180_ = v_isSharedCheck_4184_;
goto v_resetjp_4178_;
}
v_resetjp_4178_:
{
lean_object* v___x_4182_; 
if (v_isShared_4180_ == 0)
{
v___x_4182_ = v___x_4179_;
goto v_reusejp_4181_;
}
else
{
lean_object* v_reuseFailAlloc_4183_; 
v_reuseFailAlloc_4183_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4183_, 0, v_a_4177_);
v___x_4182_ = v_reuseFailAlloc_4183_;
goto v_reusejp_4181_;
}
v_reusejp_4181_:
{
return v___x_4182_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_4188_; lean_object* v___x_4190_; uint8_t v_isShared_4191_; uint8_t v_isSharedCheck_4199_; 
lean_dec_ref(v___y_4128_);
lean_dec_ref(v___y_4124_);
lean_dec_ref(v___y_4123_);
lean_dec_ref(v___y_4120_);
lean_dec_ref(v___y_4119_);
lean_dec(v_decl_4094_);
v_a_4188_ = lean_ctor_get(v___x_4130_, 0);
v_isSharedCheck_4199_ = !lean_is_exclusive(v___x_4130_);
if (v_isSharedCheck_4199_ == 0)
{
v___x_4190_ = v___x_4130_;
v_isShared_4191_ = v_isSharedCheck_4199_;
goto v_resetjp_4189_;
}
else
{
lean_inc(v_a_4188_);
lean_dec(v___x_4130_);
v___x_4190_ = lean_box(0);
v_isShared_4191_ = v_isSharedCheck_4199_;
goto v_resetjp_4189_;
}
v_resetjp_4189_:
{
lean_object* v___x_4192_; lean_object* v___x_4193_; lean_object* v___x_4194_; lean_object* v___x_4195_; lean_object* v___x_4197_; 
v___x_4192_ = lean_io_error_to_string(v_a_4188_);
v___x_4193_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4193_, 0, v___x_4192_);
v___x_4194_ = l_Lean_MessageData_ofFormat(v___x_4193_);
v___x_4195_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4195_, 0, v___y_4122_);
lean_ctor_set(v___x_4195_, 1, v___x_4194_);
if (v_isShared_4191_ == 0)
{
lean_ctor_set(v___x_4190_, 0, v___x_4195_);
v___x_4197_ = v___x_4190_;
goto v_reusejp_4196_;
}
else
{
lean_object* v_reuseFailAlloc_4198_; 
v_reuseFailAlloc_4198_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4198_, 0, v___x_4195_);
v___x_4197_ = v_reuseFailAlloc_4198_;
goto v_reusejp_4196_;
}
v_reusejp_4196_:
{
return v___x_4197_;
}
}
}
}
v_resetjp_4202_:
{
lean_object* v_fst_4205_; lean_object* v_snd_4206_; lean_object* v___x_4208_; uint8_t v_isShared_4209_; uint8_t v_isSharedCheck_4332_; 
v_fst_4205_ = lean_ctor_get(v_snd_4200_, 0);
v_snd_4206_ = lean_ctor_get(v_snd_4200_, 1);
v_isSharedCheck_4332_ = !lean_is_exclusive(v_snd_4200_);
if (v_isSharedCheck_4332_ == 0)
{
v___x_4208_ = v_snd_4200_;
v_isShared_4209_ = v_isSharedCheck_4332_;
goto v_resetjp_4207_;
}
else
{
lean_inc(v_snd_4206_);
lean_inc(v_fst_4205_);
lean_dec(v_snd_4200_);
v___x_4208_ = lean_box(0);
v_isShared_4209_ = v_isSharedCheck_4332_;
goto v_resetjp_4207_;
}
v_resetjp_4207_:
{
lean_object* v___y_4211_; lean_object* v___y_4212_; lean_object* v___y_4213_; lean_object* v___y_4214_; lean_object* v___y_4215_; lean_object* v_exportedInfo_x3f_4241_; lean_object* v___y_4242_; lean_object* v___y_4243_; lean_object* v___y_4253_; lean_object* v___y_4254_; lean_object* v___y_4257_; lean_object* v___y_4258_; lean_object* v___y_4261_; lean_object* v___y_4262_; lean_object* v___x_4322_; lean_object* v_env_4323_; uint8_t v___x_4324_; 
v___x_4322_ = lean_st_ref_get(v___y_4102_);
v_env_4323_ = lean_ctor_get(v___x_4322_, 0);
lean_inc_ref(v_env_4323_);
lean_dec(v___x_4322_);
v___x_4324_ = l_Lean_Environment_containsOnBranch(v_env_4323_, v_fst_4201_);
lean_dec_ref(v_env_4323_);
if (v___x_4324_ == 0)
{
lean_del_object(v___x_4203_);
v___y_4261_ = v___y_4101_;
v___y_4262_ = v___y_4102_;
goto v___jp_4260_;
}
else
{
lean_object* v___x_4325_; lean_object* v_env_4326_; lean_object* v___x_4327_; lean_object* v___x_4329_; 
lean_del_object(v___x_4208_);
lean_dec(v_snd_4206_);
lean_dec(v_fst_4205_);
lean_dec(v_exportedInfo_x3f_4100_);
lean_dec(v___x_4098_);
lean_dec_ref(v___x_4097_);
lean_dec(v_cls_4096_);
lean_dec(v_decl_4094_);
v___x_4325_ = lean_st_ref_get(v___y_4102_);
v_env_4326_ = lean_ctor_get(v___x_4325_, 0);
lean_inc_ref(v_env_4326_);
lean_dec(v___x_4325_);
v___x_4327_ = lean_elab_environment_to_kernel_env(v_env_4326_);
lean_dec_ref(v_env_4326_);
if (v_isShared_4204_ == 0)
{
lean_ctor_set_tag(v___x_4203_, 1);
lean_ctor_set(v___x_4203_, 1, v_fst_4201_);
lean_ctor_set(v___x_4203_, 0, v___x_4327_);
v___x_4329_ = v___x_4203_;
goto v_reusejp_4328_;
}
else
{
lean_object* v_reuseFailAlloc_4331_; 
v_reuseFailAlloc_4331_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4331_, 0, v___x_4327_);
lean_ctor_set(v_reuseFailAlloc_4331_, 1, v_fst_4201_);
v___x_4329_ = v_reuseFailAlloc_4331_;
goto v_reusejp_4328_;
}
v_reusejp_4328_:
{
lean_object* v___x_4330_; 
v___x_4330_ = l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0___redArg(v___x_4329_, v___y_4101_, v___y_4102_);
return v___x_4330_;
}
}
v___jp_4210_:
{
lean_object* v_ref_4216_; uint8_t v___x_4217_; uint8_t v___x_4218_; lean_object* v___x_4219_; 
v_ref_4216_ = lean_ctor_get(v___y_4213_, 2);
v___x_4217_ = 0;
v___x_4218_ = lean_unbox(v_snd_4206_);
lean_dec(v_snd_4206_);
lean_inc_ref(v___y_4214_);
v___x_4219_ = l_Lean_Environment_addConstAsync(v___y_4214_, v_fst_4201_, v___x_4218_, v___y_4215_, v___x_4217_, v___x_4095_);
if (lean_obj_tag(v___x_4219_) == 0)
{
lean_object* v_a_4220_; lean_object* v_mainEnv_4221_; lean_object* v_asyncEnv_4222_; lean_object* v___f_4223_; lean_object* v___f_4224_; lean_object* v___x_4225_; 
lean_del_object(v___x_4208_);
v_a_4220_ = lean_ctor_get(v___x_4219_, 0);
lean_inc_n(v_a_4220_, 3);
lean_dec_ref_known(v___x_4219_, 1);
v_mainEnv_4221_ = lean_ctor_get(v_a_4220_, 0);
lean_inc_ref(v_mainEnv_4221_);
v_asyncEnv_4222_ = lean_ctor_get(v_a_4220_, 1);
lean_inc_ref_n(v_asyncEnv_4222_, 2);
lean_inc(v_ref_4216_);
lean_inc(v___y_4212_);
v___f_4223_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__0___boxed), 5, 3);
lean_closure_set(v___f_4223_, 0, v___y_4212_);
lean_closure_set(v___f_4223_, 1, v_a_4220_);
lean_closure_set(v___f_4223_, 2, v_ref_4216_);
lean_inc(v_decl_4094_);
v___f_4224_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__2___boxed), 7, 3);
lean_closure_set(v___f_4224_, 0, v_a_4220_);
lean_closure_set(v___f_4224_, 1, v_asyncEnv_4222_);
lean_closure_set(v___f_4224_, 2, v_decl_4094_);
v___x_4225_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4225_, 0, v_fst_4205_);
if (lean_obj_tag(v___y_4211_) == 0)
{
lean_inc_ref(v___x_4225_);
lean_inc(v_ref_4216_);
v___y_4118_ = v___x_4217_;
v___y_4119_ = v_mainEnv_4221_;
v___y_4120_ = v_asyncEnv_4222_;
v___y_4121_ = v_a_4220_;
v___y_4122_ = v_ref_4216_;
v___y_4123_ = v___y_4214_;
v___y_4124_ = v___f_4223_;
v___y_4125_ = v___y_4212_;
v___y_4126_ = v___x_4225_;
v___y_4127_ = v___y_4213_;
v___y_4128_ = v___f_4224_;
v___y_4129_ = v___x_4225_;
goto v___jp_4117_;
}
else
{
lean_inc(v_ref_4216_);
v___y_4118_ = v___x_4217_;
v___y_4119_ = v_mainEnv_4221_;
v___y_4120_ = v_asyncEnv_4222_;
v___y_4121_ = v_a_4220_;
v___y_4122_ = v_ref_4216_;
v___y_4123_ = v___y_4214_;
v___y_4124_ = v___f_4223_;
v___y_4125_ = v___y_4212_;
v___y_4126_ = v___x_4225_;
v___y_4127_ = v___y_4213_;
v___y_4128_ = v___f_4224_;
v___y_4129_ = v___y_4211_;
goto v___jp_4117_;
}
}
else
{
lean_object* v_a_4226_; lean_object* v___x_4228_; uint8_t v_isShared_4229_; uint8_t v_isSharedCheck_4239_; 
lean_dec_ref(v___y_4214_);
lean_dec(v___y_4211_);
lean_dec(v_fst_4205_);
lean_dec(v_decl_4094_);
v_a_4226_ = lean_ctor_get(v___x_4219_, 0);
v_isSharedCheck_4239_ = !lean_is_exclusive(v___x_4219_);
if (v_isSharedCheck_4239_ == 0)
{
v___x_4228_ = v___x_4219_;
v_isShared_4229_ = v_isSharedCheck_4239_;
goto v_resetjp_4227_;
}
else
{
lean_inc(v_a_4226_);
lean_dec(v___x_4219_);
v___x_4228_ = lean_box(0);
v_isShared_4229_ = v_isSharedCheck_4239_;
goto v_resetjp_4227_;
}
v_resetjp_4227_:
{
lean_object* v___x_4230_; lean_object* v___x_4231_; lean_object* v___x_4232_; lean_object* v___x_4234_; 
v___x_4230_ = lean_io_error_to_string(v_a_4226_);
v___x_4231_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4231_, 0, v___x_4230_);
v___x_4232_ = l_Lean_MessageData_ofFormat(v___x_4231_);
lean_inc(v_ref_4216_);
if (v_isShared_4209_ == 0)
{
lean_ctor_set(v___x_4208_, 1, v___x_4232_);
lean_ctor_set(v___x_4208_, 0, v_ref_4216_);
v___x_4234_ = v___x_4208_;
goto v_reusejp_4233_;
}
else
{
lean_object* v_reuseFailAlloc_4238_; 
v_reuseFailAlloc_4238_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4238_, 0, v_ref_4216_);
lean_ctor_set(v_reuseFailAlloc_4238_, 1, v___x_4232_);
v___x_4234_ = v_reuseFailAlloc_4238_;
goto v_reusejp_4233_;
}
v_reusejp_4233_:
{
lean_object* v___x_4236_; 
if (v_isShared_4229_ == 0)
{
lean_ctor_set(v___x_4228_, 0, v___x_4234_);
v___x_4236_ = v___x_4228_;
goto v_reusejp_4235_;
}
else
{
lean_object* v_reuseFailAlloc_4237_; 
v_reuseFailAlloc_4237_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4237_, 0, v___x_4234_);
v___x_4236_ = v_reuseFailAlloc_4237_;
goto v_reusejp_4235_;
}
v_reusejp_4235_:
{
return v___x_4236_;
}
}
}
}
}
v___jp_4240_:
{
lean_object* v___x_4244_; 
v___x_4244_ = lean_st_ref_get(v___y_4243_);
if (lean_obj_tag(v_exportedInfo_x3f_4241_) == 0)
{
lean_object* v_env_4245_; lean_object* v___x_4246_; 
v_env_4245_ = lean_ctor_get(v___x_4244_, 0);
lean_inc_ref(v_env_4245_);
lean_dec(v___x_4244_);
v___x_4246_ = lean_box(0);
v___y_4211_ = v_exportedInfo_x3f_4241_;
v___y_4212_ = v___y_4243_;
v___y_4213_ = v___y_4242_;
v___y_4214_ = v_env_4245_;
v___y_4215_ = v___x_4246_;
goto v___jp_4210_;
}
else
{
lean_object* v_env_4247_; lean_object* v_val_4248_; uint8_t v___x_4249_; lean_object* v___x_4250_; lean_object* v___x_4251_; 
v_env_4247_ = lean_ctor_get(v___x_4244_, 0);
lean_inc_ref(v_env_4247_);
lean_dec(v___x_4244_);
v_val_4248_ = lean_ctor_get(v_exportedInfo_x3f_4241_, 0);
v___x_4249_ = l_Lean_ConstantKind_ofConstantInfo(v_val_4248_);
v___x_4250_ = lean_box(v___x_4249_);
v___x_4251_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4251_, 0, v___x_4250_);
v___y_4211_ = v_exportedInfo_x3f_4241_;
v___y_4212_ = v___y_4243_;
v___y_4213_ = v___y_4242_;
v___y_4214_ = v_env_4247_;
v___y_4215_ = v___x_4251_;
goto v___jp_4210_;
}
}
v___jp_4252_:
{
lean_object* v___x_4255_; 
lean_inc(v_fst_4205_);
v___x_4255_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4255_, 0, v_fst_4205_);
v_exportedInfo_x3f_4241_ = v___x_4255_;
v___y_4242_ = v___y_4253_;
v___y_4243_ = v___y_4254_;
goto v___jp_4240_;
}
v___jp_4256_:
{
lean_object* v___x_4259_; 
lean_inc(v_fst_4205_);
v___x_4259_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4259_, 0, v_fst_4205_);
v_exportedInfo_x3f_4241_ = v___x_4259_;
v___y_4242_ = v___y_4257_;
v___y_4243_ = v___y_4258_;
goto v___jp_4240_;
}
v___jp_4260_:
{
lean_object* v___x_4263_; uint8_t v___x_4264_; 
lean_inc(v_decl_4094_);
v___x_4263_ = l_Lean_Declaration_getTopLevelNames(v_decl_4094_);
v___x_4264_ = l_List_all___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__2(v___x_4263_);
lean_dec(v___x_4263_);
if (v___x_4264_ == 0)
{
lean_dec(v___x_4098_);
if (lean_obj_tag(v_exportedInfo_x3f_4100_) == 0)
{
lean_object* v_toCold_4265_; lean_object* v_options_4266_; uint8_t v_hasTrace_4267_; 
lean_dec_ref(v___x_4097_);
v_toCold_4265_ = lean_ctor_get(v___y_4261_, 0);
v_options_4266_ = lean_ctor_get(v_toCold_4265_, 2);
v_hasTrace_4267_ = lean_ctor_get_uint8(v_options_4266_, sizeof(void*)*1);
if (v_hasTrace_4267_ == 0)
{
lean_dec(v_cls_4096_);
v___y_4253_ = v___y_4261_;
v___y_4254_ = v___y_4262_;
goto v___jp_4252_;
}
else
{
lean_object* v_inheritedTraceOptions_4268_; lean_object* v___x_4269_; lean_object* v___x_4270_; uint8_t v___x_4271_; 
v_inheritedTraceOptions_4268_ = lean_ctor_get(v_toCold_4265_, 11);
v___x_4269_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0));
lean_inc(v_cls_4096_);
v___x_4270_ = l_Lean_Name_append(v___x_4269_, v_cls_4096_);
v___x_4271_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4268_, v_options_4266_, v___x_4270_);
lean_dec(v___x_4270_);
if (v___x_4271_ == 0)
{
lean_dec(v_cls_4096_);
v___y_4253_ = v___y_4261_;
v___y_4254_ = v___y_4262_;
goto v___jp_4252_;
}
else
{
lean_object* v___x_4272_; lean_object* v___x_4273_; 
v___x_4272_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3);
v___x_4273_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4096_, v___x_4272_, v___y_4261_, v___y_4262_);
if (lean_obj_tag(v___x_4273_) == 0)
{
lean_dec_ref_known(v___x_4273_, 1);
v___y_4253_ = v___y_4261_;
v___y_4254_ = v___y_4262_;
goto v___jp_4252_;
}
else
{
lean_del_object(v___x_4208_);
lean_dec(v_snd_4206_);
lean_dec(v_fst_4205_);
lean_dec(v_fst_4201_);
lean_dec(v_decl_4094_);
return v___x_4273_;
}
}
}
}
else
{
lean_object* v___x_4274_; lean_object* v_env_4275_; lean_object* v___x_4276_; lean_object* v___x_4277_; uint8_t v___x_4278_; lean_object* v___x_4279_; 
lean_dec(v_cls_4096_);
v___x_4274_ = lean_st_ref_get(v___y_4262_);
v_env_4275_ = lean_ctor_get(v___x_4274_, 0);
lean_inc_ref(v_env_4275_);
lean_dec(v___x_4274_);
v___x_4276_ = l___private_Lean_OriginalConstKind_0__Lean_privateConstKindsExt;
v___x_4277_ = lean_box(1);
v___x_4278_ = 0;
lean_inc(v_fst_4201_);
v___x_4279_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v___x_4276_, v_env_4275_, v_fst_4201_, v___x_4277_, v___x_4278_);
if (lean_obj_tag(v___x_4279_) == 0)
{
lean_object* v___x_4280_; lean_object* v_env_4281_; lean_object* v_nextMacroScope_4282_; lean_object* v_ngen_4283_; lean_object* v_auxDeclNGen_4284_; lean_object* v_traceState_4285_; lean_object* v_recordedDeps_4286_; lean_object* v_messages_4287_; lean_object* v_infoState_4288_; lean_object* v_snapshotTasks_4289_; lean_object* v___x_4291_; uint8_t v_isShared_4292_; uint8_t v_isSharedCheck_4298_; 
v___x_4280_ = lean_st_ref_take(v___y_4262_);
v_env_4281_ = lean_ctor_get(v___x_4280_, 0);
v_nextMacroScope_4282_ = lean_ctor_get(v___x_4280_, 1);
v_ngen_4283_ = lean_ctor_get(v___x_4280_, 2);
v_auxDeclNGen_4284_ = lean_ctor_get(v___x_4280_, 3);
v_traceState_4285_ = lean_ctor_get(v___x_4280_, 4);
v_recordedDeps_4286_ = lean_ctor_get(v___x_4280_, 6);
v_messages_4287_ = lean_ctor_get(v___x_4280_, 7);
v_infoState_4288_ = lean_ctor_get(v___x_4280_, 8);
v_snapshotTasks_4289_ = lean_ctor_get(v___x_4280_, 9);
v_isSharedCheck_4298_ = !lean_is_exclusive(v___x_4280_);
if (v_isSharedCheck_4298_ == 0)
{
lean_object* v_unused_4299_; 
v_unused_4299_ = lean_ctor_get(v___x_4280_, 5);
lean_dec(v_unused_4299_);
v___x_4291_ = v___x_4280_;
v_isShared_4292_ = v_isSharedCheck_4298_;
goto v_resetjp_4290_;
}
else
{
lean_inc(v_snapshotTasks_4289_);
lean_inc(v_infoState_4288_);
lean_inc(v_messages_4287_);
lean_inc(v_recordedDeps_4286_);
lean_inc(v_traceState_4285_);
lean_inc(v_auxDeclNGen_4284_);
lean_inc(v_ngen_4283_);
lean_inc(v_nextMacroScope_4282_);
lean_inc(v_env_4281_);
lean_dec(v___x_4280_);
v___x_4291_ = lean_box(0);
v_isShared_4292_ = v_isSharedCheck_4298_;
goto v_resetjp_4290_;
}
v_resetjp_4290_:
{
lean_object* v___x_4293_; lean_object* v___x_4295_; 
lean_inc(v_snd_4206_);
lean_inc(v_fst_4201_);
v___x_4293_ = l_Lean_MapDeclarationExtension_insert___redArg(v___x_4276_, v_env_4281_, v_fst_4201_, v_snd_4206_, v___x_4264_);
if (v_isShared_4292_ == 0)
{
lean_ctor_set(v___x_4291_, 5, v___x_4097_);
lean_ctor_set(v___x_4291_, 0, v___x_4293_);
v___x_4295_ = v___x_4291_;
goto v_reusejp_4294_;
}
else
{
lean_object* v_reuseFailAlloc_4297_; 
v_reuseFailAlloc_4297_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4297_, 0, v___x_4293_);
lean_ctor_set(v_reuseFailAlloc_4297_, 1, v_nextMacroScope_4282_);
lean_ctor_set(v_reuseFailAlloc_4297_, 2, v_ngen_4283_);
lean_ctor_set(v_reuseFailAlloc_4297_, 3, v_auxDeclNGen_4284_);
lean_ctor_set(v_reuseFailAlloc_4297_, 4, v_traceState_4285_);
lean_ctor_set(v_reuseFailAlloc_4297_, 5, v___x_4097_);
lean_ctor_set(v_reuseFailAlloc_4297_, 6, v_recordedDeps_4286_);
lean_ctor_set(v_reuseFailAlloc_4297_, 7, v_messages_4287_);
lean_ctor_set(v_reuseFailAlloc_4297_, 8, v_infoState_4288_);
lean_ctor_set(v_reuseFailAlloc_4297_, 9, v_snapshotTasks_4289_);
v___x_4295_ = v_reuseFailAlloc_4297_;
goto v_reusejp_4294_;
}
v_reusejp_4294_:
{
lean_object* v___x_4296_; 
v___x_4296_ = lean_st_ref_put(v___y_4262_, v___x_4295_);
v_exportedInfo_x3f_4241_ = v_exportedInfo_x3f_4100_;
v___y_4242_ = v___y_4261_;
v___y_4243_ = v___y_4262_;
goto v___jp_4240_;
}
}
}
else
{
lean_dec_ref_known(v___x_4279_, 1);
lean_dec_ref(v___x_4097_);
v_exportedInfo_x3f_4241_ = v_exportedInfo_x3f_4100_;
v___y_4242_ = v___y_4261_;
v___y_4243_ = v___y_4262_;
goto v___jp_4240_;
}
}
}
else
{
lean_object* v___x_4300_; lean_object* v___x_4301_; lean_object* v_a_4302_; uint8_t v___x_4303_; 
lean_dec(v_exportedInfo_x3f_4100_);
lean_dec_ref(v___x_4097_);
v___x_4300_ = l_Lean_ResolveName_backward_privateInPublic;
v___x_4301_ = l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3___redArg(v___x_4300_, v___y_4261_);
v_a_4302_ = lean_ctor_get(v___x_4301_, 0);
lean_inc(v_a_4302_);
lean_dec_ref(v___x_4301_);
v___x_4303_ = lean_unbox(v_a_4302_);
lean_dec(v_a_4302_);
if (v___x_4303_ == 0)
{
lean_object* v_toCold_4304_; lean_object* v_options_4305_; uint8_t v_hasTrace_4306_; 
v_toCold_4304_ = lean_ctor_get(v___y_4261_, 0);
v_options_4305_ = lean_ctor_get(v_toCold_4304_, 2);
v_hasTrace_4306_ = lean_ctor_get_uint8(v_options_4305_, sizeof(void*)*1);
if (v_hasTrace_4306_ == 0)
{
lean_dec(v_cls_4096_);
v_exportedInfo_x3f_4241_ = v___x_4098_;
v___y_4242_ = v___y_4261_;
v___y_4243_ = v___y_4262_;
goto v___jp_4240_;
}
else
{
lean_object* v_inheritedTraceOptions_4307_; lean_object* v___x_4308_; lean_object* v___x_4309_; uint8_t v___x_4310_; 
v_inheritedTraceOptions_4307_ = lean_ctor_get(v_toCold_4304_, 11);
v___x_4308_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0));
lean_inc(v_cls_4096_);
v___x_4309_ = l_Lean_Name_append(v___x_4308_, v_cls_4096_);
v___x_4310_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4307_, v_options_4305_, v___x_4309_);
lean_dec(v___x_4309_);
if (v___x_4310_ == 0)
{
lean_dec(v_cls_4096_);
v_exportedInfo_x3f_4241_ = v___x_4098_;
v___y_4242_ = v___y_4261_;
v___y_4243_ = v___y_4262_;
goto v___jp_4240_;
}
else
{
lean_object* v___x_4311_; lean_object* v___x_4312_; 
v___x_4311_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5);
v___x_4312_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4096_, v___x_4311_, v___y_4261_, v___y_4262_);
if (lean_obj_tag(v___x_4312_) == 0)
{
lean_dec_ref_known(v___x_4312_, 1);
v_exportedInfo_x3f_4241_ = v___x_4098_;
v___y_4242_ = v___y_4261_;
v___y_4243_ = v___y_4262_;
goto v___jp_4240_;
}
else
{
lean_del_object(v___x_4208_);
lean_dec(v_snd_4206_);
lean_dec(v_fst_4205_);
lean_dec(v_fst_4201_);
lean_dec(v___x_4098_);
lean_dec(v_decl_4094_);
return v___x_4312_;
}
}
}
}
else
{
lean_object* v_toCold_4313_; lean_object* v_options_4314_; uint8_t v_hasTrace_4315_; 
lean_dec(v___x_4098_);
v_toCold_4313_ = lean_ctor_get(v___y_4261_, 0);
v_options_4314_ = lean_ctor_get(v_toCold_4313_, 2);
v_hasTrace_4315_ = lean_ctor_get_uint8(v_options_4314_, sizeof(void*)*1);
if (v_hasTrace_4315_ == 0)
{
lean_dec(v_cls_4096_);
v___y_4257_ = v___y_4261_;
v___y_4258_ = v___y_4262_;
goto v___jp_4256_;
}
else
{
lean_object* v_inheritedTraceOptions_4316_; lean_object* v___x_4317_; lean_object* v___x_4318_; uint8_t v___x_4319_; 
v_inheritedTraceOptions_4316_ = lean_ctor_get(v_toCold_4313_, 11);
v___x_4317_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0));
lean_inc(v_cls_4096_);
v___x_4318_ = l_Lean_Name_append(v___x_4317_, v_cls_4096_);
v___x_4319_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4316_, v_options_4314_, v___x_4318_);
lean_dec(v___x_4318_);
if (v___x_4319_ == 0)
{
lean_dec(v_cls_4096_);
v___y_4257_ = v___y_4261_;
v___y_4258_ = v___y_4262_;
goto v___jp_4256_;
}
else
{
lean_object* v___x_4320_; lean_object* v___x_4321_; 
v___x_4320_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7);
v___x_4321_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4096_, v___x_4320_, v___y_4261_, v___y_4262_);
if (lean_obj_tag(v___x_4321_) == 0)
{
lean_dec_ref_known(v___x_4321_, 1);
v___y_4257_ = v___y_4261_;
v___y_4258_ = v___y_4262_;
goto v___jp_4256_;
}
else
{
lean_del_object(v___x_4208_);
lean_dec(v_snd_4206_);
lean_dec(v_fst_4205_);
lean_dec(v_fst_4201_);
lean_dec(v_decl_4094_);
return v___x_4321_;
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
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__14___boxed(lean_object* v_decl_4334_, lean_object* v___x_4335_, lean_object* v_cls_4336_, lean_object* v___x_4337_, lean_object* v___x_4338_, lean_object* v_____x_4339_, lean_object* v_exportedInfo_x3f_4340_, lean_object* v___y_4341_, lean_object* v___y_4342_, lean_object* v___y_4343_){
_start:
{
uint8_t v___x_55510__boxed_4344_; lean_object* v_res_4345_; 
v___x_55510__boxed_4344_ = lean_unbox(v___x_4335_);
v_res_4345_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__14(v_decl_4334_, v___x_55510__boxed_4344_, v_cls_4336_, v___x_4337_, v___x_4338_, v_____x_4339_, v_exportedInfo_x3f_4340_, v___y_4341_, v___y_4342_);
lean_dec(v___y_4342_);
lean_dec_ref(v___y_4341_);
return v_res_4345_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__11(lean_object* v___f_4346_, uint8_t v_forceExpose_4347_, lean_object* v___x_4348_, lean_object* v_cls_4349_, lean_object* v_defn_4350_, lean_object* v___y_4351_, lean_object* v___y_4352_){
_start:
{
lean_object* v_exportedInfo_x3f_4355_; lean_object* v___y_4356_; lean_object* v___y_4357_; lean_object* v___y_4367_; lean_object* v___y_4368_; lean_object* v___y_4369_; uint8_t v___y_4370_; lean_object* v___x_4374_; lean_object* v_env_4375_; lean_object* v___x_4376_; 
v___x_4374_ = lean_st_ref_get(v___y_4352_);
v_env_4375_ = lean_ctor_get(v___x_4374_, 0);
lean_inc_ref(v_env_4375_);
lean_dec(v___x_4374_);
v___x_4376_ = lean_st_ref_get(v___y_4352_);
if (v_forceExpose_4347_ == 0)
{
lean_object* v_env_4377_; lean_object* v___x_4378_; uint8_t v_isModule_4379_; 
v_env_4377_ = lean_ctor_get(v___x_4376_, 0);
lean_inc_ref(v_env_4377_);
lean_dec(v___x_4376_);
v___x_4378_ = l_Lean_Environment_header(v_env_4375_);
lean_dec_ref(v_env_4375_);
v_isModule_4379_ = lean_ctor_get_uint8(v___x_4378_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_4378_);
if (v_isModule_4379_ == 0)
{
lean_dec_ref(v_env_4377_);
lean_dec(v_cls_4349_);
v_exportedInfo_x3f_4355_ = v___x_4348_;
v___y_4356_ = v___y_4351_;
v___y_4357_ = v___y_4352_;
goto v___jp_4354_;
}
else
{
uint8_t v_isExporting_4380_; lean_object* v___y_4382_; lean_object* v___y_4383_; 
v_isExporting_4380_ = lean_ctor_get_uint8(v_env_4377_, sizeof(void*)*13);
lean_dec_ref(v_env_4377_);
if (v_isExporting_4380_ == 0)
{
lean_object* v_toCold_4388_; lean_object* v_options_4389_; uint8_t v_hasTrace_4390_; 
lean_dec(v___x_4348_);
v_toCold_4388_ = lean_ctor_get(v___y_4351_, 0);
v_options_4389_ = lean_ctor_get(v_toCold_4388_, 2);
v_hasTrace_4390_ = lean_ctor_get_uint8(v_options_4389_, sizeof(void*)*1);
if (v_hasTrace_4390_ == 0)
{
lean_dec(v_cls_4349_);
v___y_4382_ = v___y_4351_;
v___y_4383_ = v___y_4352_;
goto v___jp_4381_;
}
else
{
lean_object* v_inheritedTraceOptions_4391_; lean_object* v___x_4392_; lean_object* v___x_4393_; uint8_t v___x_4394_; 
v_inheritedTraceOptions_4391_ = lean_ctor_get(v_toCold_4388_, 11);
v___x_4392_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0));
lean_inc(v_cls_4349_);
v___x_4393_ = l_Lean_Name_append(v___x_4392_, v_cls_4349_);
v___x_4394_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4391_, v_options_4389_, v___x_4393_);
lean_dec(v___x_4393_);
if (v___x_4394_ == 0)
{
lean_dec(v_cls_4349_);
v___y_4382_ = v___y_4351_;
v___y_4383_ = v___y_4352_;
goto v___jp_4381_;
}
else
{
lean_object* v_toConstantVal_4395_; lean_object* v_name_4396_; lean_object* v___x_4397_; lean_object* v___x_4398_; lean_object* v___x_4399_; lean_object* v___x_4400_; lean_object* v___x_4401_; lean_object* v___x_4402_; 
v_toConstantVal_4395_ = lean_ctor_get(v_defn_4350_, 0);
v_name_4396_ = lean_ctor_get(v_toConstantVal_4395_, 0);
v___x_4397_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1);
lean_inc(v_name_4396_);
v___x_4398_ = l_Lean_MessageData_ofName(v_name_4396_);
v___x_4399_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4399_, 0, v___x_4397_);
lean_ctor_set(v___x_4399_, 1, v___x_4398_);
v___x_4400_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3);
v___x_4401_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4401_, 0, v___x_4399_);
lean_ctor_set(v___x_4401_, 1, v___x_4400_);
v___x_4402_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4349_, v___x_4401_, v___y_4351_, v___y_4352_);
if (lean_obj_tag(v___x_4402_) == 0)
{
lean_dec_ref_known(v___x_4402_, 1);
v___y_4382_ = v___y_4351_;
v___y_4383_ = v___y_4352_;
goto v___jp_4381_;
}
else
{
lean_dec_ref(v_defn_4350_);
lean_dec_ref(v___f_4346_);
return v___x_4402_;
}
}
}
}
else
{
lean_dec(v_cls_4349_);
v_exportedInfo_x3f_4355_ = v___x_4348_;
v___y_4356_ = v___y_4351_;
v___y_4357_ = v___y_4352_;
goto v___jp_4354_;
}
v___jp_4381_:
{
lean_object* v_toConstantVal_4384_; uint8_t v_safety_4385_; uint8_t v___x_4386_; uint8_t v___x_4387_; 
v_toConstantVal_4384_ = lean_ctor_get(v_defn_4350_, 0);
v_safety_4385_ = lean_ctor_get_uint8(v_defn_4350_, sizeof(void*)*4);
v___x_4386_ = 1;
v___x_4387_ = l_Lean_instBEqDefinitionSafety_beq(v_safety_4385_, v___x_4386_);
if (v___x_4387_ == 0)
{
lean_inc_ref(v_toConstantVal_4384_);
v___y_4367_ = v___y_4383_;
v___y_4368_ = v___y_4382_;
v___y_4369_ = v_toConstantVal_4384_;
v___y_4370_ = v_isModule_4379_;
goto v___jp_4366_;
}
else
{
lean_inc_ref(v_toConstantVal_4384_);
v___y_4367_ = v___y_4383_;
v___y_4368_ = v___y_4382_;
v___y_4369_ = v_toConstantVal_4384_;
v___y_4370_ = v_isExporting_4380_;
goto v___jp_4366_;
}
}
}
}
else
{
lean_dec(v___x_4376_);
lean_dec_ref(v_env_4375_);
lean_dec(v_cls_4349_);
v_exportedInfo_x3f_4355_ = v___x_4348_;
v___y_4356_ = v___y_4351_;
v___y_4357_ = v___y_4352_;
goto v___jp_4354_;
}
v___jp_4354_:
{
lean_object* v_toConstantVal_4358_; lean_object* v_name_4359_; lean_object* v___x_4360_; uint8_t v___x_4361_; lean_object* v___x_4362_; lean_object* v___x_4363_; lean_object* v___x_4364_; lean_object* v___x_4365_; 
v_toConstantVal_4358_ = lean_ctor_get(v_defn_4350_, 0);
v_name_4359_ = lean_ctor_get(v_toConstantVal_4358_, 0);
lean_inc(v_name_4359_);
v___x_4360_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4360_, 0, v_defn_4350_);
v___x_4361_ = 0;
v___x_4362_ = lean_box(v___x_4361_);
v___x_4363_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4363_, 0, v___x_4360_);
lean_ctor_set(v___x_4363_, 1, v___x_4362_);
v___x_4364_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4364_, 0, v_name_4359_);
lean_ctor_set(v___x_4364_, 1, v___x_4363_);
lean_inc(v___y_4357_);
lean_inc_ref(v___y_4356_);
v___x_4365_ = lean_apply_5(v___f_4346_, v___x_4364_, v_exportedInfo_x3f_4355_, v___y_4356_, v___y_4357_, lean_box(0));
return v___x_4365_;
}
v___jp_4366_:
{
lean_object* v___x_4371_; lean_object* v___x_4372_; lean_object* v___x_4373_; 
v___x_4371_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4371_, 0, v___y_4369_);
lean_ctor_set_uint8(v___x_4371_, sizeof(void*)*1, v___y_4370_);
v___x_4372_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4372_, 0, v___x_4371_);
v___x_4373_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4373_, 0, v___x_4372_);
v_exportedInfo_x3f_4355_ = v___x_4373_;
v___y_4356_ = v___y_4368_;
v___y_4357_ = v___y_4367_;
goto v___jp_4354_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__11___boxed(lean_object* v___f_4403_, lean_object* v_forceExpose_4404_, lean_object* v___x_4405_, lean_object* v_cls_4406_, lean_object* v_defn_4407_, lean_object* v___y_4408_, lean_object* v___y_4409_, lean_object* v___y_4410_){
_start:
{
uint8_t v_forceExpose_boxed_4411_; lean_object* v_res_4412_; 
v_forceExpose_boxed_4411_ = lean_unbox(v_forceExpose_4404_);
v_res_4412_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__11(v___f_4403_, v_forceExpose_boxed_4411_, v___x_4405_, v_cls_4406_, v_defn_4407_, v___y_4408_, v___y_4409_);
lean_dec(v___y_4409_);
lean_dec_ref(v___y_4408_);
return v_res_4412_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__13(lean_object* v_val_4413_, lean_object* v___f_4414_, lean_object* v_____r_4415_, lean_object* v___y_4416_, lean_object* v___y_4417_){
_start:
{
lean_object* v_toConstantVal_4419_; uint8_t v___x_4420_; lean_object* v___x_4421_; lean_object* v___x_4422_; lean_object* v___x_4423_; lean_object* v___x_4424_; lean_object* v___x_4425_; 
v_toConstantVal_4419_ = lean_ctor_get(v_val_4413_, 0);
v___x_4420_ = 0;
lean_inc_ref(v_toConstantVal_4419_);
v___x_4421_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4421_, 0, v_toConstantVal_4419_);
lean_ctor_set_uint8(v___x_4421_, sizeof(void*)*1, v___x_4420_);
v___x_4422_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4422_, 0, v___x_4421_);
v___x_4423_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4423_, 0, v___x_4422_);
v___x_4424_ = lean_box(0);
lean_inc(v___y_4417_);
lean_inc_ref(v___y_4416_);
v___x_4425_ = lean_apply_5(v___f_4414_, v___x_4424_, v___x_4423_, v___y_4416_, v___y_4417_, lean_box(0));
return v___x_4425_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__13___boxed(lean_object* v_val_4426_, lean_object* v___f_4427_, lean_object* v_____r_4428_, lean_object* v___y_4429_, lean_object* v___y_4430_, lean_object* v___y_4431_){
_start:
{
lean_object* v_res_4432_; 
v_res_4432_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__13(v_val_4426_, v___f_4427_, v_____r_4428_, v___y_4429_, v___y_4430_);
lean_dec(v___y_4430_);
lean_dec_ref(v___y_4429_);
lean_dec_ref(v_val_4426_);
return v_res_4432_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__1(lean_object* v_x_4433_, lean_object* v_x_4434_){
_start:
{
if (lean_obj_tag(v_x_4434_) == 0)
{
return v_x_4433_;
}
else
{
lean_object* v_head_4435_; lean_object* v_tail_4436_; lean_object* v___x_4437_; 
v_head_4435_ = lean_ctor_get(v_x_4434_, 0);
lean_inc(v_head_4435_);
v_tail_4436_ = lean_ctor_get(v_x_4434_, 1);
lean_inc(v_tail_4436_);
lean_dec_ref_known(v_x_4434_, 2);
v___x_4437_ = l___private_Lean_AddDecl_0__Lean_registerNamePrefixes(v_x_4433_, v_head_4435_);
v_x_4433_ = v___x_4437_;
v_x_4434_ = v_tail_4436_;
goto _start;
}
}
}
static lean_object* _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0(void){
_start:
{
lean_object* v_cls_4439_; lean_object* v___x_4440_; lean_object* v___x_4441_; 
v_cls_4439_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_initFn___closed__1_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2_));
v___x_4440_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0));
v___x_4441_ = l_Lean_Name_append(v___x_4440_, v_cls_4439_);
return v___x_4441_;
}
}
static lean_object* _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__2(void){
_start:
{
lean_object* v___x_4443_; lean_object* v___x_4444_; 
v___x_4443_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__1));
v___x_4444_ = l_Lean_stringToMessageData(v___x_4443_);
return v___x_4444_;
}
}
static lean_object* _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__4(void){
_start:
{
lean_object* v___x_4446_; lean_object* v___x_4447_; 
v___x_4446_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__3));
v___x_4447_ = l_Lean_stringToMessageData(v___x_4446_);
return v___x_4447_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore(lean_object* v_decl_4448_, uint8_t v_forceExpose_4449_, lean_object* v_a_4450_, lean_object* v_a_4451_){
_start:
{
lean_object* v___y_4454_; lean_object* v___y_4455_; lean_object* v_a_4456_; lean_object* v___y_4467_; lean_object* v___y_4468_; lean_object* v_a_4469_; lean_object* v_toCold_4479_; lean_object* v_options_4480_; lean_object* v_inheritedTraceOptions_4481_; uint8_t v_hasTrace_4482_; lean_object* v___y_4484_; uint8_t v___y_4485_; lean_object* v___y_4486_; lean_object* v___y_4487_; lean_object* v___y_4488_; lean_object* v___y_4489_; lean_object* v___y_4490_; lean_object* v___y_4491_; lean_object* v___y_4492_; lean_object* v___y_4493_; lean_object* v___y_4494_; lean_object* v___y_4495_; lean_object* v___y_4567_; lean_object* v___y_4568_; lean_object* v___y_4569_; lean_object* v___y_4570_; lean_object* v___y_4571_; uint8_t v___y_4572_; lean_object* v___y_4573_; lean_object* v___y_4574_; lean_object* v___y_4597_; lean_object* v___y_4598_; uint8_t v___y_4599_; lean_object* v_exportedInfo_x3f_4600_; lean_object* v___y_4601_; lean_object* v___y_4602_; lean_object* v___y_4612_; lean_object* v___y_4613_; uint8_t v___y_4614_; lean_object* v___y_4615_; lean_object* v___y_4616_; lean_object* v___y_4619_; lean_object* v___y_4620_; uint8_t v___y_4621_; lean_object* v___y_4622_; lean_object* v___y_4623_; lean_object* v_cls_4625_; lean_object* v___y_4627_; lean_object* v_options_4628_; lean_object* v_inheritedTraceOptions_4629_; lean_object* v___y_4630_; 
v_toCold_4479_ = lean_ctor_get(v_a_4450_, 0);
v_options_4480_ = lean_ctor_get(v_toCold_4479_, 2);
v_inheritedTraceOptions_4481_ = lean_ctor_get(v_toCold_4479_, 11);
v_hasTrace_4482_ = lean_ctor_get_uint8(v_options_4480_, sizeof(void*)*1);
v_cls_4625_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_initFn___closed__1_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2_));
if (v_hasTrace_4482_ == 0)
{
lean_object* v___x_4637_; lean_object* v_env_4638_; lean_object* v_nextMacroScope_4639_; lean_object* v_ngen_4640_; lean_object* v_auxDeclNGen_4641_; lean_object* v_traceState_4642_; lean_object* v_recordedDeps_4643_; lean_object* v_messages_4644_; lean_object* v_infoState_4645_; lean_object* v_snapshotTasks_4646_; lean_object* v___x_4648_; uint8_t v_isShared_4649_; uint8_t v_isSharedCheck_4847_; 
v___x_4637_ = lean_st_ref_take(v_a_4451_);
v_env_4638_ = lean_ctor_get(v___x_4637_, 0);
v_nextMacroScope_4639_ = lean_ctor_get(v___x_4637_, 1);
v_ngen_4640_ = lean_ctor_get(v___x_4637_, 2);
v_auxDeclNGen_4641_ = lean_ctor_get(v___x_4637_, 3);
v_traceState_4642_ = lean_ctor_get(v___x_4637_, 4);
v_recordedDeps_4643_ = lean_ctor_get(v___x_4637_, 6);
v_messages_4644_ = lean_ctor_get(v___x_4637_, 7);
v_infoState_4645_ = lean_ctor_get(v___x_4637_, 8);
v_snapshotTasks_4646_ = lean_ctor_get(v___x_4637_, 9);
v_isSharedCheck_4847_ = !lean_is_exclusive(v___x_4637_);
if (v_isSharedCheck_4847_ == 0)
{
lean_object* v_unused_4848_; 
v_unused_4848_ = lean_ctor_get(v___x_4637_, 5);
lean_dec(v_unused_4848_);
v___x_4648_ = v___x_4637_;
v_isShared_4649_ = v_isSharedCheck_4847_;
goto v_resetjp_4647_;
}
else
{
lean_inc(v_snapshotTasks_4646_);
lean_inc(v_infoState_4645_);
lean_inc(v_messages_4644_);
lean_inc(v_recordedDeps_4643_);
lean_inc(v_traceState_4642_);
lean_inc(v_auxDeclNGen_4641_);
lean_inc(v_ngen_4640_);
lean_inc(v_nextMacroScope_4639_);
lean_inc(v_env_4638_);
lean_dec(v___x_4637_);
v___x_4648_ = lean_box(0);
v_isShared_4649_ = v_isSharedCheck_4847_;
goto v_resetjp_4647_;
}
v_resetjp_4647_:
{
lean_object* v___x_4650_; lean_object* v___x_4651_; lean_object* v___x_4652_; lean_object* v___x_4654_; 
lean_inc(v_decl_4448_);
v___x_4650_ = l_Lean_Declaration_getNames(v_decl_4448_);
v___x_4651_ = l_List_foldl___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__1(v_env_4638_, v___x_4650_);
v___x_4652_ = lean_obj_once(&l_Lean_snapshotEnvLinterOptions___closed__2, &l_Lean_snapshotEnvLinterOptions___closed__2_once, _init_l_Lean_snapshotEnvLinterOptions___closed__2);
if (v_isShared_4649_ == 0)
{
lean_ctor_set(v___x_4648_, 5, v___x_4652_);
lean_ctor_set(v___x_4648_, 0, v___x_4651_);
v___x_4654_ = v___x_4648_;
goto v_reusejp_4653_;
}
else
{
lean_object* v_reuseFailAlloc_4846_; 
v_reuseFailAlloc_4846_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4846_, 0, v___x_4651_);
lean_ctor_set(v_reuseFailAlloc_4846_, 1, v_nextMacroScope_4639_);
lean_ctor_set(v_reuseFailAlloc_4846_, 2, v_ngen_4640_);
lean_ctor_set(v_reuseFailAlloc_4846_, 3, v_auxDeclNGen_4641_);
lean_ctor_set(v_reuseFailAlloc_4846_, 4, v_traceState_4642_);
lean_ctor_set(v_reuseFailAlloc_4846_, 5, v___x_4652_);
lean_ctor_set(v_reuseFailAlloc_4846_, 6, v_recordedDeps_4643_);
lean_ctor_set(v_reuseFailAlloc_4846_, 7, v_messages_4644_);
lean_ctor_set(v_reuseFailAlloc_4846_, 8, v_infoState_4645_);
lean_ctor_set(v_reuseFailAlloc_4846_, 9, v_snapshotTasks_4646_);
v___x_4654_ = v_reuseFailAlloc_4846_;
goto v_reusejp_4653_;
}
v_reusejp_4653_:
{
lean_object* v___x_4655_; lean_object* v___x_4656_; lean_object* v___y_4658_; lean_object* v___y_4659_; lean_object* v___y_4660_; uint8_t v___y_4661_; lean_object* v___y_4662_; lean_object* v___y_4663_; lean_object* v_fst_4722_; lean_object* v_fst_4723_; uint8_t v_snd_4724_; lean_object* v_exportedInfo_x3f_4725_; lean_object* v___y_4726_; lean_object* v___y_4727_; lean_object* v___y_4737_; lean_object* v_exportedInfo_x3f_4738_; lean_object* v___y_4739_; lean_object* v___y_4740_; lean_object* v___y_4746_; lean_object* v___y_4747_; lean_object* v___y_4748_; lean_object* v___y_4749_; uint8_t v___y_4750_; uint8_t v___y_4755_; lean_object* v___y_4756_; lean_object* v_toConstantVal_4757_; uint8_t v_safety_4758_; lean_object* v___y_4759_; lean_object* v___y_4760_; uint8_t v___y_4764_; lean_object* v___y_4765_; lean_object* v___y_4766_; lean_object* v___y_4767_; lean_object* v_defn_4771_; lean_object* v___y_4772_; lean_object* v___y_4773_; 
v___x_4655_ = lean_st_ref_put(v_a_4451_, v___x_4654_);
v___x_4656_ = lean_box(0);
switch(lean_obj_tag(v_decl_4448_))
{
case 2:
{
lean_object* v_val_4796_; lean_object* v_exportedInfo_x3f_4798_; lean_object* v___y_4799_; lean_object* v___y_4800_; lean_object* v___x_4805_; 
v_val_4796_ = lean_ctor_get(v_decl_4448_, 0);
v___x_4805_ = lean_st_ref_get(v_a_4451_);
if (v_forceExpose_4449_ == 0)
{
lean_object* v_env_4806_; lean_object* v___x_4807_; uint8_t v_isModule_4808_; 
v_env_4806_ = lean_ctor_get(v___x_4805_, 0);
lean_inc_ref(v_env_4806_);
lean_dec(v___x_4805_);
v___x_4807_ = l_Lean_Environment_header(v_env_4806_);
lean_dec_ref(v_env_4806_);
v_isModule_4808_ = lean_ctor_get_uint8(v___x_4807_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_4807_);
if (v_isModule_4808_ == 0)
{
v_exportedInfo_x3f_4798_ = v___x_4656_;
v___y_4799_ = v_a_4450_;
v___y_4800_ = v_a_4451_;
goto v___jp_4797_;
}
else
{
lean_object* v_toConstantVal_4809_; lean_object* v___x_4810_; lean_object* v___x_4811_; lean_object* v___x_4812_; 
v_toConstantVal_4809_ = lean_ctor_get(v_val_4796_, 0);
lean_inc_ref(v_toConstantVal_4809_);
v___x_4810_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4810_, 0, v_toConstantVal_4809_);
lean_ctor_set_uint8(v___x_4810_, sizeof(void*)*1, v_hasTrace_4482_);
v___x_4811_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4811_, 0, v___x_4810_);
v___x_4812_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4812_, 0, v___x_4811_);
v_exportedInfo_x3f_4798_ = v___x_4812_;
v___y_4799_ = v_a_4450_;
v___y_4800_ = v_a_4451_;
goto v___jp_4797_;
}
}
else
{
lean_dec(v___x_4805_);
v_exportedInfo_x3f_4798_ = v___x_4656_;
v___y_4799_ = v_a_4450_;
v___y_4800_ = v_a_4451_;
goto v___jp_4797_;
}
v___jp_4797_:
{
lean_object* v_toConstantVal_4801_; lean_object* v_name_4802_; lean_object* v___x_4803_; uint8_t v___x_4804_; 
v_toConstantVal_4801_ = lean_ctor_get(v_val_4796_, 0);
v_name_4802_ = lean_ctor_get(v_toConstantVal_4801_, 0);
lean_inc_ref(v_val_4796_);
v___x_4803_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_4803_, 0, v_val_4796_);
v___x_4804_ = 1;
lean_inc(v_name_4802_);
v_fst_4722_ = v_name_4802_;
v_fst_4723_ = v___x_4803_;
v_snd_4724_ = v___x_4804_;
v_exportedInfo_x3f_4725_ = v_exportedInfo_x3f_4798_;
v___y_4726_ = v___y_4799_;
v___y_4727_ = v___y_4800_;
goto v___jp_4721_;
}
}
case 1:
{
lean_object* v_val_4813_; 
v_val_4813_ = lean_ctor_get(v_decl_4448_, 0);
lean_inc_ref(v_val_4813_);
v_defn_4771_ = v_val_4813_;
v___y_4772_ = v_a_4450_;
v___y_4773_ = v_a_4451_;
goto v___jp_4770_;
}
case 5:
{
lean_object* v_defns_4814_; 
v_defns_4814_ = lean_ctor_get(v_decl_4448_, 0);
if (lean_obj_tag(v_defns_4814_) == 1)
{
lean_object* v_tail_4815_; 
v_tail_4815_ = lean_ctor_get(v_defns_4814_, 1);
if (lean_obj_tag(v_tail_4815_) == 0)
{
lean_object* v_head_4816_; 
v_head_4816_ = lean_ctor_get(v_defns_4814_, 0);
lean_inc(v_head_4816_);
v_defn_4771_ = v_head_4816_;
v___y_4772_ = v_a_4450_;
v___y_4773_ = v_a_4451_;
goto v___jp_4770_;
}
else
{
lean_object* v___x_4817_; 
v___x_4817_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_4448_, v_a_4450_, v_a_4451_);
return v___x_4817_;
}
}
else
{
lean_object* v___x_4818_; 
v___x_4818_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_4448_, v_a_4450_, v_a_4451_);
return v___x_4818_;
}
}
case 3:
{
lean_object* v_val_4819_; lean_object* v_exportedInfo_x3f_4821_; lean_object* v___y_4822_; lean_object* v___y_4823_; lean_object* v___x_4828_; lean_object* v_env_4829_; lean_object* v___x_4830_; 
v_val_4819_ = lean_ctor_get(v_decl_4448_, 0);
v___x_4828_ = lean_st_ref_get(v_a_4451_);
v_env_4829_ = lean_ctor_get(v___x_4828_, 0);
lean_inc_ref(v_env_4829_);
lean_dec(v___x_4828_);
v___x_4830_ = lean_st_ref_get(v_a_4451_);
if (v_forceExpose_4449_ == 0)
{
lean_object* v_env_4831_; lean_object* v___x_4832_; uint8_t v_isModule_4833_; 
v_env_4831_ = lean_ctor_get(v___x_4830_, 0);
lean_inc_ref(v_env_4831_);
lean_dec(v___x_4830_);
v___x_4832_ = l_Lean_Environment_header(v_env_4829_);
lean_dec_ref(v_env_4829_);
v_isModule_4833_ = lean_ctor_get_uint8(v___x_4832_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_4832_);
if (v_isModule_4833_ == 0)
{
lean_dec_ref(v_env_4831_);
v_exportedInfo_x3f_4821_ = v___x_4656_;
v___y_4822_ = v_a_4450_;
v___y_4823_ = v_a_4451_;
goto v___jp_4820_;
}
else
{
uint8_t v_isExporting_4834_; 
v_isExporting_4834_ = lean_ctor_get_uint8(v_env_4831_, sizeof(void*)*13);
lean_dec_ref(v_env_4831_);
if (v_isExporting_4834_ == 0)
{
lean_object* v_toConstantVal_4835_; uint8_t v_isUnsafe_4836_; lean_object* v___x_4837_; lean_object* v___x_4838_; lean_object* v___x_4839_; 
v_toConstantVal_4835_ = lean_ctor_get(v_val_4819_, 0);
v_isUnsafe_4836_ = lean_ctor_get_uint8(v_val_4819_, sizeof(void*)*3);
lean_inc_ref(v_toConstantVal_4835_);
v___x_4837_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4837_, 0, v_toConstantVal_4835_);
lean_ctor_set_uint8(v___x_4837_, sizeof(void*)*1, v_isUnsafe_4836_);
v___x_4838_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4838_, 0, v___x_4837_);
v___x_4839_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4839_, 0, v___x_4838_);
v_exportedInfo_x3f_4821_ = v___x_4839_;
v___y_4822_ = v_a_4450_;
v___y_4823_ = v_a_4451_;
goto v___jp_4820_;
}
else
{
v_exportedInfo_x3f_4821_ = v___x_4656_;
v___y_4822_ = v_a_4450_;
v___y_4823_ = v_a_4451_;
goto v___jp_4820_;
}
}
}
else
{
lean_dec(v___x_4830_);
lean_dec_ref(v_env_4829_);
v_exportedInfo_x3f_4821_ = v___x_4656_;
v___y_4822_ = v_a_4450_;
v___y_4823_ = v_a_4451_;
goto v___jp_4820_;
}
v___jp_4820_:
{
lean_object* v_toConstantVal_4824_; lean_object* v_name_4825_; lean_object* v___x_4826_; uint8_t v___x_4827_; 
v_toConstantVal_4824_ = lean_ctor_get(v_val_4819_, 0);
v_name_4825_ = lean_ctor_get(v_toConstantVal_4824_, 0);
lean_inc_ref(v_val_4819_);
v___x_4826_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4826_, 0, v_val_4819_);
v___x_4827_ = 3;
lean_inc(v_name_4825_);
v_fst_4722_ = v_name_4825_;
v_fst_4723_ = v___x_4826_;
v_snd_4724_ = v___x_4827_;
v_exportedInfo_x3f_4725_ = v_exportedInfo_x3f_4821_;
v___y_4726_ = v___y_4822_;
v___y_4727_ = v___y_4823_;
goto v___jp_4721_;
}
}
case 0:
{
lean_object* v_val_4840_; lean_object* v_toConstantVal_4841_; lean_object* v_name_4842_; lean_object* v___x_4843_; uint8_t v___x_4844_; 
v_val_4840_ = lean_ctor_get(v_decl_4448_, 0);
v_toConstantVal_4841_ = lean_ctor_get(v_val_4840_, 0);
v_name_4842_ = lean_ctor_get(v_toConstantVal_4841_, 0);
lean_inc_ref(v_val_4840_);
v___x_4843_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4843_, 0, v_val_4840_);
v___x_4844_ = 2;
lean_inc(v_name_4842_);
v_fst_4722_ = v_name_4842_;
v_fst_4723_ = v___x_4843_;
v_snd_4724_ = v___x_4844_;
v_exportedInfo_x3f_4725_ = v___x_4656_;
v___y_4726_ = v_a_4450_;
v___y_4727_ = v_a_4451_;
goto v___jp_4721_;
}
default: 
{
lean_object* v___x_4845_; 
v___x_4845_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_4448_, v_a_4450_, v_a_4451_);
return v___x_4845_;
}
}
v___jp_4657_:
{
lean_object* v___x_4664_; uint8_t v___x_4665_; 
lean_inc(v_decl_4448_);
v___x_4664_ = l_Lean_Declaration_getTopLevelNames(v_decl_4448_);
v___x_4665_ = l_List_all___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__2(v___x_4664_);
lean_dec(v___x_4664_);
if (v___x_4665_ == 0)
{
if (lean_obj_tag(v___y_4660_) == 0)
{
lean_object* v_toCold_4666_; lean_object* v_options_4667_; uint8_t v_hasTrace_4668_; 
v_toCold_4666_ = lean_ctor_get(v___y_4662_, 0);
v_options_4667_ = lean_ctor_get(v_toCold_4666_, 2);
v_hasTrace_4668_ = lean_ctor_get_uint8(v_options_4667_, sizeof(void*)*1);
if (v_hasTrace_4668_ == 0)
{
v___y_4619_ = v___y_4658_;
v___y_4620_ = v___y_4659_;
v___y_4621_ = v___y_4661_;
v___y_4622_ = v___y_4662_;
v___y_4623_ = v___y_4663_;
goto v___jp_4618_;
}
else
{
lean_object* v_inheritedTraceOptions_4669_; lean_object* v___x_4670_; uint8_t v___x_4671_; 
v_inheritedTraceOptions_4669_ = lean_ctor_get(v_toCold_4666_, 11);
v___x_4670_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0, &l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0);
v___x_4671_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4669_, v_options_4667_, v___x_4670_);
if (v___x_4671_ == 0)
{
v___y_4619_ = v___y_4658_;
v___y_4620_ = v___y_4659_;
v___y_4621_ = v___y_4661_;
v___y_4622_ = v___y_4662_;
v___y_4623_ = v___y_4663_;
goto v___jp_4618_;
}
else
{
lean_object* v___x_4672_; lean_object* v___x_4673_; 
v___x_4672_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3);
v___x_4673_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4625_, v___x_4672_, v___y_4662_, v___y_4663_);
if (lean_obj_tag(v___x_4673_) == 0)
{
lean_dec_ref_known(v___x_4673_, 1);
v___y_4619_ = v___y_4658_;
v___y_4620_ = v___y_4659_;
v___y_4621_ = v___y_4661_;
v___y_4622_ = v___y_4662_;
v___y_4623_ = v___y_4663_;
goto v___jp_4618_;
}
else
{
lean_dec(v___y_4659_);
lean_dec_ref(v___y_4658_);
lean_dec(v_decl_4448_);
return v___x_4673_;
}
}
}
}
else
{
lean_object* v___x_4674_; lean_object* v_env_4675_; lean_object* v___x_4676_; lean_object* v___x_4677_; uint8_t v___x_4678_; lean_object* v___x_4679_; 
v___x_4674_ = lean_st_ref_get(v___y_4663_);
v_env_4675_ = lean_ctor_get(v___x_4674_, 0);
lean_inc_ref(v_env_4675_);
lean_dec(v___x_4674_);
v___x_4676_ = l___private_Lean_OriginalConstKind_0__Lean_privateConstKindsExt;
v___x_4677_ = lean_box(1);
v___x_4678_ = 0;
lean_inc(v___y_4659_);
v___x_4679_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v___x_4676_, v_env_4675_, v___y_4659_, v___x_4677_, v___x_4678_);
if (lean_obj_tag(v___x_4679_) == 0)
{
lean_object* v___x_4680_; lean_object* v_env_4681_; lean_object* v_nextMacroScope_4682_; lean_object* v_ngen_4683_; lean_object* v_auxDeclNGen_4684_; lean_object* v_traceState_4685_; lean_object* v_recordedDeps_4686_; lean_object* v_messages_4687_; lean_object* v_infoState_4688_; lean_object* v_snapshotTasks_4689_; lean_object* v___x_4691_; uint8_t v_isShared_4692_; uint8_t v_isSharedCheck_4699_; 
v___x_4680_ = lean_st_ref_take(v___y_4663_);
v_env_4681_ = lean_ctor_get(v___x_4680_, 0);
v_nextMacroScope_4682_ = lean_ctor_get(v___x_4680_, 1);
v_ngen_4683_ = lean_ctor_get(v___x_4680_, 2);
v_auxDeclNGen_4684_ = lean_ctor_get(v___x_4680_, 3);
v_traceState_4685_ = lean_ctor_get(v___x_4680_, 4);
v_recordedDeps_4686_ = lean_ctor_get(v___x_4680_, 6);
v_messages_4687_ = lean_ctor_get(v___x_4680_, 7);
v_infoState_4688_ = lean_ctor_get(v___x_4680_, 8);
v_snapshotTasks_4689_ = lean_ctor_get(v___x_4680_, 9);
v_isSharedCheck_4699_ = !lean_is_exclusive(v___x_4680_);
if (v_isSharedCheck_4699_ == 0)
{
lean_object* v_unused_4700_; 
v_unused_4700_ = lean_ctor_get(v___x_4680_, 5);
lean_dec(v_unused_4700_);
v___x_4691_ = v___x_4680_;
v_isShared_4692_ = v_isSharedCheck_4699_;
goto v_resetjp_4690_;
}
else
{
lean_inc(v_snapshotTasks_4689_);
lean_inc(v_infoState_4688_);
lean_inc(v_messages_4687_);
lean_inc(v_recordedDeps_4686_);
lean_inc(v_traceState_4685_);
lean_inc(v_auxDeclNGen_4684_);
lean_inc(v_ngen_4683_);
lean_inc(v_nextMacroScope_4682_);
lean_inc(v_env_4681_);
lean_dec(v___x_4680_);
v___x_4691_ = lean_box(0);
v_isShared_4692_ = v_isSharedCheck_4699_;
goto v_resetjp_4690_;
}
v_resetjp_4690_:
{
lean_object* v___x_4693_; lean_object* v___x_4694_; lean_object* v___x_4696_; 
v___x_4693_ = lean_box(v___y_4661_);
lean_inc(v___y_4659_);
v___x_4694_ = l_Lean_MapDeclarationExtension_insert___redArg(v___x_4676_, v_env_4681_, v___y_4659_, v___x_4693_, v___x_4665_);
if (v_isShared_4692_ == 0)
{
lean_ctor_set(v___x_4691_, 5, v___x_4652_);
lean_ctor_set(v___x_4691_, 0, v___x_4694_);
v___x_4696_ = v___x_4691_;
goto v_reusejp_4695_;
}
else
{
lean_object* v_reuseFailAlloc_4698_; 
v_reuseFailAlloc_4698_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4698_, 0, v___x_4694_);
lean_ctor_set(v_reuseFailAlloc_4698_, 1, v_nextMacroScope_4682_);
lean_ctor_set(v_reuseFailAlloc_4698_, 2, v_ngen_4683_);
lean_ctor_set(v_reuseFailAlloc_4698_, 3, v_auxDeclNGen_4684_);
lean_ctor_set(v_reuseFailAlloc_4698_, 4, v_traceState_4685_);
lean_ctor_set(v_reuseFailAlloc_4698_, 5, v___x_4652_);
lean_ctor_set(v_reuseFailAlloc_4698_, 6, v_recordedDeps_4686_);
lean_ctor_set(v_reuseFailAlloc_4698_, 7, v_messages_4687_);
lean_ctor_set(v_reuseFailAlloc_4698_, 8, v_infoState_4688_);
lean_ctor_set(v_reuseFailAlloc_4698_, 9, v_snapshotTasks_4689_);
v___x_4696_ = v_reuseFailAlloc_4698_;
goto v_reusejp_4695_;
}
v_reusejp_4695_:
{
lean_object* v___x_4697_; 
v___x_4697_ = lean_st_ref_put(v___y_4663_, v___x_4696_);
v___y_4597_ = v___y_4658_;
v___y_4598_ = v___y_4659_;
v___y_4599_ = v___y_4661_;
v_exportedInfo_x3f_4600_ = v___y_4660_;
v___y_4601_ = v___y_4662_;
v___y_4602_ = v___y_4663_;
goto v___jp_4596_;
}
}
}
else
{
lean_dec_ref_known(v___x_4679_, 1);
v___y_4597_ = v___y_4658_;
v___y_4598_ = v___y_4659_;
v___y_4599_ = v___y_4661_;
v_exportedInfo_x3f_4600_ = v___y_4660_;
v___y_4601_ = v___y_4662_;
v___y_4602_ = v___y_4663_;
goto v___jp_4596_;
}
}
}
else
{
lean_object* v___x_4701_; lean_object* v___x_4702_; lean_object* v_a_4703_; uint8_t v___x_4704_; 
lean_dec(v___y_4660_);
v___x_4701_ = l_Lean_ResolveName_backward_privateInPublic;
v___x_4702_ = l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3___redArg(v___x_4701_, v___y_4662_);
v_a_4703_ = lean_ctor_get(v___x_4702_, 0);
lean_inc(v_a_4703_);
lean_dec_ref(v___x_4702_);
v___x_4704_ = lean_unbox(v_a_4703_);
lean_dec(v_a_4703_);
if (v___x_4704_ == 0)
{
lean_object* v_toCold_4705_; lean_object* v_options_4706_; uint8_t v_hasTrace_4707_; 
v_toCold_4705_ = lean_ctor_get(v___y_4662_, 0);
v_options_4706_ = lean_ctor_get(v_toCold_4705_, 2);
v_hasTrace_4707_ = lean_ctor_get_uint8(v_options_4706_, sizeof(void*)*1);
if (v_hasTrace_4707_ == 0)
{
v___y_4597_ = v___y_4658_;
v___y_4598_ = v___y_4659_;
v___y_4599_ = v___y_4661_;
v_exportedInfo_x3f_4600_ = v___x_4656_;
v___y_4601_ = v___y_4662_;
v___y_4602_ = v___y_4663_;
goto v___jp_4596_;
}
else
{
lean_object* v_inheritedTraceOptions_4708_; lean_object* v___x_4709_; uint8_t v___x_4710_; 
v_inheritedTraceOptions_4708_ = lean_ctor_get(v_toCold_4705_, 11);
v___x_4709_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0, &l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0);
v___x_4710_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4708_, v_options_4706_, v___x_4709_);
if (v___x_4710_ == 0)
{
v___y_4597_ = v___y_4658_;
v___y_4598_ = v___y_4659_;
v___y_4599_ = v___y_4661_;
v_exportedInfo_x3f_4600_ = v___x_4656_;
v___y_4601_ = v___y_4662_;
v___y_4602_ = v___y_4663_;
goto v___jp_4596_;
}
else
{
lean_object* v___x_4711_; lean_object* v___x_4712_; 
v___x_4711_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5);
v___x_4712_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4625_, v___x_4711_, v___y_4662_, v___y_4663_);
if (lean_obj_tag(v___x_4712_) == 0)
{
lean_dec_ref_known(v___x_4712_, 1);
v___y_4597_ = v___y_4658_;
v___y_4598_ = v___y_4659_;
v___y_4599_ = v___y_4661_;
v_exportedInfo_x3f_4600_ = v___x_4656_;
v___y_4601_ = v___y_4662_;
v___y_4602_ = v___y_4663_;
goto v___jp_4596_;
}
else
{
lean_dec(v___y_4659_);
lean_dec_ref(v___y_4658_);
lean_dec(v_decl_4448_);
return v___x_4712_;
}
}
}
}
else
{
lean_object* v_toCold_4713_; lean_object* v_options_4714_; uint8_t v_hasTrace_4715_; 
v_toCold_4713_ = lean_ctor_get(v___y_4662_, 0);
v_options_4714_ = lean_ctor_get(v_toCold_4713_, 2);
v_hasTrace_4715_ = lean_ctor_get_uint8(v_options_4714_, sizeof(void*)*1);
if (v_hasTrace_4715_ == 0)
{
v___y_4612_ = v___y_4658_;
v___y_4613_ = v___y_4659_;
v___y_4614_ = v___y_4661_;
v___y_4615_ = v___y_4662_;
v___y_4616_ = v___y_4663_;
goto v___jp_4611_;
}
else
{
lean_object* v_inheritedTraceOptions_4716_; lean_object* v___x_4717_; uint8_t v___x_4718_; 
v_inheritedTraceOptions_4716_ = lean_ctor_get(v_toCold_4713_, 11);
v___x_4717_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0, &l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0);
v___x_4718_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4716_, v_options_4714_, v___x_4717_);
if (v___x_4718_ == 0)
{
v___y_4612_ = v___y_4658_;
v___y_4613_ = v___y_4659_;
v___y_4614_ = v___y_4661_;
v___y_4615_ = v___y_4662_;
v___y_4616_ = v___y_4663_;
goto v___jp_4611_;
}
else
{
lean_object* v___x_4719_; lean_object* v___x_4720_; 
v___x_4719_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7);
v___x_4720_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4625_, v___x_4719_, v___y_4662_, v___y_4663_);
if (lean_obj_tag(v___x_4720_) == 0)
{
lean_dec_ref_known(v___x_4720_, 1);
v___y_4612_ = v___y_4658_;
v___y_4613_ = v___y_4659_;
v___y_4614_ = v___y_4661_;
v___y_4615_ = v___y_4662_;
v___y_4616_ = v___y_4663_;
goto v___jp_4611_;
}
else
{
lean_dec(v___y_4659_);
lean_dec_ref(v___y_4658_);
lean_dec(v_decl_4448_);
return v___x_4720_;
}
}
}
}
}
}
v___jp_4721_:
{
lean_object* v___x_4728_; lean_object* v_env_4729_; uint8_t v___x_4730_; 
v___x_4728_ = lean_st_ref_get(v___y_4727_);
v_env_4729_ = lean_ctor_get(v___x_4728_, 0);
lean_inc_ref(v_env_4729_);
lean_dec(v___x_4728_);
v___x_4730_ = l_Lean_Environment_containsOnBranch(v_env_4729_, v_fst_4722_);
lean_dec_ref(v_env_4729_);
if (v___x_4730_ == 0)
{
v___y_4658_ = v_fst_4723_;
v___y_4659_ = v_fst_4722_;
v___y_4660_ = v_exportedInfo_x3f_4725_;
v___y_4661_ = v_snd_4724_;
v___y_4662_ = v___y_4726_;
v___y_4663_ = v___y_4727_;
goto v___jp_4657_;
}
else
{
lean_object* v___x_4731_; lean_object* v_env_4732_; lean_object* v___x_4733_; lean_object* v___x_4734_; lean_object* v___x_4735_; 
lean_dec(v_exportedInfo_x3f_4725_);
lean_dec_ref(v_fst_4723_);
lean_dec(v_decl_4448_);
v___x_4731_ = lean_st_ref_get(v___y_4727_);
v_env_4732_ = lean_ctor_get(v___x_4731_, 0);
lean_inc_ref(v_env_4732_);
lean_dec(v___x_4731_);
v___x_4733_ = lean_elab_environment_to_kernel_env(v_env_4732_);
lean_dec_ref(v_env_4732_);
v___x_4734_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4734_, 0, v___x_4733_);
lean_ctor_set(v___x_4734_, 1, v_fst_4722_);
v___x_4735_ = l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0___redArg(v___x_4734_, v___y_4726_, v___y_4727_);
return v___x_4735_;
}
}
v___jp_4736_:
{
lean_object* v_toConstantVal_4741_; lean_object* v_name_4742_; lean_object* v___x_4743_; uint8_t v___x_4744_; 
v_toConstantVal_4741_ = lean_ctor_get(v___y_4737_, 0);
v_name_4742_ = lean_ctor_get(v_toConstantVal_4741_, 0);
lean_inc(v_name_4742_);
v___x_4743_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4743_, 0, v___y_4737_);
v___x_4744_ = 0;
v_fst_4722_ = v_name_4742_;
v_fst_4723_ = v___x_4743_;
v_snd_4724_ = v___x_4744_;
v_exportedInfo_x3f_4725_ = v_exportedInfo_x3f_4738_;
v___y_4726_ = v___y_4739_;
v___y_4727_ = v___y_4740_;
goto v___jp_4721_;
}
v___jp_4745_:
{
lean_object* v___x_4751_; lean_object* v___x_4752_; lean_object* v___x_4753_; 
v___x_4751_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4751_, 0, v___y_4746_);
lean_ctor_set_uint8(v___x_4751_, sizeof(void*)*1, v___y_4750_);
v___x_4752_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4752_, 0, v___x_4751_);
v___x_4753_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4753_, 0, v___x_4752_);
v___y_4737_ = v___y_4749_;
v_exportedInfo_x3f_4738_ = v___x_4753_;
v___y_4739_ = v___y_4747_;
v___y_4740_ = v___y_4748_;
goto v___jp_4736_;
}
v___jp_4754_:
{
uint8_t v___x_4761_; uint8_t v___x_4762_; 
v___x_4761_ = 1;
v___x_4762_ = l_Lean_instBEqDefinitionSafety_beq(v_safety_4758_, v___x_4761_);
if (v___x_4762_ == 0)
{
v___y_4746_ = v_toConstantVal_4757_;
v___y_4747_ = v___y_4759_;
v___y_4748_ = v___y_4760_;
v___y_4749_ = v___y_4756_;
v___y_4750_ = v___y_4755_;
goto v___jp_4745_;
}
else
{
v___y_4746_ = v_toConstantVal_4757_;
v___y_4747_ = v___y_4759_;
v___y_4748_ = v___y_4760_;
v___y_4749_ = v___y_4756_;
v___y_4750_ = v_hasTrace_4482_;
goto v___jp_4745_;
}
}
v___jp_4763_:
{
lean_object* v_toConstantVal_4768_; uint8_t v_safety_4769_; 
v_toConstantVal_4768_ = lean_ctor_get(v___y_4765_, 0);
lean_inc_ref(v_toConstantVal_4768_);
v_safety_4769_ = lean_ctor_get_uint8(v___y_4765_, sizeof(void*)*4);
v___y_4755_ = v___y_4764_;
v___y_4756_ = v___y_4765_;
v_toConstantVal_4757_ = v_toConstantVal_4768_;
v_safety_4758_ = v_safety_4769_;
v___y_4759_ = v___y_4766_;
v___y_4760_ = v___y_4767_;
goto v___jp_4754_;
}
v___jp_4770_:
{
lean_object* v___x_4774_; lean_object* v_env_4775_; lean_object* v___x_4776_; 
v___x_4774_ = lean_st_ref_get(v___y_4773_);
v_env_4775_ = lean_ctor_get(v___x_4774_, 0);
lean_inc_ref(v_env_4775_);
lean_dec(v___x_4774_);
v___x_4776_ = lean_st_ref_get(v___y_4773_);
if (v_forceExpose_4449_ == 0)
{
lean_object* v_env_4777_; lean_object* v___x_4778_; uint8_t v_isModule_4779_; 
v_env_4777_ = lean_ctor_get(v___x_4776_, 0);
lean_inc_ref(v_env_4777_);
lean_dec(v___x_4776_);
v___x_4778_ = l_Lean_Environment_header(v_env_4775_);
lean_dec_ref(v_env_4775_);
v_isModule_4779_ = lean_ctor_get_uint8(v___x_4778_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_4778_);
if (v_isModule_4779_ == 0)
{
lean_dec_ref(v_env_4777_);
v___y_4737_ = v_defn_4771_;
v_exportedInfo_x3f_4738_ = v___x_4656_;
v___y_4739_ = v___y_4772_;
v___y_4740_ = v___y_4773_;
goto v___jp_4736_;
}
else
{
uint8_t v_isExporting_4780_; 
v_isExporting_4780_ = lean_ctor_get_uint8(v_env_4777_, sizeof(void*)*13);
lean_dec_ref(v_env_4777_);
if (v_isExporting_4780_ == 0)
{
lean_object* v_toCold_4781_; lean_object* v_options_4782_; uint8_t v_hasTrace_4783_; 
v_toCold_4781_ = lean_ctor_get(v___y_4772_, 0);
v_options_4782_ = lean_ctor_get(v_toCold_4781_, 2);
v_hasTrace_4783_ = lean_ctor_get_uint8(v_options_4782_, sizeof(void*)*1);
if (v_hasTrace_4783_ == 0)
{
v___y_4764_ = v_isModule_4779_;
v___y_4765_ = v_defn_4771_;
v___y_4766_ = v___y_4772_;
v___y_4767_ = v___y_4773_;
goto v___jp_4763_;
}
else
{
lean_object* v_inheritedTraceOptions_4784_; lean_object* v___x_4785_; uint8_t v___x_4786_; 
v_inheritedTraceOptions_4784_ = lean_ctor_get(v_toCold_4781_, 11);
v___x_4785_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0, &l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0);
v___x_4786_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4784_, v_options_4782_, v___x_4785_);
if (v___x_4786_ == 0)
{
v___y_4764_ = v_isModule_4779_;
v___y_4765_ = v_defn_4771_;
v___y_4766_ = v___y_4772_;
v___y_4767_ = v___y_4773_;
goto v___jp_4763_;
}
else
{
lean_object* v_toConstantVal_4787_; uint8_t v_safety_4788_; lean_object* v_name_4789_; lean_object* v___x_4790_; lean_object* v___x_4791_; lean_object* v___x_4792_; lean_object* v___x_4793_; lean_object* v___x_4794_; lean_object* v___x_4795_; 
v_toConstantVal_4787_ = lean_ctor_get(v_defn_4771_, 0);
lean_inc_ref(v_toConstantVal_4787_);
v_safety_4788_ = lean_ctor_get_uint8(v_defn_4771_, sizeof(void*)*4);
v_name_4789_ = lean_ctor_get(v_toConstantVal_4787_, 0);
v___x_4790_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1);
lean_inc(v_name_4789_);
v___x_4791_ = l_Lean_MessageData_ofName(v_name_4789_);
v___x_4792_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4792_, 0, v___x_4790_);
lean_ctor_set(v___x_4792_, 1, v___x_4791_);
v___x_4793_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3);
v___x_4794_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4794_, 0, v___x_4792_);
lean_ctor_set(v___x_4794_, 1, v___x_4793_);
v___x_4795_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4625_, v___x_4794_, v___y_4772_, v___y_4773_);
if (lean_obj_tag(v___x_4795_) == 0)
{
lean_dec_ref_known(v___x_4795_, 1);
v___y_4755_ = v_isModule_4779_;
v___y_4756_ = v_defn_4771_;
v_toConstantVal_4757_ = v_toConstantVal_4787_;
v_safety_4758_ = v_safety_4788_;
v___y_4759_ = v___y_4772_;
v___y_4760_ = v___y_4773_;
goto v___jp_4754_;
}
else
{
lean_dec_ref(v_toConstantVal_4787_);
lean_dec_ref(v_defn_4771_);
lean_dec(v_decl_4448_);
return v___x_4795_;
}
}
}
}
else
{
v___y_4737_ = v_defn_4771_;
v_exportedInfo_x3f_4738_ = v___x_4656_;
v___y_4739_ = v___y_4772_;
v___y_4740_ = v___y_4773_;
goto v___jp_4736_;
}
}
}
else
{
lean_dec(v___x_4776_);
lean_dec_ref(v_env_4775_);
v___y_4737_ = v_defn_4771_;
v_exportedInfo_x3f_4738_ = v___x_4656_;
v___y_4739_ = v___y_4772_;
v___y_4740_ = v___y_4773_;
goto v___jp_4736_;
}
}
}
}
}
else
{
lean_object* v___f_4849_; lean_object* v___x_4850_; lean_object* v___x_4851_; uint8_t v___x_4852_; lean_object* v___y_4854_; lean_object* v___y_4855_; lean_object* v_a_4856_; lean_object* v___y_4869_; lean_object* v___y_4870_; lean_object* v_a_4871_; lean_object* v___y_4874_; lean_object* v___y_4875_; lean_object* v___y_4876_; lean_object* v___y_4887_; lean_object* v___y_4888_; lean_object* v___y_4889_; lean_object* v___y_4890_; lean_object* v___y_4894_; lean_object* v___y_4895_; lean_object* v___y_4896_; lean_object* v___y_4897_; lean_object* v___y_4901_; lean_object* v___y_4902_; lean_object* v_a_4903_; lean_object* v___y_4913_; lean_object* v___y_4914_; lean_object* v_a_4915_; lean_object* v___y_4918_; lean_object* v___y_4919_; lean_object* v___y_4920_; lean_object* v___y_4931_; lean_object* v___y_4932_; lean_object* v___y_4933_; lean_object* v___y_4934_; lean_object* v___y_4938_; lean_object* v___y_4939_; lean_object* v___y_4940_; lean_object* v___y_4941_; 
lean_inc(v_decl_4448_);
v___f_4849_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__3___boxed), 5, 1);
lean_closure_set(v___f_4849_, 0, v_decl_4448_);
v___x_4850_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__4_spec__7_spec__12___closed__0));
v___x_4851_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0, &l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0);
v___x_4852_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4481_, v_options_4480_, v___x_4851_);
if (v___x_4852_ == 0)
{
lean_object* v___x_5128_; uint8_t v___x_5129_; lean_object* v___y_5131_; lean_object* v___y_5132_; lean_object* v___y_5133_; lean_object* v___y_5134_; lean_object* v___y_5135_; lean_object* v___y_5136_; lean_object* v___y_5137_; lean_object* v___y_5138_; lean_object* v___y_5139_; lean_object* v___y_5140_; lean_object* v___y_5141_; lean_object* v___y_5213_; uint8_t v___y_5214_; lean_object* v___y_5215_; lean_object* v___y_5216_; lean_object* v___y_5217_; lean_object* v___y_5218_; lean_object* v___y_5219_; lean_object* v___y_5220_; lean_object* v___y_5242_; lean_object* v___y_5243_; uint8_t v___y_5244_; lean_object* v_exportedInfo_x3f_5245_; lean_object* v___y_5246_; lean_object* v___y_5247_; lean_object* v___y_5257_; lean_object* v___y_5258_; uint8_t v___y_5259_; lean_object* v___y_5260_; lean_object* v___y_5261_; lean_object* v___y_5264_; lean_object* v___y_5265_; uint8_t v___y_5266_; lean_object* v___y_5267_; lean_object* v___y_5268_; 
v___x_5128_ = l_Lean_trace_profiler;
v___x_5129_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v_options_4480_, v___x_5128_);
if (v___x_5129_ == 0)
{
lean_object* v___x_5270_; lean_object* v_env_5271_; lean_object* v_nextMacroScope_5272_; lean_object* v_ngen_5273_; lean_object* v_auxDeclNGen_5274_; lean_object* v_traceState_5275_; lean_object* v_recordedDeps_5276_; lean_object* v_messages_5277_; lean_object* v_infoState_5278_; lean_object* v_snapshotTasks_5279_; lean_object* v___x_5281_; uint8_t v_isShared_5282_; uint8_t v_isSharedCheck_5495_; 
lean_dec_ref(v___f_4849_);
v___x_5270_ = lean_st_ref_take(v_a_4451_);
v_env_5271_ = lean_ctor_get(v___x_5270_, 0);
v_nextMacroScope_5272_ = lean_ctor_get(v___x_5270_, 1);
v_ngen_5273_ = lean_ctor_get(v___x_5270_, 2);
v_auxDeclNGen_5274_ = lean_ctor_get(v___x_5270_, 3);
v_traceState_5275_ = lean_ctor_get(v___x_5270_, 4);
v_recordedDeps_5276_ = lean_ctor_get(v___x_5270_, 6);
v_messages_5277_ = lean_ctor_get(v___x_5270_, 7);
v_infoState_5278_ = lean_ctor_get(v___x_5270_, 8);
v_snapshotTasks_5279_ = lean_ctor_get(v___x_5270_, 9);
v_isSharedCheck_5495_ = !lean_is_exclusive(v___x_5270_);
if (v_isSharedCheck_5495_ == 0)
{
lean_object* v_unused_5496_; 
v_unused_5496_ = lean_ctor_get(v___x_5270_, 5);
lean_dec(v_unused_5496_);
v___x_5281_ = v___x_5270_;
v_isShared_5282_ = v_isSharedCheck_5495_;
goto v_resetjp_5280_;
}
else
{
lean_inc(v_snapshotTasks_5279_);
lean_inc(v_infoState_5278_);
lean_inc(v_messages_5277_);
lean_inc(v_recordedDeps_5276_);
lean_inc(v_traceState_5275_);
lean_inc(v_auxDeclNGen_5274_);
lean_inc(v_ngen_5273_);
lean_inc(v_nextMacroScope_5272_);
lean_inc(v_env_5271_);
lean_dec(v___x_5270_);
v___x_5281_ = lean_box(0);
v_isShared_5282_ = v_isSharedCheck_5495_;
goto v_resetjp_5280_;
}
v_resetjp_5280_:
{
lean_object* v___x_5283_; lean_object* v___x_5284_; lean_object* v___x_5285_; lean_object* v___x_5287_; 
lean_inc(v_decl_4448_);
v___x_5283_ = l_Lean_Declaration_getNames(v_decl_4448_);
v___x_5284_ = l_List_foldl___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__1(v_env_5271_, v___x_5283_);
v___x_5285_ = lean_obj_once(&l_Lean_snapshotEnvLinterOptions___closed__2, &l_Lean_snapshotEnvLinterOptions___closed__2_once, _init_l_Lean_snapshotEnvLinterOptions___closed__2);
if (v_isShared_5282_ == 0)
{
lean_ctor_set(v___x_5281_, 5, v___x_5285_);
lean_ctor_set(v___x_5281_, 0, v___x_5284_);
v___x_5287_ = v___x_5281_;
goto v_reusejp_5286_;
}
else
{
lean_object* v_reuseFailAlloc_5494_; 
v_reuseFailAlloc_5494_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_5494_, 0, v___x_5284_);
lean_ctor_set(v_reuseFailAlloc_5494_, 1, v_nextMacroScope_5272_);
lean_ctor_set(v_reuseFailAlloc_5494_, 2, v_ngen_5273_);
lean_ctor_set(v_reuseFailAlloc_5494_, 3, v_auxDeclNGen_5274_);
lean_ctor_set(v_reuseFailAlloc_5494_, 4, v_traceState_5275_);
lean_ctor_set(v_reuseFailAlloc_5494_, 5, v___x_5285_);
lean_ctor_set(v_reuseFailAlloc_5494_, 6, v_recordedDeps_5276_);
lean_ctor_set(v_reuseFailAlloc_5494_, 7, v_messages_5277_);
lean_ctor_set(v_reuseFailAlloc_5494_, 8, v_infoState_5278_);
lean_ctor_set(v_reuseFailAlloc_5494_, 9, v_snapshotTasks_5279_);
v___x_5287_ = v_reuseFailAlloc_5494_;
goto v_reusejp_5286_;
}
v_reusejp_5286_:
{
lean_object* v___x_5288_; lean_object* v___x_5289_; lean_object* v___y_5291_; lean_object* v___y_5292_; uint8_t v___y_5293_; lean_object* v___y_5294_; lean_object* v___y_5295_; lean_object* v___y_5296_; lean_object* v_fst_5352_; lean_object* v_fst_5353_; uint8_t v_snd_5354_; lean_object* v_exportedInfo_x3f_5355_; lean_object* v___y_5356_; lean_object* v___y_5357_; lean_object* v___y_5367_; lean_object* v_exportedInfo_x3f_5368_; lean_object* v___y_5369_; lean_object* v___y_5370_; lean_object* v___y_5376_; lean_object* v___y_5377_; lean_object* v___y_5378_; lean_object* v___y_5379_; uint8_t v___y_5380_; lean_object* v___y_5385_; lean_object* v_toConstantVal_5386_; uint8_t v_safety_5387_; uint8_t v___y_5388_; lean_object* v___y_5389_; lean_object* v___y_5390_; lean_object* v___y_5394_; uint8_t v___y_5395_; lean_object* v___y_5396_; lean_object* v___y_5397_; lean_object* v_defn_5401_; lean_object* v___y_5402_; lean_object* v___y_5403_; 
v___x_5288_ = lean_st_ref_put(v_a_4451_, v___x_5287_);
v___x_5289_ = lean_box(0);
switch(lean_obj_tag(v_decl_4448_))
{
case 2:
{
lean_object* v_val_5425_; lean_object* v_exportedInfo_x3f_5427_; lean_object* v___y_5428_; lean_object* v___y_5429_; lean_object* v___y_5435_; lean_object* v___y_5436_; lean_object* v___x_5441_; 
v_val_5425_ = lean_ctor_get(v_decl_4448_, 0);
v___x_5441_ = lean_st_ref_get(v_a_4451_);
if (v_forceExpose_4449_ == 0)
{
lean_object* v_env_5442_; lean_object* v___x_5443_; uint8_t v_isModule_5444_; 
v_env_5442_ = lean_ctor_get(v___x_5441_, 0);
lean_inc_ref(v_env_5442_);
lean_dec(v___x_5441_);
v___x_5443_ = l_Lean_Environment_header(v_env_5442_);
lean_dec_ref(v_env_5442_);
v_isModule_5444_ = lean_ctor_get_uint8(v___x_5443_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_5443_);
if (v_isModule_5444_ == 0)
{
v_exportedInfo_x3f_5427_ = v___x_5289_;
v___y_5428_ = v_a_4450_;
v___y_5429_ = v_a_4451_;
goto v___jp_5426_;
}
else
{
if (v___x_4852_ == 0)
{
v___y_5435_ = v_a_4450_;
v___y_5436_ = v_a_4451_;
goto v___jp_5434_;
}
else
{
lean_object* v_toConstantVal_5445_; lean_object* v_name_5446_; lean_object* v___x_5447_; lean_object* v___x_5448_; lean_object* v___x_5449_; lean_object* v___x_5450_; lean_object* v___x_5451_; lean_object* v___x_5452_; 
v_toConstantVal_5445_ = lean_ctor_get(v_val_5425_, 0);
v_name_5446_ = lean_ctor_get(v_toConstantVal_5445_, 0);
v___x_5447_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__2, &l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__2_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__2);
lean_inc(v_name_5446_);
v___x_5448_ = l_Lean_MessageData_ofName(v_name_5446_);
v___x_5449_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5449_, 0, v___x_5447_);
lean_ctor_set(v___x_5449_, 1, v___x_5448_);
v___x_5450_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3);
v___x_5451_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5451_, 0, v___x_5449_);
lean_ctor_set(v___x_5451_, 1, v___x_5450_);
v___x_5452_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4625_, v___x_5451_, v_a_4450_, v_a_4451_);
if (lean_obj_tag(v___x_5452_) == 0)
{
lean_dec_ref_known(v___x_5452_, 1);
v___y_5435_ = v_a_4450_;
v___y_5436_ = v_a_4451_;
goto v___jp_5434_;
}
else
{
lean_dec_ref_known(v_decl_4448_, 1);
return v___x_5452_;
}
}
}
}
else
{
lean_dec(v___x_5441_);
v_exportedInfo_x3f_5427_ = v___x_5289_;
v___y_5428_ = v_a_4450_;
v___y_5429_ = v_a_4451_;
goto v___jp_5426_;
}
v___jp_5426_:
{
lean_object* v_toConstantVal_5430_; lean_object* v_name_5431_; lean_object* v___x_5432_; uint8_t v___x_5433_; 
v_toConstantVal_5430_ = lean_ctor_get(v_val_5425_, 0);
v_name_5431_ = lean_ctor_get(v_toConstantVal_5430_, 0);
lean_inc_ref(v_val_5425_);
v___x_5432_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_5432_, 0, v_val_5425_);
v___x_5433_ = 1;
lean_inc(v_name_5431_);
v_fst_5352_ = v_name_5431_;
v_fst_5353_ = v___x_5432_;
v_snd_5354_ = v___x_5433_;
v_exportedInfo_x3f_5355_ = v_exportedInfo_x3f_5427_;
v___y_5356_ = v___y_5428_;
v___y_5357_ = v___y_5429_;
goto v___jp_5351_;
}
v___jp_5434_:
{
lean_object* v_toConstantVal_5437_; lean_object* v___x_5438_; lean_object* v___x_5439_; lean_object* v___x_5440_; 
v_toConstantVal_5437_ = lean_ctor_get(v_val_5425_, 0);
lean_inc_ref(v_toConstantVal_5437_);
v___x_5438_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5438_, 0, v_toConstantVal_5437_);
lean_ctor_set_uint8(v___x_5438_, sizeof(void*)*1, v___x_5129_);
v___x_5439_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5439_, 0, v___x_5438_);
v___x_5440_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5440_, 0, v___x_5439_);
v_exportedInfo_x3f_5427_ = v___x_5440_;
v___y_5428_ = v___y_5435_;
v___y_5429_ = v___y_5436_;
goto v___jp_5426_;
}
}
case 1:
{
lean_object* v_val_5453_; 
v_val_5453_ = lean_ctor_get(v_decl_4448_, 0);
lean_inc_ref(v_val_5453_);
v_defn_5401_ = v_val_5453_;
v___y_5402_ = v_a_4450_;
v___y_5403_ = v_a_4451_;
goto v___jp_5400_;
}
case 5:
{
lean_object* v_defns_5454_; 
v_defns_5454_ = lean_ctor_get(v_decl_4448_, 0);
if (lean_obj_tag(v_defns_5454_) == 1)
{
lean_object* v_tail_5455_; 
v_tail_5455_ = lean_ctor_get(v_defns_5454_, 1);
if (lean_obj_tag(v_tail_5455_) == 0)
{
lean_object* v_head_5456_; 
v_head_5456_ = lean_ctor_get(v_defns_5454_, 0);
lean_inc(v_head_5456_);
v_defn_5401_ = v_head_5456_;
v___y_5402_ = v_a_4450_;
v___y_5403_ = v_a_4451_;
goto v___jp_5400_;
}
else
{
v___y_4627_ = v_a_4450_;
v_options_4628_ = v_options_4480_;
v_inheritedTraceOptions_4629_ = v_inheritedTraceOptions_4481_;
v___y_4630_ = v_a_4451_;
goto v___jp_4626_;
}
}
else
{
v___y_4627_ = v_a_4450_;
v_options_4628_ = v_options_4480_;
v_inheritedTraceOptions_4629_ = v_inheritedTraceOptions_4481_;
v___y_4630_ = v_a_4451_;
goto v___jp_4626_;
}
}
case 3:
{
lean_object* v_val_5457_; lean_object* v_exportedInfo_x3f_5459_; lean_object* v___y_5460_; lean_object* v___y_5461_; lean_object* v___y_5467_; lean_object* v___y_5468_; lean_object* v___x_5474_; lean_object* v_env_5475_; lean_object* v___x_5476_; 
v_val_5457_ = lean_ctor_get(v_decl_4448_, 0);
v___x_5474_ = lean_st_ref_get(v_a_4451_);
v_env_5475_ = lean_ctor_get(v___x_5474_, 0);
lean_inc_ref(v_env_5475_);
lean_dec(v___x_5474_);
v___x_5476_ = lean_st_ref_get(v_a_4451_);
if (v_forceExpose_4449_ == 0)
{
lean_object* v_env_5477_; lean_object* v___x_5478_; uint8_t v_isModule_5479_; 
v_env_5477_ = lean_ctor_get(v___x_5476_, 0);
lean_inc_ref(v_env_5477_);
lean_dec(v___x_5476_);
v___x_5478_ = l_Lean_Environment_header(v_env_5475_);
lean_dec_ref(v_env_5475_);
v_isModule_5479_ = lean_ctor_get_uint8(v___x_5478_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_5478_);
if (v_isModule_5479_ == 0)
{
lean_dec_ref(v_env_5477_);
v_exportedInfo_x3f_5459_ = v___x_5289_;
v___y_5460_ = v_a_4450_;
v___y_5461_ = v_a_4451_;
goto v___jp_5458_;
}
else
{
uint8_t v_isExporting_5480_; 
v_isExporting_5480_ = lean_ctor_get_uint8(v_env_5477_, sizeof(void*)*13);
lean_dec_ref(v_env_5477_);
if (v_isExporting_5480_ == 0)
{
if (v___x_4852_ == 0)
{
v___y_5467_ = v_a_4450_;
v___y_5468_ = v_a_4451_;
goto v___jp_5466_;
}
else
{
lean_object* v_toConstantVal_5481_; lean_object* v_name_5482_; lean_object* v___x_5483_; lean_object* v___x_5484_; lean_object* v___x_5485_; lean_object* v___x_5486_; lean_object* v___x_5487_; lean_object* v___x_5488_; 
v_toConstantVal_5481_ = lean_ctor_get(v_val_5457_, 0);
v_name_5482_ = lean_ctor_get(v_toConstantVal_5481_, 0);
v___x_5483_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__4, &l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__4_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__4);
lean_inc(v_name_5482_);
v___x_5484_ = l_Lean_MessageData_ofName(v_name_5482_);
v___x_5485_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5485_, 0, v___x_5483_);
lean_ctor_set(v___x_5485_, 1, v___x_5484_);
v___x_5486_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3);
v___x_5487_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5487_, 0, v___x_5485_);
lean_ctor_set(v___x_5487_, 1, v___x_5486_);
v___x_5488_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4625_, v___x_5487_, v_a_4450_, v_a_4451_);
if (lean_obj_tag(v___x_5488_) == 0)
{
lean_dec_ref_known(v___x_5488_, 1);
v___y_5467_ = v_a_4450_;
v___y_5468_ = v_a_4451_;
goto v___jp_5466_;
}
else
{
lean_dec_ref_known(v_decl_4448_, 1);
return v___x_5488_;
}
}
}
else
{
v_exportedInfo_x3f_5459_ = v___x_5289_;
v___y_5460_ = v_a_4450_;
v___y_5461_ = v_a_4451_;
goto v___jp_5458_;
}
}
}
else
{
lean_dec(v___x_5476_);
lean_dec_ref(v_env_5475_);
v_exportedInfo_x3f_5459_ = v___x_5289_;
v___y_5460_ = v_a_4450_;
v___y_5461_ = v_a_4451_;
goto v___jp_5458_;
}
v___jp_5458_:
{
lean_object* v_toConstantVal_5462_; lean_object* v_name_5463_; lean_object* v___x_5464_; uint8_t v___x_5465_; 
v_toConstantVal_5462_ = lean_ctor_get(v_val_5457_, 0);
v_name_5463_ = lean_ctor_get(v_toConstantVal_5462_, 0);
lean_inc_ref(v_val_5457_);
v___x_5464_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_5464_, 0, v_val_5457_);
v___x_5465_ = 3;
lean_inc(v_name_5463_);
v_fst_5352_ = v_name_5463_;
v_fst_5353_ = v___x_5464_;
v_snd_5354_ = v___x_5465_;
v_exportedInfo_x3f_5355_ = v_exportedInfo_x3f_5459_;
v___y_5356_ = v___y_5460_;
v___y_5357_ = v___y_5461_;
goto v___jp_5351_;
}
v___jp_5466_:
{
lean_object* v_toConstantVal_5469_; uint8_t v_isUnsafe_5470_; lean_object* v___x_5471_; lean_object* v___x_5472_; lean_object* v___x_5473_; 
v_toConstantVal_5469_ = lean_ctor_get(v_val_5457_, 0);
v_isUnsafe_5470_ = lean_ctor_get_uint8(v_val_5457_, sizeof(void*)*3);
lean_inc_ref(v_toConstantVal_5469_);
v___x_5471_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5471_, 0, v_toConstantVal_5469_);
lean_ctor_set_uint8(v___x_5471_, sizeof(void*)*1, v_isUnsafe_5470_);
v___x_5472_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5472_, 0, v___x_5471_);
v___x_5473_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5473_, 0, v___x_5472_);
v_exportedInfo_x3f_5459_ = v___x_5473_;
v___y_5460_ = v___y_5467_;
v___y_5461_ = v___y_5468_;
goto v___jp_5458_;
}
}
case 0:
{
lean_object* v_val_5489_; lean_object* v_toConstantVal_5490_; lean_object* v_name_5491_; lean_object* v___x_5492_; uint8_t v___x_5493_; 
v_val_5489_ = lean_ctor_get(v_decl_4448_, 0);
v_toConstantVal_5490_ = lean_ctor_get(v_val_5489_, 0);
v_name_5491_ = lean_ctor_get(v_toConstantVal_5490_, 0);
lean_inc_ref(v_val_5489_);
v___x_5492_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5492_, 0, v_val_5489_);
v___x_5493_ = 2;
lean_inc(v_name_5491_);
v_fst_5352_ = v_name_5491_;
v_fst_5353_ = v___x_5492_;
v_snd_5354_ = v___x_5493_;
v_exportedInfo_x3f_5355_ = v___x_5289_;
v___y_5356_ = v_a_4450_;
v___y_5357_ = v_a_4451_;
goto v___jp_5351_;
}
default: 
{
v___y_4627_ = v_a_4450_;
v_options_4628_ = v_options_4480_;
v_inheritedTraceOptions_4629_ = v_inheritedTraceOptions_4481_;
v___y_4630_ = v_a_4451_;
goto v___jp_4626_;
}
}
v___jp_5290_:
{
lean_object* v___x_5297_; uint8_t v___x_5298_; 
lean_inc(v_decl_4448_);
v___x_5297_ = l_Lean_Declaration_getTopLevelNames(v_decl_4448_);
v___x_5298_ = l_List_all___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__2(v___x_5297_);
lean_dec(v___x_5297_);
if (v___x_5298_ == 0)
{
if (lean_obj_tag(v___y_5294_) == 0)
{
lean_object* v_toCold_5299_; lean_object* v_options_5300_; uint8_t v_hasTrace_5301_; 
v_toCold_5299_ = lean_ctor_get(v___y_5295_, 0);
v_options_5300_ = lean_ctor_get(v_toCold_5299_, 2);
v_hasTrace_5301_ = lean_ctor_get_uint8(v_options_5300_, sizeof(void*)*1);
if (v_hasTrace_5301_ == 0)
{
v___y_5264_ = v___y_5291_;
v___y_5265_ = v___y_5292_;
v___y_5266_ = v___y_5293_;
v___y_5267_ = v___y_5295_;
v___y_5268_ = v___y_5296_;
goto v___jp_5263_;
}
else
{
lean_object* v_inheritedTraceOptions_5302_; uint8_t v___x_5303_; 
v_inheritedTraceOptions_5302_ = lean_ctor_get(v_toCold_5299_, 11);
v___x_5303_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_5302_, v_options_5300_, v___x_4851_);
if (v___x_5303_ == 0)
{
v___y_5264_ = v___y_5291_;
v___y_5265_ = v___y_5292_;
v___y_5266_ = v___y_5293_;
v___y_5267_ = v___y_5295_;
v___y_5268_ = v___y_5296_;
goto v___jp_5263_;
}
else
{
lean_object* v___x_5304_; lean_object* v___x_5305_; 
v___x_5304_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3);
v___x_5305_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4625_, v___x_5304_, v___y_5295_, v___y_5296_);
if (lean_obj_tag(v___x_5305_) == 0)
{
lean_dec_ref_known(v___x_5305_, 1);
v___y_5264_ = v___y_5291_;
v___y_5265_ = v___y_5292_;
v___y_5266_ = v___y_5293_;
v___y_5267_ = v___y_5295_;
v___y_5268_ = v___y_5296_;
goto v___jp_5263_;
}
else
{
lean_dec_ref(v___y_5292_);
lean_dec(v___y_5291_);
lean_dec(v_decl_4448_);
return v___x_5305_;
}
}
}
}
else
{
lean_object* v___x_5306_; lean_object* v_env_5307_; lean_object* v___x_5308_; lean_object* v___x_5309_; uint8_t v___x_5310_; lean_object* v___x_5311_; 
v___x_5306_ = lean_st_ref_get(v___y_5296_);
v_env_5307_ = lean_ctor_get(v___x_5306_, 0);
lean_inc_ref(v_env_5307_);
lean_dec(v___x_5306_);
v___x_5308_ = l___private_Lean_OriginalConstKind_0__Lean_privateConstKindsExt;
v___x_5309_ = lean_box(1);
v___x_5310_ = 0;
lean_inc(v___y_5291_);
v___x_5311_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v___x_5308_, v_env_5307_, v___y_5291_, v___x_5309_, v___x_5310_);
if (lean_obj_tag(v___x_5311_) == 0)
{
lean_object* v___x_5312_; lean_object* v_env_5313_; lean_object* v_nextMacroScope_5314_; lean_object* v_ngen_5315_; lean_object* v_auxDeclNGen_5316_; lean_object* v_traceState_5317_; lean_object* v_recordedDeps_5318_; lean_object* v_messages_5319_; lean_object* v_infoState_5320_; lean_object* v_snapshotTasks_5321_; lean_object* v___x_5323_; uint8_t v_isShared_5324_; uint8_t v_isSharedCheck_5331_; 
v___x_5312_ = lean_st_ref_take(v___y_5296_);
v_env_5313_ = lean_ctor_get(v___x_5312_, 0);
v_nextMacroScope_5314_ = lean_ctor_get(v___x_5312_, 1);
v_ngen_5315_ = lean_ctor_get(v___x_5312_, 2);
v_auxDeclNGen_5316_ = lean_ctor_get(v___x_5312_, 3);
v_traceState_5317_ = lean_ctor_get(v___x_5312_, 4);
v_recordedDeps_5318_ = lean_ctor_get(v___x_5312_, 6);
v_messages_5319_ = lean_ctor_get(v___x_5312_, 7);
v_infoState_5320_ = lean_ctor_get(v___x_5312_, 8);
v_snapshotTasks_5321_ = lean_ctor_get(v___x_5312_, 9);
v_isSharedCheck_5331_ = !lean_is_exclusive(v___x_5312_);
if (v_isSharedCheck_5331_ == 0)
{
lean_object* v_unused_5332_; 
v_unused_5332_ = lean_ctor_get(v___x_5312_, 5);
lean_dec(v_unused_5332_);
v___x_5323_ = v___x_5312_;
v_isShared_5324_ = v_isSharedCheck_5331_;
goto v_resetjp_5322_;
}
else
{
lean_inc(v_snapshotTasks_5321_);
lean_inc(v_infoState_5320_);
lean_inc(v_messages_5319_);
lean_inc(v_recordedDeps_5318_);
lean_inc(v_traceState_5317_);
lean_inc(v_auxDeclNGen_5316_);
lean_inc(v_ngen_5315_);
lean_inc(v_nextMacroScope_5314_);
lean_inc(v_env_5313_);
lean_dec(v___x_5312_);
v___x_5323_ = lean_box(0);
v_isShared_5324_ = v_isSharedCheck_5331_;
goto v_resetjp_5322_;
}
v_resetjp_5322_:
{
lean_object* v___x_5325_; lean_object* v___x_5326_; lean_object* v___x_5328_; 
v___x_5325_ = lean_box(v___y_5293_);
lean_inc(v___y_5291_);
v___x_5326_ = l_Lean_MapDeclarationExtension_insert___redArg(v___x_5308_, v_env_5313_, v___y_5291_, v___x_5325_, v___x_5298_);
if (v_isShared_5324_ == 0)
{
lean_ctor_set(v___x_5323_, 5, v___x_5285_);
lean_ctor_set(v___x_5323_, 0, v___x_5326_);
v___x_5328_ = v___x_5323_;
goto v_reusejp_5327_;
}
else
{
lean_object* v_reuseFailAlloc_5330_; 
v_reuseFailAlloc_5330_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_5330_, 0, v___x_5326_);
lean_ctor_set(v_reuseFailAlloc_5330_, 1, v_nextMacroScope_5314_);
lean_ctor_set(v_reuseFailAlloc_5330_, 2, v_ngen_5315_);
lean_ctor_set(v_reuseFailAlloc_5330_, 3, v_auxDeclNGen_5316_);
lean_ctor_set(v_reuseFailAlloc_5330_, 4, v_traceState_5317_);
lean_ctor_set(v_reuseFailAlloc_5330_, 5, v___x_5285_);
lean_ctor_set(v_reuseFailAlloc_5330_, 6, v_recordedDeps_5318_);
lean_ctor_set(v_reuseFailAlloc_5330_, 7, v_messages_5319_);
lean_ctor_set(v_reuseFailAlloc_5330_, 8, v_infoState_5320_);
lean_ctor_set(v_reuseFailAlloc_5330_, 9, v_snapshotTasks_5321_);
v___x_5328_ = v_reuseFailAlloc_5330_;
goto v_reusejp_5327_;
}
v_reusejp_5327_:
{
lean_object* v___x_5329_; 
v___x_5329_ = lean_st_ref_put(v___y_5296_, v___x_5328_);
v___y_5242_ = v___y_5291_;
v___y_5243_ = v___y_5292_;
v___y_5244_ = v___y_5293_;
v_exportedInfo_x3f_5245_ = v___y_5294_;
v___y_5246_ = v___y_5295_;
v___y_5247_ = v___y_5296_;
goto v___jp_5241_;
}
}
}
else
{
lean_dec_ref_known(v___x_5311_, 1);
v___y_5242_ = v___y_5291_;
v___y_5243_ = v___y_5292_;
v___y_5244_ = v___y_5293_;
v_exportedInfo_x3f_5245_ = v___y_5294_;
v___y_5246_ = v___y_5295_;
v___y_5247_ = v___y_5296_;
goto v___jp_5241_;
}
}
}
else
{
lean_object* v___x_5333_; lean_object* v___x_5334_; lean_object* v_a_5335_; uint8_t v___x_5336_; 
lean_dec(v___y_5294_);
v___x_5333_ = l_Lean_ResolveName_backward_privateInPublic;
v___x_5334_ = l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3___redArg(v___x_5333_, v___y_5295_);
v_a_5335_ = lean_ctor_get(v___x_5334_, 0);
lean_inc(v_a_5335_);
lean_dec_ref(v___x_5334_);
v___x_5336_ = lean_unbox(v_a_5335_);
lean_dec(v_a_5335_);
if (v___x_5336_ == 0)
{
lean_object* v_toCold_5337_; lean_object* v_options_5338_; uint8_t v_hasTrace_5339_; 
v_toCold_5337_ = lean_ctor_get(v___y_5295_, 0);
v_options_5338_ = lean_ctor_get(v_toCold_5337_, 2);
v_hasTrace_5339_ = lean_ctor_get_uint8(v_options_5338_, sizeof(void*)*1);
if (v_hasTrace_5339_ == 0)
{
v___y_5242_ = v___y_5291_;
v___y_5243_ = v___y_5292_;
v___y_5244_ = v___y_5293_;
v_exportedInfo_x3f_5245_ = v___x_5289_;
v___y_5246_ = v___y_5295_;
v___y_5247_ = v___y_5296_;
goto v___jp_5241_;
}
else
{
lean_object* v_inheritedTraceOptions_5340_; uint8_t v___x_5341_; 
v_inheritedTraceOptions_5340_ = lean_ctor_get(v_toCold_5337_, 11);
v___x_5341_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_5340_, v_options_5338_, v___x_4851_);
if (v___x_5341_ == 0)
{
v___y_5242_ = v___y_5291_;
v___y_5243_ = v___y_5292_;
v___y_5244_ = v___y_5293_;
v_exportedInfo_x3f_5245_ = v___x_5289_;
v___y_5246_ = v___y_5295_;
v___y_5247_ = v___y_5296_;
goto v___jp_5241_;
}
else
{
lean_object* v___x_5342_; lean_object* v___x_5343_; 
v___x_5342_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5);
v___x_5343_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4625_, v___x_5342_, v___y_5295_, v___y_5296_);
if (lean_obj_tag(v___x_5343_) == 0)
{
lean_dec_ref_known(v___x_5343_, 1);
v___y_5242_ = v___y_5291_;
v___y_5243_ = v___y_5292_;
v___y_5244_ = v___y_5293_;
v_exportedInfo_x3f_5245_ = v___x_5289_;
v___y_5246_ = v___y_5295_;
v___y_5247_ = v___y_5296_;
goto v___jp_5241_;
}
else
{
lean_dec_ref(v___y_5292_);
lean_dec(v___y_5291_);
lean_dec(v_decl_4448_);
return v___x_5343_;
}
}
}
}
else
{
lean_object* v_toCold_5344_; lean_object* v_options_5345_; uint8_t v_hasTrace_5346_; 
v_toCold_5344_ = lean_ctor_get(v___y_5295_, 0);
v_options_5345_ = lean_ctor_get(v_toCold_5344_, 2);
v_hasTrace_5346_ = lean_ctor_get_uint8(v_options_5345_, sizeof(void*)*1);
if (v_hasTrace_5346_ == 0)
{
v___y_5257_ = v___y_5291_;
v___y_5258_ = v___y_5292_;
v___y_5259_ = v___y_5293_;
v___y_5260_ = v___y_5295_;
v___y_5261_ = v___y_5296_;
goto v___jp_5256_;
}
else
{
lean_object* v_inheritedTraceOptions_5347_; uint8_t v___x_5348_; 
v_inheritedTraceOptions_5347_ = lean_ctor_get(v_toCold_5344_, 11);
v___x_5348_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_5347_, v_options_5345_, v___x_4851_);
if (v___x_5348_ == 0)
{
v___y_5257_ = v___y_5291_;
v___y_5258_ = v___y_5292_;
v___y_5259_ = v___y_5293_;
v___y_5260_ = v___y_5295_;
v___y_5261_ = v___y_5296_;
goto v___jp_5256_;
}
else
{
lean_object* v___x_5349_; lean_object* v___x_5350_; 
v___x_5349_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7);
v___x_5350_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4625_, v___x_5349_, v___y_5295_, v___y_5296_);
if (lean_obj_tag(v___x_5350_) == 0)
{
lean_dec_ref_known(v___x_5350_, 1);
v___y_5257_ = v___y_5291_;
v___y_5258_ = v___y_5292_;
v___y_5259_ = v___y_5293_;
v___y_5260_ = v___y_5295_;
v___y_5261_ = v___y_5296_;
goto v___jp_5256_;
}
else
{
lean_dec_ref(v___y_5292_);
lean_dec(v___y_5291_);
lean_dec(v_decl_4448_);
return v___x_5350_;
}
}
}
}
}
}
v___jp_5351_:
{
lean_object* v___x_5358_; lean_object* v_env_5359_; uint8_t v___x_5360_; 
v___x_5358_ = lean_st_ref_get(v___y_5357_);
v_env_5359_ = lean_ctor_get(v___x_5358_, 0);
lean_inc_ref(v_env_5359_);
lean_dec(v___x_5358_);
v___x_5360_ = l_Lean_Environment_containsOnBranch(v_env_5359_, v_fst_5352_);
lean_dec_ref(v_env_5359_);
if (v___x_5360_ == 0)
{
v___y_5291_ = v_fst_5352_;
v___y_5292_ = v_fst_5353_;
v___y_5293_ = v_snd_5354_;
v___y_5294_ = v_exportedInfo_x3f_5355_;
v___y_5295_ = v___y_5356_;
v___y_5296_ = v___y_5357_;
goto v___jp_5290_;
}
else
{
lean_object* v___x_5361_; lean_object* v_env_5362_; lean_object* v___x_5363_; lean_object* v___x_5364_; lean_object* v___x_5365_; 
lean_dec(v_exportedInfo_x3f_5355_);
lean_dec_ref(v_fst_5353_);
lean_dec(v_decl_4448_);
v___x_5361_ = lean_st_ref_get(v___y_5357_);
v_env_5362_ = lean_ctor_get(v___x_5361_, 0);
lean_inc_ref(v_env_5362_);
lean_dec(v___x_5361_);
v___x_5363_ = lean_elab_environment_to_kernel_env(v_env_5362_);
lean_dec_ref(v_env_5362_);
v___x_5364_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5364_, 0, v___x_5363_);
lean_ctor_set(v___x_5364_, 1, v_fst_5352_);
v___x_5365_ = l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0___redArg(v___x_5364_, v___y_5356_, v___y_5357_);
return v___x_5365_;
}
}
v___jp_5366_:
{
lean_object* v_toConstantVal_5371_; lean_object* v_name_5372_; lean_object* v___x_5373_; uint8_t v___x_5374_; 
v_toConstantVal_5371_ = lean_ctor_get(v___y_5367_, 0);
v_name_5372_ = lean_ctor_get(v_toConstantVal_5371_, 0);
lean_inc(v_name_5372_);
v___x_5373_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5373_, 0, v___y_5367_);
v___x_5374_ = 0;
v_fst_5352_ = v_name_5372_;
v_fst_5353_ = v___x_5373_;
v_snd_5354_ = v___x_5374_;
v_exportedInfo_x3f_5355_ = v_exportedInfo_x3f_5368_;
v___y_5356_ = v___y_5369_;
v___y_5357_ = v___y_5370_;
goto v___jp_5351_;
}
v___jp_5375_:
{
lean_object* v___x_5381_; lean_object* v___x_5382_; lean_object* v___x_5383_; 
v___x_5381_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5381_, 0, v___y_5379_);
lean_ctor_set_uint8(v___x_5381_, sizeof(void*)*1, v___y_5380_);
v___x_5382_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5382_, 0, v___x_5381_);
v___x_5383_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5383_, 0, v___x_5382_);
v___y_5367_ = v___y_5377_;
v_exportedInfo_x3f_5368_ = v___x_5383_;
v___y_5369_ = v___y_5378_;
v___y_5370_ = v___y_5376_;
goto v___jp_5366_;
}
v___jp_5384_:
{
uint8_t v___x_5391_; uint8_t v___x_5392_; 
v___x_5391_ = 1;
v___x_5392_ = l_Lean_instBEqDefinitionSafety_beq(v_safety_5387_, v___x_5391_);
if (v___x_5392_ == 0)
{
v___y_5376_ = v___y_5390_;
v___y_5377_ = v___y_5385_;
v___y_5378_ = v___y_5389_;
v___y_5379_ = v_toConstantVal_5386_;
v___y_5380_ = v___y_5388_;
goto v___jp_5375_;
}
else
{
v___y_5376_ = v___y_5390_;
v___y_5377_ = v___y_5385_;
v___y_5378_ = v___y_5389_;
v___y_5379_ = v_toConstantVal_5386_;
v___y_5380_ = v___x_5129_;
goto v___jp_5375_;
}
}
v___jp_5393_:
{
lean_object* v_toConstantVal_5398_; uint8_t v_safety_5399_; 
v_toConstantVal_5398_ = lean_ctor_get(v___y_5394_, 0);
lean_inc_ref(v_toConstantVal_5398_);
v_safety_5399_ = lean_ctor_get_uint8(v___y_5394_, sizeof(void*)*4);
v___y_5385_ = v___y_5394_;
v_toConstantVal_5386_ = v_toConstantVal_5398_;
v_safety_5387_ = v_safety_5399_;
v___y_5388_ = v___y_5395_;
v___y_5389_ = v___y_5396_;
v___y_5390_ = v___y_5397_;
goto v___jp_5384_;
}
v___jp_5400_:
{
lean_object* v___x_5404_; lean_object* v_env_5405_; lean_object* v___x_5406_; 
v___x_5404_ = lean_st_ref_get(v___y_5403_);
v_env_5405_ = lean_ctor_get(v___x_5404_, 0);
lean_inc_ref(v_env_5405_);
lean_dec(v___x_5404_);
v___x_5406_ = lean_st_ref_get(v___y_5403_);
if (v_forceExpose_4449_ == 0)
{
lean_object* v_env_5407_; lean_object* v___x_5408_; uint8_t v_isModule_5409_; 
v_env_5407_ = lean_ctor_get(v___x_5406_, 0);
lean_inc_ref(v_env_5407_);
lean_dec(v___x_5406_);
v___x_5408_ = l_Lean_Environment_header(v_env_5405_);
lean_dec_ref(v_env_5405_);
v_isModule_5409_ = lean_ctor_get_uint8(v___x_5408_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_5408_);
if (v_isModule_5409_ == 0)
{
lean_dec_ref(v_env_5407_);
v___y_5367_ = v_defn_5401_;
v_exportedInfo_x3f_5368_ = v___x_5289_;
v___y_5369_ = v___y_5402_;
v___y_5370_ = v___y_5403_;
goto v___jp_5366_;
}
else
{
uint8_t v_isExporting_5410_; 
v_isExporting_5410_ = lean_ctor_get_uint8(v_env_5407_, sizeof(void*)*13);
lean_dec_ref(v_env_5407_);
if (v_isExporting_5410_ == 0)
{
lean_object* v_toCold_5411_; lean_object* v_options_5412_; uint8_t v_hasTrace_5413_; 
v_toCold_5411_ = lean_ctor_get(v___y_5402_, 0);
v_options_5412_ = lean_ctor_get(v_toCold_5411_, 2);
v_hasTrace_5413_ = lean_ctor_get_uint8(v_options_5412_, sizeof(void*)*1);
if (v_hasTrace_5413_ == 0)
{
v___y_5394_ = v_defn_5401_;
v___y_5395_ = v_isModule_5409_;
v___y_5396_ = v___y_5402_;
v___y_5397_ = v___y_5403_;
goto v___jp_5393_;
}
else
{
lean_object* v_inheritedTraceOptions_5414_; uint8_t v___x_5415_; 
v_inheritedTraceOptions_5414_ = lean_ctor_get(v_toCold_5411_, 11);
v___x_5415_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_5414_, v_options_5412_, v___x_4851_);
if (v___x_5415_ == 0)
{
v___y_5394_ = v_defn_5401_;
v___y_5395_ = v_isModule_5409_;
v___y_5396_ = v___y_5402_;
v___y_5397_ = v___y_5403_;
goto v___jp_5393_;
}
else
{
lean_object* v_toConstantVal_5416_; uint8_t v_safety_5417_; lean_object* v_name_5418_; lean_object* v___x_5419_; lean_object* v___x_5420_; lean_object* v___x_5421_; lean_object* v___x_5422_; lean_object* v___x_5423_; lean_object* v___x_5424_; 
v_toConstantVal_5416_ = lean_ctor_get(v_defn_5401_, 0);
lean_inc_ref(v_toConstantVal_5416_);
v_safety_5417_ = lean_ctor_get_uint8(v_defn_5401_, sizeof(void*)*4);
v_name_5418_ = lean_ctor_get(v_toConstantVal_5416_, 0);
v___x_5419_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1);
lean_inc(v_name_5418_);
v___x_5420_ = l_Lean_MessageData_ofName(v_name_5418_);
v___x_5421_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5421_, 0, v___x_5419_);
lean_ctor_set(v___x_5421_, 1, v___x_5420_);
v___x_5422_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3);
v___x_5423_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5423_, 0, v___x_5421_);
lean_ctor_set(v___x_5423_, 1, v___x_5422_);
v___x_5424_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4625_, v___x_5423_, v___y_5402_, v___y_5403_);
if (lean_obj_tag(v___x_5424_) == 0)
{
lean_dec_ref_known(v___x_5424_, 1);
v___y_5385_ = v_defn_5401_;
v_toConstantVal_5386_ = v_toConstantVal_5416_;
v_safety_5387_ = v_safety_5417_;
v___y_5388_ = v_isModule_5409_;
v___y_5389_ = v___y_5402_;
v___y_5390_ = v___y_5403_;
goto v___jp_5384_;
}
else
{
lean_dec_ref(v_toConstantVal_5416_);
lean_dec_ref(v_defn_5401_);
lean_dec(v_decl_4448_);
return v___x_5424_;
}
}
}
}
else
{
v___y_5367_ = v_defn_5401_;
v_exportedInfo_x3f_5368_ = v___x_5289_;
v___y_5369_ = v___y_5402_;
v___y_5370_ = v___y_5403_;
goto v___jp_5366_;
}
}
}
else
{
lean_dec(v___x_5406_);
lean_dec_ref(v_env_5405_);
v___y_5367_ = v_defn_5401_;
v_exportedInfo_x3f_5368_ = v___x_5289_;
v___y_5369_ = v___y_5402_;
v___y_5370_ = v___y_5403_;
goto v___jp_5366_;
}
}
}
}
}
else
{
goto v___jp_4944_;
}
v___jp_5130_:
{
lean_object* v___x_5142_; 
lean_inc_ref(v___y_5133_);
v___x_5142_ = l_Lean_Environment_AddConstAsyncResult_commitConst(v___y_5132_, v___y_5133_, v___y_5140_, v___y_5141_);
if (lean_obj_tag(v___x_5142_) == 0)
{
lean_object* v___x_5143_; lean_object* v___x_5145_; uint8_t v_isShared_5146_; uint8_t v_isSharedCheck_5198_; 
lean_dec_ref_known(v___x_5142_, 1);
lean_dec(v___y_5135_);
lean_inc_ref(v___y_5131_);
v___x_5143_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_5131_, v___y_5134_);
v_isSharedCheck_5198_ = !lean_is_exclusive(v___x_5143_);
if (v_isSharedCheck_5198_ == 0)
{
lean_object* v_unused_5199_; 
v_unused_5199_ = lean_ctor_get(v___x_5143_, 0);
lean_dec(v_unused_5199_);
v___x_5145_ = v___x_5143_;
v_isShared_5146_ = v_isSharedCheck_5198_;
goto v_resetjp_5144_;
}
else
{
lean_dec(v___x_5143_);
v___x_5145_ = lean_box(0);
v_isShared_5146_ = v_isSharedCheck_5198_;
goto v_resetjp_5144_;
}
v_resetjp_5144_:
{
lean_object* v___x_5147_; lean_object* v___x_5148_; uint8_t v___x_5149_; 
v___x_5147_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_5138_);
v___x_5148_ = l_Lean_Elab_async;
v___x_5149_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v___x_5147_, v___x_5148_);
lean_dec_ref(v___x_5147_);
if (v___x_5149_ == 0)
{
lean_object* v___x_5150_; lean_object* v_r_5151_; 
lean_del_object(v___x_5145_);
lean_dec_ref(v___y_5137_);
lean_dec_ref(v___y_5136_);
v___x_5150_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_5133_, v___y_5134_);
lean_dec_ref(v___x_5150_);
v_r_5151_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_4448_, v___y_5138_, v___y_5134_);
if (lean_obj_tag(v_r_5151_) == 0)
{
lean_object* v_a_5152_; lean_object* v___x_5154_; uint8_t v_isShared_5155_; uint8_t v_isSharedCheck_5170_; 
v_a_5152_ = lean_ctor_get(v_r_5151_, 0);
v_isSharedCheck_5170_ = !lean_is_exclusive(v_r_5151_);
if (v_isSharedCheck_5170_ == 0)
{
v___x_5154_ = v_r_5151_;
v_isShared_5155_ = v_isSharedCheck_5170_;
goto v_resetjp_5153_;
}
else
{
lean_inc(v_a_5152_);
lean_dec(v_r_5151_);
v___x_5154_ = lean_box(0);
v_isShared_5155_ = v_isSharedCheck_5170_;
goto v_resetjp_5153_;
}
v_resetjp_5153_:
{
lean_object* v___x_5157_; 
lean_inc(v_a_5152_);
if (v_isShared_5155_ == 0)
{
lean_ctor_set_tag(v___x_5154_, 1);
v___x_5157_ = v___x_5154_;
goto v_reusejp_5156_;
}
else
{
lean_object* v_reuseFailAlloc_5169_; 
v_reuseFailAlloc_5169_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5169_, 0, v_a_5152_);
v___x_5157_ = v_reuseFailAlloc_5169_;
goto v_reusejp_5156_;
}
v_reusejp_5156_:
{
lean_object* v___x_5158_; 
v___x_5158_ = lean_apply_2(v___y_5139_, v___x_5157_, lean_box(0));
if (lean_obj_tag(v___x_5158_) == 0)
{
lean_object* v___x_5159_; lean_object* v___x_5161_; uint8_t v_isShared_5162_; uint8_t v_isSharedCheck_5166_; 
lean_dec_ref_known(v___x_5158_, 1);
v___x_5159_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_5131_, v___y_5134_);
v_isSharedCheck_5166_ = !lean_is_exclusive(v___x_5159_);
if (v_isSharedCheck_5166_ == 0)
{
lean_object* v_unused_5167_; 
v_unused_5167_ = lean_ctor_get(v___x_5159_, 0);
lean_dec(v_unused_5167_);
v___x_5161_ = v___x_5159_;
v_isShared_5162_ = v_isSharedCheck_5166_;
goto v_resetjp_5160_;
}
else
{
lean_dec(v___x_5159_);
v___x_5161_ = lean_box(0);
v_isShared_5162_ = v_isSharedCheck_5166_;
goto v_resetjp_5160_;
}
v_resetjp_5160_:
{
lean_object* v___x_5164_; 
if (v_isShared_5162_ == 0)
{
lean_ctor_set(v___x_5161_, 0, v_a_5152_);
v___x_5164_ = v___x_5161_;
goto v_reusejp_5163_;
}
else
{
lean_object* v_reuseFailAlloc_5165_; 
v_reuseFailAlloc_5165_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5165_, 0, v_a_5152_);
v___x_5164_ = v_reuseFailAlloc_5165_;
goto v_reusejp_5163_;
}
v_reusejp_5163_:
{
return v___x_5164_;
}
}
}
else
{
lean_object* v_a_5168_; 
lean_dec(v_a_5152_);
v_a_5168_ = lean_ctor_get(v___x_5158_, 0);
lean_inc(v_a_5168_);
lean_dec_ref_known(v___x_5158_, 1);
v___y_4454_ = v___y_5131_;
v___y_4455_ = v___y_5134_;
v_a_4456_ = v_a_5168_;
goto v___jp_4453_;
}
}
}
}
else
{
lean_object* v_a_5171_; lean_object* v___x_5172_; lean_object* v___x_5173_; 
v_a_5171_ = lean_ctor_get(v_r_5151_, 0);
lean_inc(v_a_5171_);
lean_dec_ref_known(v_r_5151_, 1);
v___x_5172_ = lean_box(0);
v___x_5173_ = lean_apply_2(v___y_5139_, v___x_5172_, lean_box(0));
if (lean_obj_tag(v___x_5173_) == 0)
{
lean_dec_ref_known(v___x_5173_, 1);
v___y_4454_ = v___y_5131_;
v___y_4455_ = v___y_5134_;
v_a_4456_ = v_a_5171_;
goto v___jp_4453_;
}
else
{
lean_object* v_a_5174_; 
lean_dec(v_a_5171_);
v_a_5174_ = lean_ctor_get(v___x_5173_, 0);
lean_inc(v_a_5174_);
lean_dec_ref_known(v___x_5173_, 1);
v___y_4454_ = v___y_5131_;
v___y_4455_ = v___y_5134_;
v_a_4456_ = v_a_5174_;
goto v___jp_4453_;
}
}
}
else
{
lean_object* v___x_5175_; lean_object* v___x_5177_; 
lean_dec_ref(v___y_5139_);
lean_dec_ref(v___y_5133_);
lean_dec_ref(v___y_5131_);
lean_dec(v_decl_4448_);
v___x_5175_ = l_IO_CancelToken_new();
if (v_isShared_5146_ == 0)
{
lean_ctor_set_tag(v___x_5145_, 1);
lean_ctor_set(v___x_5145_, 0, v___x_5175_);
v___x_5177_ = v___x_5145_;
goto v_reusejp_5176_;
}
else
{
lean_object* v_reuseFailAlloc_5197_; 
v_reuseFailAlloc_5197_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5197_, 0, v___x_5175_);
v___x_5177_ = v_reuseFailAlloc_5197_;
goto v_reusejp_5176_;
}
v_reusejp_5176_:
{
lean_object* v___x_5178_; lean_object* v___x_5179_; lean_object* v___x_5180_; lean_object* v___x_5181_; 
v___x_5178_ = lean_unsigned_to_nat(0u);
v___x_5179_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__1));
v___x_5180_ = l_Lean_Name_toString(v___x_5179_, v_hasTrace_4482_);
lean_inc_ref(v___x_5177_);
v___x_5181_ = l_Lean_Core_wrapAsyncAsSnapshot___redArg(v___y_5137_, v___x_5177_, v___x_5180_, v___y_5138_, v___y_5134_);
if (lean_obj_tag(v___x_5181_) == 0)
{
lean_object* v_a_5182_; lean_object* v_checked_5183_; lean_object* v___x_5184_; lean_object* v___x_5185_; lean_object* v___x_5186_; lean_object* v___x_5187_; lean_object* v___x_5188_; 
v_a_5182_ = lean_ctor_get(v___x_5181_, 0);
lean_inc(v_a_5182_);
lean_dec_ref_known(v___x_5181_, 1);
v_checked_5183_ = lean_ctor_get(v___y_5136_, 2);
lean_inc_ref(v_checked_5183_);
lean_dec_ref(v___y_5136_);
v___x_5184_ = lean_io_map_task(v_a_5182_, v_checked_5183_, v___x_5178_, v___x_5129_);
v___x_5185_ = lean_box(0);
v___x_5186_ = lean_box(2);
v___x_5187_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_5187_, 0, v___x_5185_);
lean_ctor_set(v___x_5187_, 1, v___x_5186_);
lean_ctor_set(v___x_5187_, 2, v___x_5177_);
lean_ctor_set(v___x_5187_, 3, v___x_5184_);
v___x_5188_ = l_Lean_Core_logSnapshotTask___redArg(v___x_5187_, v___y_5134_);
return v___x_5188_;
}
else
{
lean_object* v_a_5189_; lean_object* v___x_5191_; uint8_t v_isShared_5192_; uint8_t v_isSharedCheck_5196_; 
lean_dec_ref(v___x_5177_);
lean_dec_ref(v___y_5136_);
v_a_5189_ = lean_ctor_get(v___x_5181_, 0);
v_isSharedCheck_5196_ = !lean_is_exclusive(v___x_5181_);
if (v_isSharedCheck_5196_ == 0)
{
v___x_5191_ = v___x_5181_;
v_isShared_5192_ = v_isSharedCheck_5196_;
goto v_resetjp_5190_;
}
else
{
lean_inc(v_a_5189_);
lean_dec(v___x_5181_);
v___x_5191_ = lean_box(0);
v_isShared_5192_ = v_isSharedCheck_5196_;
goto v_resetjp_5190_;
}
v_resetjp_5190_:
{
lean_object* v___x_5194_; 
if (v_isShared_5192_ == 0)
{
v___x_5194_ = v___x_5191_;
goto v_reusejp_5193_;
}
else
{
lean_object* v_reuseFailAlloc_5195_; 
v_reuseFailAlloc_5195_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5195_, 0, v_a_5189_);
v___x_5194_ = v_reuseFailAlloc_5195_;
goto v_reusejp_5193_;
}
v_reusejp_5193_:
{
return v___x_5194_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_5200_; lean_object* v___x_5202_; uint8_t v_isShared_5203_; uint8_t v_isSharedCheck_5211_; 
lean_dec_ref(v___y_5139_);
lean_dec_ref(v___y_5137_);
lean_dec_ref(v___y_5136_);
lean_dec_ref(v___y_5133_);
lean_dec_ref(v___y_5131_);
lean_dec(v_decl_4448_);
v_a_5200_ = lean_ctor_get(v___x_5142_, 0);
v_isSharedCheck_5211_ = !lean_is_exclusive(v___x_5142_);
if (v_isSharedCheck_5211_ == 0)
{
v___x_5202_ = v___x_5142_;
v_isShared_5203_ = v_isSharedCheck_5211_;
goto v_resetjp_5201_;
}
else
{
lean_inc(v_a_5200_);
lean_dec(v___x_5142_);
v___x_5202_ = lean_box(0);
v_isShared_5203_ = v_isSharedCheck_5211_;
goto v_resetjp_5201_;
}
v_resetjp_5201_:
{
lean_object* v___x_5204_; lean_object* v___x_5205_; lean_object* v___x_5206_; lean_object* v___x_5207_; lean_object* v___x_5209_; 
v___x_5204_ = lean_io_error_to_string(v_a_5200_);
v___x_5205_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_5205_, 0, v___x_5204_);
v___x_5206_ = l_Lean_MessageData_ofFormat(v___x_5205_);
v___x_5207_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5207_, 0, v___y_5135_);
lean_ctor_set(v___x_5207_, 1, v___x_5206_);
if (v_isShared_5203_ == 0)
{
lean_ctor_set(v___x_5202_, 0, v___x_5207_);
v___x_5209_ = v___x_5202_;
goto v_reusejp_5208_;
}
else
{
lean_object* v_reuseFailAlloc_5210_; 
v_reuseFailAlloc_5210_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5210_, 0, v___x_5207_);
v___x_5209_ = v_reuseFailAlloc_5210_;
goto v_reusejp_5208_;
}
v_reusejp_5208_:
{
return v___x_5209_;
}
}
}
}
v___jp_5212_:
{
lean_object* v_ref_5221_; lean_object* v___x_5222_; 
v_ref_5221_ = lean_ctor_get(v___y_5216_, 2);
lean_inc_ref(v___y_5219_);
v___x_5222_ = l_Lean_Environment_addConstAsync(v___y_5219_, v___y_5218_, v___y_5214_, v___y_5220_, v___x_5129_, v_hasTrace_4482_);
if (lean_obj_tag(v___x_5222_) == 0)
{
lean_object* v_a_5223_; lean_object* v_mainEnv_5224_; lean_object* v_asyncEnv_5225_; lean_object* v___f_5226_; lean_object* v___f_5227_; lean_object* v___x_5228_; 
v_a_5223_ = lean_ctor_get(v___x_5222_, 0);
lean_inc_n(v_a_5223_, 3);
lean_dec_ref_known(v___x_5222_, 1);
v_mainEnv_5224_ = lean_ctor_get(v_a_5223_, 0);
lean_inc_ref(v_mainEnv_5224_);
v_asyncEnv_5225_ = lean_ctor_get(v_a_5223_, 1);
lean_inc_ref_n(v_asyncEnv_5225_, 2);
lean_inc(v_ref_5221_);
lean_inc(v___y_5215_);
v___f_5226_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__0___boxed), 5, 3);
lean_closure_set(v___f_5226_, 0, v___y_5215_);
lean_closure_set(v___f_5226_, 1, v_a_5223_);
lean_closure_set(v___f_5226_, 2, v_ref_5221_);
lean_inc(v_decl_4448_);
v___f_5227_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__2___boxed), 7, 3);
lean_closure_set(v___f_5227_, 0, v_a_5223_);
lean_closure_set(v___f_5227_, 1, v_asyncEnv_5225_);
lean_closure_set(v___f_5227_, 2, v_decl_4448_);
v___x_5228_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5228_, 0, v___y_5217_);
if (lean_obj_tag(v___y_5213_) == 0)
{
lean_inc_ref(v___x_5228_);
lean_inc(v_ref_5221_);
v___y_5131_ = v_mainEnv_5224_;
v___y_5132_ = v_a_5223_;
v___y_5133_ = v_asyncEnv_5225_;
v___y_5134_ = v___y_5215_;
v___y_5135_ = v_ref_5221_;
v___y_5136_ = v___y_5219_;
v___y_5137_ = v___f_5227_;
v___y_5138_ = v___y_5216_;
v___y_5139_ = v___f_5226_;
v___y_5140_ = v___x_5228_;
v___y_5141_ = v___x_5228_;
goto v___jp_5130_;
}
else
{
lean_inc(v_ref_5221_);
v___y_5131_ = v_mainEnv_5224_;
v___y_5132_ = v_a_5223_;
v___y_5133_ = v_asyncEnv_5225_;
v___y_5134_ = v___y_5215_;
v___y_5135_ = v_ref_5221_;
v___y_5136_ = v___y_5219_;
v___y_5137_ = v___f_5227_;
v___y_5138_ = v___y_5216_;
v___y_5139_ = v___f_5226_;
v___y_5140_ = v___x_5228_;
v___y_5141_ = v___y_5213_;
goto v___jp_5130_;
}
}
else
{
lean_object* v_a_5229_; lean_object* v___x_5231_; uint8_t v_isShared_5232_; uint8_t v_isSharedCheck_5240_; 
lean_dec_ref(v___y_5219_);
lean_dec_ref(v___y_5217_);
lean_dec(v___y_5213_);
lean_dec(v_decl_4448_);
v_a_5229_ = lean_ctor_get(v___x_5222_, 0);
v_isSharedCheck_5240_ = !lean_is_exclusive(v___x_5222_);
if (v_isSharedCheck_5240_ == 0)
{
v___x_5231_ = v___x_5222_;
v_isShared_5232_ = v_isSharedCheck_5240_;
goto v_resetjp_5230_;
}
else
{
lean_inc(v_a_5229_);
lean_dec(v___x_5222_);
v___x_5231_ = lean_box(0);
v_isShared_5232_ = v_isSharedCheck_5240_;
goto v_resetjp_5230_;
}
v_resetjp_5230_:
{
lean_object* v___x_5233_; lean_object* v___x_5234_; lean_object* v___x_5235_; lean_object* v___x_5236_; lean_object* v___x_5238_; 
v___x_5233_ = lean_io_error_to_string(v_a_5229_);
v___x_5234_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_5234_, 0, v___x_5233_);
v___x_5235_ = l_Lean_MessageData_ofFormat(v___x_5234_);
lean_inc(v_ref_5221_);
v___x_5236_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5236_, 0, v_ref_5221_);
lean_ctor_set(v___x_5236_, 1, v___x_5235_);
if (v_isShared_5232_ == 0)
{
lean_ctor_set(v___x_5231_, 0, v___x_5236_);
v___x_5238_ = v___x_5231_;
goto v_reusejp_5237_;
}
else
{
lean_object* v_reuseFailAlloc_5239_; 
v_reuseFailAlloc_5239_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5239_, 0, v___x_5236_);
v___x_5238_ = v_reuseFailAlloc_5239_;
goto v_reusejp_5237_;
}
v_reusejp_5237_:
{
return v___x_5238_;
}
}
}
}
v___jp_5241_:
{
lean_object* v___x_5248_; 
v___x_5248_ = lean_st_ref_get(v___y_5247_);
if (lean_obj_tag(v_exportedInfo_x3f_5245_) == 0)
{
lean_object* v_env_5249_; lean_object* v___x_5250_; 
v_env_5249_ = lean_ctor_get(v___x_5248_, 0);
lean_inc_ref(v_env_5249_);
lean_dec(v___x_5248_);
v___x_5250_ = lean_box(0);
v___y_5213_ = v_exportedInfo_x3f_5245_;
v___y_5214_ = v___y_5244_;
v___y_5215_ = v___y_5247_;
v___y_5216_ = v___y_5246_;
v___y_5217_ = v___y_5243_;
v___y_5218_ = v___y_5242_;
v___y_5219_ = v_env_5249_;
v___y_5220_ = v___x_5250_;
goto v___jp_5212_;
}
else
{
lean_object* v_env_5251_; lean_object* v_val_5252_; uint8_t v___x_5253_; lean_object* v___x_5254_; lean_object* v___x_5255_; 
v_env_5251_ = lean_ctor_get(v___x_5248_, 0);
lean_inc_ref(v_env_5251_);
lean_dec(v___x_5248_);
v_val_5252_ = lean_ctor_get(v_exportedInfo_x3f_5245_, 0);
v___x_5253_ = l_Lean_ConstantKind_ofConstantInfo(v_val_5252_);
v___x_5254_ = lean_box(v___x_5253_);
v___x_5255_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5255_, 0, v___x_5254_);
v___y_5213_ = v_exportedInfo_x3f_5245_;
v___y_5214_ = v___y_5244_;
v___y_5215_ = v___y_5247_;
v___y_5216_ = v___y_5246_;
v___y_5217_ = v___y_5243_;
v___y_5218_ = v___y_5242_;
v___y_5219_ = v_env_5251_;
v___y_5220_ = v___x_5255_;
goto v___jp_5212_;
}
}
v___jp_5256_:
{
lean_object* v___x_5262_; 
lean_inc_ref(v___y_5258_);
v___x_5262_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5262_, 0, v___y_5258_);
v___y_5242_ = v___y_5257_;
v___y_5243_ = v___y_5258_;
v___y_5244_ = v___y_5259_;
v_exportedInfo_x3f_5245_ = v___x_5262_;
v___y_5246_ = v___y_5260_;
v___y_5247_ = v___y_5261_;
goto v___jp_5241_;
}
v___jp_5263_:
{
lean_object* v___x_5269_; 
lean_inc_ref(v___y_5265_);
v___x_5269_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5269_, 0, v___y_5265_);
v___y_5242_ = v___y_5264_;
v___y_5243_ = v___y_5265_;
v___y_5244_ = v___y_5266_;
v_exportedInfo_x3f_5245_ = v___x_5269_;
v___y_5246_ = v___y_5267_;
v___y_5247_ = v___y_5268_;
goto v___jp_5241_;
}
}
else
{
goto v___jp_4944_;
}
v___jp_4853_:
{
lean_object* v___x_4857_; double v___x_4858_; double v___x_4859_; double v___x_4860_; double v___x_4861_; double v___x_4862_; lean_object* v___x_4863_; lean_object* v___x_4864_; lean_object* v___x_4865_; lean_object* v___x_4866_; lean_object* v___x_4867_; 
v___x_4857_ = lean_io_mono_nanos_now();
v___x_4858_ = lean_float_of_nat(v___y_4855_);
lean_dec(v___y_4855_);
v___x_4859_ = lean_float_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__1, &l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__1_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__1);
v___x_4860_ = lean_float_div(v___x_4858_, v___x_4859_);
v___x_4861_ = lean_float_of_nat(v___x_4857_);
lean_dec(v___x_4857_);
v___x_4862_ = lean_float_div(v___x_4861_, v___x_4859_);
v___x_4863_ = lean_box_float(v___x_4860_);
v___x_4864_ = lean_box_float(v___x_4862_);
v___x_4865_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4865_, 0, v___x_4863_);
lean_ctor_set(v___x_4865_, 1, v___x_4864_);
v___x_4866_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4866_, 0, v_a_4856_);
lean_ctor_set(v___x_4866_, 1, v___x_4865_);
v___x_4867_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2(v_cls_4625_, v_hasTrace_4482_, v___x_4850_, v_options_4480_, v___x_4852_, v___y_4854_, v___f_4849_, v___x_4866_, v_a_4450_, v_a_4451_);
return v___x_4867_;
}
v___jp_4868_:
{
lean_object* v___x_4872_; 
v___x_4872_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4872_, 0, v_a_4871_);
v___y_4854_ = v___y_4870_;
v___y_4855_ = v___y_4869_;
v_a_4856_ = v___x_4872_;
goto v___jp_4853_;
}
v___jp_4873_:
{
if (lean_obj_tag(v___y_4876_) == 0)
{
lean_object* v_a_4877_; lean_object* v___x_4879_; uint8_t v_isShared_4880_; uint8_t v_isSharedCheck_4884_; 
v_a_4877_ = lean_ctor_get(v___y_4876_, 0);
v_isSharedCheck_4884_ = !lean_is_exclusive(v___y_4876_);
if (v_isSharedCheck_4884_ == 0)
{
v___x_4879_ = v___y_4876_;
v_isShared_4880_ = v_isSharedCheck_4884_;
goto v_resetjp_4878_;
}
else
{
lean_inc(v_a_4877_);
lean_dec(v___y_4876_);
v___x_4879_ = lean_box(0);
v_isShared_4880_ = v_isSharedCheck_4884_;
goto v_resetjp_4878_;
}
v_resetjp_4878_:
{
lean_object* v___x_4882_; 
if (v_isShared_4880_ == 0)
{
lean_ctor_set_tag(v___x_4879_, 1);
v___x_4882_ = v___x_4879_;
goto v_reusejp_4881_;
}
else
{
lean_object* v_reuseFailAlloc_4883_; 
v_reuseFailAlloc_4883_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4883_, 0, v_a_4877_);
v___x_4882_ = v_reuseFailAlloc_4883_;
goto v_reusejp_4881_;
}
v_reusejp_4881_:
{
v___y_4854_ = v___y_4875_;
v___y_4855_ = v___y_4874_;
v_a_4856_ = v___x_4882_;
goto v___jp_4853_;
}
}
}
else
{
lean_object* v_a_4885_; 
v_a_4885_ = lean_ctor_get(v___y_4876_, 0);
lean_inc(v_a_4885_);
lean_dec_ref_known(v___y_4876_, 1);
v___y_4869_ = v___y_4874_;
v___y_4870_ = v___y_4875_;
v_a_4871_ = v_a_4885_;
goto v___jp_4868_;
}
}
v___jp_4886_:
{
lean_object* v___x_4891_; lean_object* v___x_4892_; 
v___x_4891_ = lean_box(0);
lean_inc(v_a_4451_);
lean_inc_ref(v_a_4450_);
v___x_4892_ = lean_apply_5(v___y_4890_, v___x_4891_, v___y_4887_, v_a_4450_, v_a_4451_, lean_box(0));
v___y_4874_ = v___y_4889_;
v___y_4875_ = v___y_4888_;
v___y_4876_ = v___x_4892_;
goto v___jp_4873_;
}
v___jp_4893_:
{
lean_object* v___x_4898_; lean_object* v___x_4899_; 
v___x_4898_ = lean_box(0);
lean_inc(v_a_4451_);
lean_inc_ref(v_a_4450_);
v___x_4899_ = lean_apply_5(v___y_4895_, v___x_4898_, v___y_4894_, v_a_4450_, v_a_4451_, lean_box(0));
v___y_4874_ = v___y_4897_;
v___y_4875_ = v___y_4896_;
v___y_4876_ = v___x_4899_;
goto v___jp_4873_;
}
v___jp_4900_:
{
lean_object* v___x_4904_; double v___x_4905_; double v___x_4906_; lean_object* v___x_4907_; lean_object* v___x_4908_; lean_object* v___x_4909_; lean_object* v___x_4910_; lean_object* v___x_4911_; 
v___x_4904_ = lean_io_get_num_heartbeats();
v___x_4905_ = lean_float_of_nat(v___y_4901_);
lean_dec(v___y_4901_);
v___x_4906_ = lean_float_of_nat(v___x_4904_);
lean_dec(v___x_4904_);
v___x_4907_ = lean_box_float(v___x_4905_);
v___x_4908_ = lean_box_float(v___x_4906_);
v___x_4909_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4909_, 0, v___x_4907_);
lean_ctor_set(v___x_4909_, 1, v___x_4908_);
v___x_4910_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4910_, 0, v_a_4903_);
lean_ctor_set(v___x_4910_, 1, v___x_4909_);
v___x_4911_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2(v_cls_4625_, v_hasTrace_4482_, v___x_4850_, v_options_4480_, v___x_4852_, v___y_4902_, v___f_4849_, v___x_4910_, v_a_4450_, v_a_4451_);
return v___x_4911_;
}
v___jp_4912_:
{
lean_object* v___x_4916_; 
v___x_4916_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4916_, 0, v_a_4915_);
v___y_4901_ = v___y_4913_;
v___y_4902_ = v___y_4914_;
v_a_4903_ = v___x_4916_;
goto v___jp_4900_;
}
v___jp_4917_:
{
if (lean_obj_tag(v___y_4920_) == 0)
{
lean_object* v_a_4921_; lean_object* v___x_4923_; uint8_t v_isShared_4924_; uint8_t v_isSharedCheck_4928_; 
v_a_4921_ = lean_ctor_get(v___y_4920_, 0);
v_isSharedCheck_4928_ = !lean_is_exclusive(v___y_4920_);
if (v_isSharedCheck_4928_ == 0)
{
v___x_4923_ = v___y_4920_;
v_isShared_4924_ = v_isSharedCheck_4928_;
goto v_resetjp_4922_;
}
else
{
lean_inc(v_a_4921_);
lean_dec(v___y_4920_);
v___x_4923_ = lean_box(0);
v_isShared_4924_ = v_isSharedCheck_4928_;
goto v_resetjp_4922_;
}
v_resetjp_4922_:
{
lean_object* v___x_4926_; 
if (v_isShared_4924_ == 0)
{
lean_ctor_set_tag(v___x_4923_, 1);
v___x_4926_ = v___x_4923_;
goto v_reusejp_4925_;
}
else
{
lean_object* v_reuseFailAlloc_4927_; 
v_reuseFailAlloc_4927_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4927_, 0, v_a_4921_);
v___x_4926_ = v_reuseFailAlloc_4927_;
goto v_reusejp_4925_;
}
v_reusejp_4925_:
{
v___y_4901_ = v___y_4918_;
v___y_4902_ = v___y_4919_;
v_a_4903_ = v___x_4926_;
goto v___jp_4900_;
}
}
}
else
{
lean_object* v_a_4929_; 
v_a_4929_ = lean_ctor_get(v___y_4920_, 0);
lean_inc(v_a_4929_);
lean_dec_ref_known(v___y_4920_, 1);
v___y_4913_ = v___y_4918_;
v___y_4914_ = v___y_4919_;
v_a_4915_ = v_a_4929_;
goto v___jp_4912_;
}
}
v___jp_4930_:
{
lean_object* v___x_4935_; lean_object* v___x_4936_; 
v___x_4935_ = lean_box(0);
lean_inc(v_a_4451_);
lean_inc_ref(v_a_4450_);
v___x_4936_ = lean_apply_5(v___y_4931_, v___x_4935_, v___y_4934_, v_a_4450_, v_a_4451_, lean_box(0));
v___y_4918_ = v___y_4932_;
v___y_4919_ = v___y_4933_;
v___y_4920_ = v___x_4936_;
goto v___jp_4917_;
}
v___jp_4937_:
{
lean_object* v___x_4942_; lean_object* v___x_4943_; 
v___x_4942_ = lean_box(0);
lean_inc(v_a_4451_);
lean_inc_ref(v_a_4450_);
v___x_4943_ = lean_apply_5(v___y_4938_, v___x_4942_, v___y_4941_, v_a_4450_, v_a_4451_, lean_box(0));
v___y_4918_ = v___y_4939_;
v___y_4919_ = v___y_4940_;
v___y_4920_ = v___x_4943_;
goto v___jp_4917_;
}
v___jp_4944_:
{
lean_object* v___x_4945_; lean_object* v_a_4946_; lean_object* v___x_4948_; uint8_t v_isShared_4949_; uint8_t v_isSharedCheck_5127_; 
v___x_4945_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg(v_a_4451_);
v_a_4946_ = lean_ctor_get(v___x_4945_, 0);
v_isSharedCheck_5127_ = !lean_is_exclusive(v___x_4945_);
if (v_isSharedCheck_5127_ == 0)
{
v___x_4948_ = v___x_4945_;
v_isShared_4949_ = v_isSharedCheck_5127_;
goto v_resetjp_4947_;
}
else
{
lean_inc(v_a_4946_);
lean_dec(v___x_4945_);
v___x_4948_ = lean_box(0);
v_isShared_4949_ = v_isSharedCheck_5127_;
goto v_resetjp_4947_;
}
v_resetjp_4947_:
{
lean_object* v___x_4950_; uint8_t v___x_4951_; 
v___x_4950_ = l_Lean_trace_profiler_useHeartbeats;
v___x_4951_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v_options_4480_, v___x_4950_);
if (v___x_4951_ == 0)
{
lean_object* v___x_4952_; lean_object* v___x_4953_; lean_object* v_env_4954_; lean_object* v_nextMacroScope_4955_; lean_object* v_ngen_4956_; lean_object* v_auxDeclNGen_4957_; lean_object* v_traceState_4958_; lean_object* v_recordedDeps_4959_; lean_object* v_messages_4960_; lean_object* v_infoState_4961_; lean_object* v_snapshotTasks_4962_; lean_object* v___x_4964_; uint8_t v_isShared_4965_; uint8_t v_isSharedCheck_5038_; 
v___x_4952_ = lean_io_mono_nanos_now();
v___x_4953_ = lean_st_ref_take(v_a_4451_);
v_env_4954_ = lean_ctor_get(v___x_4953_, 0);
v_nextMacroScope_4955_ = lean_ctor_get(v___x_4953_, 1);
v_ngen_4956_ = lean_ctor_get(v___x_4953_, 2);
v_auxDeclNGen_4957_ = lean_ctor_get(v___x_4953_, 3);
v_traceState_4958_ = lean_ctor_get(v___x_4953_, 4);
v_recordedDeps_4959_ = lean_ctor_get(v___x_4953_, 6);
v_messages_4960_ = lean_ctor_get(v___x_4953_, 7);
v_infoState_4961_ = lean_ctor_get(v___x_4953_, 8);
v_snapshotTasks_4962_ = lean_ctor_get(v___x_4953_, 9);
v_isSharedCheck_5038_ = !lean_is_exclusive(v___x_4953_);
if (v_isSharedCheck_5038_ == 0)
{
lean_object* v_unused_5039_; 
v_unused_5039_ = lean_ctor_get(v___x_4953_, 5);
lean_dec(v_unused_5039_);
v___x_4964_ = v___x_4953_;
v_isShared_4965_ = v_isSharedCheck_5038_;
goto v_resetjp_4963_;
}
else
{
lean_inc(v_snapshotTasks_4962_);
lean_inc(v_infoState_4961_);
lean_inc(v_messages_4960_);
lean_inc(v_recordedDeps_4959_);
lean_inc(v_traceState_4958_);
lean_inc(v_auxDeclNGen_4957_);
lean_inc(v_ngen_4956_);
lean_inc(v_nextMacroScope_4955_);
lean_inc(v_env_4954_);
lean_dec(v___x_4953_);
v___x_4964_ = lean_box(0);
v_isShared_4965_ = v_isSharedCheck_5038_;
goto v_resetjp_4963_;
}
v_resetjp_4963_:
{
lean_object* v___x_4966_; lean_object* v___x_4967_; lean_object* v___x_4968_; lean_object* v___x_4970_; 
lean_inc(v_decl_4448_);
v___x_4966_ = l_Lean_Declaration_getNames(v_decl_4448_);
v___x_4967_ = l_List_foldl___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__1(v_env_4954_, v___x_4966_);
v___x_4968_ = lean_obj_once(&l_Lean_snapshotEnvLinterOptions___closed__2, &l_Lean_snapshotEnvLinterOptions___closed__2_once, _init_l_Lean_snapshotEnvLinterOptions___closed__2);
if (v_isShared_4965_ == 0)
{
lean_ctor_set(v___x_4964_, 5, v___x_4968_);
lean_ctor_set(v___x_4964_, 0, v___x_4967_);
v___x_4970_ = v___x_4964_;
goto v_reusejp_4969_;
}
else
{
lean_object* v_reuseFailAlloc_5037_; 
v_reuseFailAlloc_5037_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_5037_, 0, v___x_4967_);
lean_ctor_set(v_reuseFailAlloc_5037_, 1, v_nextMacroScope_4955_);
lean_ctor_set(v_reuseFailAlloc_5037_, 2, v_ngen_4956_);
lean_ctor_set(v_reuseFailAlloc_5037_, 3, v_auxDeclNGen_4957_);
lean_ctor_set(v_reuseFailAlloc_5037_, 4, v_traceState_4958_);
lean_ctor_set(v_reuseFailAlloc_5037_, 5, v___x_4968_);
lean_ctor_set(v_reuseFailAlloc_5037_, 6, v_recordedDeps_4959_);
lean_ctor_set(v_reuseFailAlloc_5037_, 7, v_messages_4960_);
lean_ctor_set(v_reuseFailAlloc_5037_, 8, v_infoState_4961_);
lean_ctor_set(v_reuseFailAlloc_5037_, 9, v_snapshotTasks_4962_);
v___x_4970_ = v_reuseFailAlloc_5037_;
goto v_reusejp_4969_;
}
v_reusejp_4969_:
{
lean_object* v___x_4971_; lean_object* v___x_4972_; lean_object* v___x_4973_; lean_object* v___x_4974_; lean_object* v___f_4975_; 
v___x_4971_ = lean_st_ref_put(v_a_4451_, v___x_4970_);
v___x_4972_ = lean_box(0);
v___x_4973_ = lean_box(v_hasTrace_4482_);
v___x_4974_ = lean_box(v___x_4951_);
lean_inc(v_decl_4448_);
v___f_4975_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___boxed), 11, 6);
lean_closure_set(v___f_4975_, 0, v_decl_4448_);
lean_closure_set(v___f_4975_, 1, v___x_4973_);
lean_closure_set(v___f_4975_, 2, v___x_4974_);
lean_closure_set(v___f_4975_, 3, v_cls_4625_);
lean_closure_set(v___f_4975_, 4, v___x_4968_);
lean_closure_set(v___f_4975_, 5, v___x_4972_);
switch(lean_obj_tag(v_decl_4448_))
{
case 2:
{
lean_object* v_val_4976_; lean_object* v___f_4977_; lean_object* v___x_4978_; 
lean_del_object(v___x_4948_);
v_val_4976_ = lean_ctor_get(v_decl_4448_, 0);
lean_inc_ref_n(v_val_4976_, 2);
lean_dec_ref_known(v_decl_4448_, 1);
v___f_4977_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__6___boxed), 7, 2);
lean_closure_set(v___f_4977_, 0, v_val_4976_);
lean_closure_set(v___f_4977_, 1, v___f_4975_);
v___x_4978_ = lean_st_ref_get(v_a_4451_);
if (v_forceExpose_4449_ == 0)
{
lean_object* v_env_4979_; lean_object* v___x_4980_; uint8_t v_isModule_4981_; 
v_env_4979_ = lean_ctor_get(v___x_4978_, 0);
lean_inc_ref(v_env_4979_);
lean_dec(v___x_4978_);
v___x_4980_ = l_Lean_Environment_header(v_env_4979_);
lean_dec_ref(v_env_4979_);
v_isModule_4981_ = lean_ctor_get_uint8(v___x_4980_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_4980_);
if (v_isModule_4981_ == 0)
{
lean_dec_ref(v_val_4976_);
v___y_4887_ = v___x_4972_;
v___y_4888_ = v_a_4946_;
v___y_4889_ = v___x_4952_;
v___y_4890_ = v___f_4977_;
goto v___jp_4886_;
}
else
{
if (v___x_4852_ == 0)
{
lean_object* v___x_4982_; lean_object* v___x_4983_; 
v___x_4982_ = lean_box(0);
v___x_4983_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__7(v_val_4976_, v___x_4951_, v___f_4977_, v___x_4982_, v_a_4450_, v_a_4451_);
lean_dec_ref(v_val_4976_);
v___y_4874_ = v___x_4952_;
v___y_4875_ = v_a_4946_;
v___y_4876_ = v___x_4983_;
goto v___jp_4873_;
}
else
{
lean_object* v_toConstantVal_4984_; lean_object* v_name_4985_; lean_object* v___x_4986_; lean_object* v___x_4987_; lean_object* v___x_4988_; lean_object* v___x_4989_; lean_object* v___x_4990_; lean_object* v___x_4991_; 
v_toConstantVal_4984_ = lean_ctor_get(v_val_4976_, 0);
v_name_4985_ = lean_ctor_get(v_toConstantVal_4984_, 0);
v___x_4986_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__2, &l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__2_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__2);
lean_inc(v_name_4985_);
v___x_4987_ = l_Lean_MessageData_ofName(v_name_4985_);
v___x_4988_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4988_, 0, v___x_4986_);
lean_ctor_set(v___x_4988_, 1, v___x_4987_);
v___x_4989_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3);
v___x_4990_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4990_, 0, v___x_4988_);
lean_ctor_set(v___x_4990_, 1, v___x_4989_);
v___x_4991_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4625_, v___x_4990_, v_a_4450_, v_a_4451_);
if (lean_obj_tag(v___x_4991_) == 0)
{
lean_object* v_a_4992_; lean_object* v___x_4993_; 
v_a_4992_ = lean_ctor_get(v___x_4991_, 0);
lean_inc(v_a_4992_);
lean_dec_ref_known(v___x_4991_, 1);
v___x_4993_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__7(v_val_4976_, v___x_4951_, v___f_4977_, v_a_4992_, v_a_4450_, v_a_4451_);
lean_dec_ref(v_val_4976_);
v___y_4874_ = v___x_4952_;
v___y_4875_ = v_a_4946_;
v___y_4876_ = v___x_4993_;
goto v___jp_4873_;
}
else
{
lean_object* v_a_4994_; 
lean_dec_ref(v___f_4977_);
lean_dec_ref(v_val_4976_);
v_a_4994_ = lean_ctor_get(v___x_4991_, 0);
lean_inc(v_a_4994_);
lean_dec_ref_known(v___x_4991_, 1);
v___y_4869_ = v___x_4952_;
v___y_4870_ = v_a_4946_;
v_a_4871_ = v_a_4994_;
goto v___jp_4868_;
}
}
}
}
else
{
lean_dec(v___x_4978_);
lean_dec_ref(v_val_4976_);
v___y_4887_ = v___x_4972_;
v___y_4888_ = v_a_4946_;
v___y_4889_ = v___x_4952_;
v___y_4890_ = v___f_4977_;
goto v___jp_4886_;
}
}
case 1:
{
lean_object* v_val_4995_; lean_object* v___x_4996_; 
lean_del_object(v___x_4948_);
v_val_4995_ = lean_ctor_get(v_decl_4448_, 0);
lean_inc_ref(v_val_4995_);
lean_dec_ref_known(v_decl_4448_, 1);
v___x_4996_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5(v___f_4975_, v___x_4951_, v_forceExpose_4449_, v___x_4972_, v_cls_4625_, v_val_4995_, v_a_4450_, v_a_4451_);
v___y_4874_ = v___x_4952_;
v___y_4875_ = v_a_4946_;
v___y_4876_ = v___x_4996_;
goto v___jp_4873_;
}
case 5:
{
lean_object* v_defns_4997_; 
lean_del_object(v___x_4948_);
v_defns_4997_ = lean_ctor_get(v_decl_4448_, 0);
if (lean_obj_tag(v_defns_4997_) == 1)
{
lean_object* v_tail_4998_; 
v_tail_4998_ = lean_ctor_get(v_defns_4997_, 1);
if (lean_obj_tag(v_tail_4998_) == 0)
{
lean_object* v_head_4999_; lean_object* v___x_5000_; 
lean_inc_ref(v_defns_4997_);
lean_dec_ref_known(v_decl_4448_, 1);
v_head_4999_ = lean_ctor_get(v_defns_4997_, 0);
lean_inc(v_head_4999_);
lean_dec_ref_known(v_defns_4997_, 2);
v___x_5000_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5(v___f_4975_, v___x_4951_, v_forceExpose_4449_, v___x_4972_, v_cls_4625_, v_head_4999_, v_a_4450_, v_a_4451_);
v___y_4874_ = v___x_4952_;
v___y_4875_ = v_a_4946_;
v___y_4876_ = v___x_5000_;
goto v___jp_4873_;
}
else
{
lean_object* v___x_5001_; 
lean_dec_ref(v___f_4975_);
lean_inc_ref(v_decl_4448_);
v___x_5001_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4(v_decl_4448_, v_cls_4625_, v_decl_4448_, v_a_4450_, v_a_4451_);
lean_dec_ref_known(v_decl_4448_, 1);
v___y_4874_ = v___x_4952_;
v___y_4875_ = v_a_4946_;
v___y_4876_ = v___x_5001_;
goto v___jp_4873_;
}
}
else
{
lean_object* v___x_5002_; 
lean_dec_ref(v___f_4975_);
lean_inc_ref(v_decl_4448_);
v___x_5002_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4(v_decl_4448_, v_cls_4625_, v_decl_4448_, v_a_4450_, v_a_4451_);
lean_dec_ref_known(v_decl_4448_, 1);
v___y_4874_ = v___x_4952_;
v___y_4875_ = v_a_4946_;
v___y_4876_ = v___x_5002_;
goto v___jp_4873_;
}
}
case 3:
{
lean_object* v_val_5003_; lean_object* v___f_5004_; lean_object* v___x_5005_; lean_object* v_env_5006_; lean_object* v___x_5007_; 
lean_del_object(v___x_4948_);
v_val_5003_ = lean_ctor_get(v_decl_4448_, 0);
lean_inc_ref_n(v_val_5003_, 2);
lean_dec_ref_known(v_decl_4448_, 1);
v___f_5004_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__8___boxed), 7, 2);
lean_closure_set(v___f_5004_, 0, v_val_5003_);
lean_closure_set(v___f_5004_, 1, v___f_4975_);
v___x_5005_ = lean_st_ref_get(v_a_4451_);
v_env_5006_ = lean_ctor_get(v___x_5005_, 0);
lean_inc_ref(v_env_5006_);
lean_dec(v___x_5005_);
v___x_5007_ = lean_st_ref_get(v_a_4451_);
if (v_forceExpose_4449_ == 0)
{
lean_object* v_env_5008_; lean_object* v___x_5009_; uint8_t v_isModule_5010_; 
v_env_5008_ = lean_ctor_get(v___x_5007_, 0);
lean_inc_ref(v_env_5008_);
lean_dec(v___x_5007_);
v___x_5009_ = l_Lean_Environment_header(v_env_5006_);
lean_dec_ref(v_env_5006_);
v_isModule_5010_ = lean_ctor_get_uint8(v___x_5009_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_5009_);
if (v_isModule_5010_ == 0)
{
lean_dec_ref(v_env_5008_);
lean_dec_ref(v_val_5003_);
v___y_4894_ = v___x_4972_;
v___y_4895_ = v___f_5004_;
v___y_4896_ = v_a_4946_;
v___y_4897_ = v___x_4952_;
goto v___jp_4893_;
}
else
{
uint8_t v_isExporting_5011_; 
v_isExporting_5011_ = lean_ctor_get_uint8(v_env_5008_, sizeof(void*)*13);
lean_dec_ref(v_env_5008_);
if (v_isExporting_5011_ == 0)
{
if (v___x_4852_ == 0)
{
lean_object* v___x_5012_; lean_object* v___x_5013_; 
v___x_5012_ = lean_box(0);
v___x_5013_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__10(v_val_5003_, v___f_5004_, v___x_5012_, v_a_4450_, v_a_4451_);
lean_dec_ref(v_val_5003_);
v___y_4874_ = v___x_4952_;
v___y_4875_ = v_a_4946_;
v___y_4876_ = v___x_5013_;
goto v___jp_4873_;
}
else
{
lean_object* v_toConstantVal_5014_; lean_object* v_name_5015_; lean_object* v___x_5016_; lean_object* v___x_5017_; lean_object* v___x_5018_; lean_object* v___x_5019_; lean_object* v___x_5020_; lean_object* v___x_5021_; 
v_toConstantVal_5014_ = lean_ctor_get(v_val_5003_, 0);
v_name_5015_ = lean_ctor_get(v_toConstantVal_5014_, 0);
v___x_5016_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__4, &l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__4_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__4);
lean_inc(v_name_5015_);
v___x_5017_ = l_Lean_MessageData_ofName(v_name_5015_);
v___x_5018_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5018_, 0, v___x_5016_);
lean_ctor_set(v___x_5018_, 1, v___x_5017_);
v___x_5019_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3);
v___x_5020_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5020_, 0, v___x_5018_);
lean_ctor_set(v___x_5020_, 1, v___x_5019_);
v___x_5021_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4625_, v___x_5020_, v_a_4450_, v_a_4451_);
if (lean_obj_tag(v___x_5021_) == 0)
{
lean_object* v_a_5022_; lean_object* v___x_5023_; 
v_a_5022_ = lean_ctor_get(v___x_5021_, 0);
lean_inc(v_a_5022_);
lean_dec_ref_known(v___x_5021_, 1);
v___x_5023_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__10(v_val_5003_, v___f_5004_, v_a_5022_, v_a_4450_, v_a_4451_);
lean_dec_ref(v_val_5003_);
v___y_4874_ = v___x_4952_;
v___y_4875_ = v_a_4946_;
v___y_4876_ = v___x_5023_;
goto v___jp_4873_;
}
else
{
lean_object* v_a_5024_; 
lean_dec_ref(v___f_5004_);
lean_dec_ref(v_val_5003_);
v_a_5024_ = lean_ctor_get(v___x_5021_, 0);
lean_inc(v_a_5024_);
lean_dec_ref_known(v___x_5021_, 1);
v___y_4869_ = v___x_4952_;
v___y_4870_ = v_a_4946_;
v_a_4871_ = v_a_5024_;
goto v___jp_4868_;
}
}
}
else
{
lean_dec_ref(v_val_5003_);
v___y_4894_ = v___x_4972_;
v___y_4895_ = v___f_5004_;
v___y_4896_ = v_a_4946_;
v___y_4897_ = v___x_4952_;
goto v___jp_4893_;
}
}
}
else
{
lean_dec(v___x_5007_);
lean_dec_ref(v_env_5006_);
lean_dec_ref(v_val_5003_);
v___y_4894_ = v___x_4972_;
v___y_4895_ = v___f_5004_;
v___y_4896_ = v_a_4946_;
v___y_4897_ = v___x_4952_;
goto v___jp_4893_;
}
}
case 0:
{
lean_object* v_val_5025_; lean_object* v_toConstantVal_5026_; lean_object* v_name_5027_; lean_object* v___x_5029_; 
lean_dec_ref(v___f_4975_);
v_val_5025_ = lean_ctor_get(v_decl_4448_, 0);
v_toConstantVal_5026_ = lean_ctor_get(v_val_5025_, 0);
v_name_5027_ = lean_ctor_get(v_toConstantVal_5026_, 0);
lean_inc_ref(v_val_5025_);
if (v_isShared_4949_ == 0)
{
lean_ctor_set(v___x_4948_, 0, v_val_5025_);
v___x_5029_ = v___x_4948_;
goto v_reusejp_5028_;
}
else
{
lean_object* v_reuseFailAlloc_5035_; 
v_reuseFailAlloc_5035_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5035_, 0, v_val_5025_);
v___x_5029_ = v_reuseFailAlloc_5035_;
goto v_reusejp_5028_;
}
v_reusejp_5028_:
{
uint8_t v___x_5030_; lean_object* v___x_5031_; lean_object* v___x_5032_; lean_object* v___x_5033_; lean_object* v___x_5034_; 
v___x_5030_ = 2;
v___x_5031_ = lean_box(v___x_5030_);
v___x_5032_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5032_, 0, v___x_5029_);
lean_ctor_set(v___x_5032_, 1, v___x_5031_);
lean_inc(v_name_5027_);
v___x_5033_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5033_, 0, v_name_5027_);
lean_ctor_set(v___x_5033_, 1, v___x_5032_);
v___x_5034_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9(v_decl_4448_, v_hasTrace_4482_, v___x_4951_, v_cls_4625_, v___x_4968_, v___x_4972_, v___x_5033_, v___x_4972_, v_a_4450_, v_a_4451_);
v___y_4874_ = v___x_4952_;
v___y_4875_ = v_a_4946_;
v___y_4876_ = v___x_5034_;
goto v___jp_4873_;
}
}
default: 
{
lean_object* v___x_5036_; 
lean_dec_ref(v___f_4975_);
lean_del_object(v___x_4948_);
lean_inc(v_decl_4448_);
v___x_5036_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4(v_decl_4448_, v_cls_4625_, v_decl_4448_, v_a_4450_, v_a_4451_);
lean_dec(v_decl_4448_);
v___y_4874_ = v___x_4952_;
v___y_4875_ = v_a_4946_;
v___y_4876_ = v___x_5036_;
goto v___jp_4873_;
}
}
}
}
}
else
{
lean_object* v___x_5040_; lean_object* v___x_5041_; lean_object* v_env_5042_; lean_object* v_nextMacroScope_5043_; lean_object* v_ngen_5044_; lean_object* v_auxDeclNGen_5045_; lean_object* v_traceState_5046_; lean_object* v_recordedDeps_5047_; lean_object* v_messages_5048_; lean_object* v_infoState_5049_; lean_object* v_snapshotTasks_5050_; lean_object* v___x_5052_; uint8_t v_isShared_5053_; uint8_t v_isSharedCheck_5125_; 
v___x_5040_ = lean_io_get_num_heartbeats();
v___x_5041_ = lean_st_ref_take(v_a_4451_);
v_env_5042_ = lean_ctor_get(v___x_5041_, 0);
v_nextMacroScope_5043_ = lean_ctor_get(v___x_5041_, 1);
v_ngen_5044_ = lean_ctor_get(v___x_5041_, 2);
v_auxDeclNGen_5045_ = lean_ctor_get(v___x_5041_, 3);
v_traceState_5046_ = lean_ctor_get(v___x_5041_, 4);
v_recordedDeps_5047_ = lean_ctor_get(v___x_5041_, 6);
v_messages_5048_ = lean_ctor_get(v___x_5041_, 7);
v_infoState_5049_ = lean_ctor_get(v___x_5041_, 8);
v_snapshotTasks_5050_ = lean_ctor_get(v___x_5041_, 9);
v_isSharedCheck_5125_ = !lean_is_exclusive(v___x_5041_);
if (v_isSharedCheck_5125_ == 0)
{
lean_object* v_unused_5126_; 
v_unused_5126_ = lean_ctor_get(v___x_5041_, 5);
lean_dec(v_unused_5126_);
v___x_5052_ = v___x_5041_;
v_isShared_5053_ = v_isSharedCheck_5125_;
goto v_resetjp_5051_;
}
else
{
lean_inc(v_snapshotTasks_5050_);
lean_inc(v_infoState_5049_);
lean_inc(v_messages_5048_);
lean_inc(v_recordedDeps_5047_);
lean_inc(v_traceState_5046_);
lean_inc(v_auxDeclNGen_5045_);
lean_inc(v_ngen_5044_);
lean_inc(v_nextMacroScope_5043_);
lean_inc(v_env_5042_);
lean_dec(v___x_5041_);
v___x_5052_ = lean_box(0);
v_isShared_5053_ = v_isSharedCheck_5125_;
goto v_resetjp_5051_;
}
v_resetjp_5051_:
{
lean_object* v___x_5054_; lean_object* v___x_5055_; lean_object* v___x_5056_; lean_object* v___x_5058_; 
lean_inc(v_decl_4448_);
v___x_5054_ = l_Lean_Declaration_getNames(v_decl_4448_);
v___x_5055_ = l_List_foldl___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__1(v_env_5042_, v___x_5054_);
v___x_5056_ = lean_obj_once(&l_Lean_snapshotEnvLinterOptions___closed__2, &l_Lean_snapshotEnvLinterOptions___closed__2_once, _init_l_Lean_snapshotEnvLinterOptions___closed__2);
if (v_isShared_5053_ == 0)
{
lean_ctor_set(v___x_5052_, 5, v___x_5056_);
lean_ctor_set(v___x_5052_, 0, v___x_5055_);
v___x_5058_ = v___x_5052_;
goto v_reusejp_5057_;
}
else
{
lean_object* v_reuseFailAlloc_5124_; 
v_reuseFailAlloc_5124_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_5124_, 0, v___x_5055_);
lean_ctor_set(v_reuseFailAlloc_5124_, 1, v_nextMacroScope_5043_);
lean_ctor_set(v_reuseFailAlloc_5124_, 2, v_ngen_5044_);
lean_ctor_set(v_reuseFailAlloc_5124_, 3, v_auxDeclNGen_5045_);
lean_ctor_set(v_reuseFailAlloc_5124_, 4, v_traceState_5046_);
lean_ctor_set(v_reuseFailAlloc_5124_, 5, v___x_5056_);
lean_ctor_set(v_reuseFailAlloc_5124_, 6, v_recordedDeps_5047_);
lean_ctor_set(v_reuseFailAlloc_5124_, 7, v_messages_5048_);
lean_ctor_set(v_reuseFailAlloc_5124_, 8, v_infoState_5049_);
lean_ctor_set(v_reuseFailAlloc_5124_, 9, v_snapshotTasks_5050_);
v___x_5058_ = v_reuseFailAlloc_5124_;
goto v_reusejp_5057_;
}
v_reusejp_5057_:
{
lean_object* v___x_5059_; lean_object* v___x_5060_; lean_object* v___x_5061_; lean_object* v___f_5062_; 
v___x_5059_ = lean_st_ref_put(v_a_4451_, v___x_5058_);
v___x_5060_ = lean_box(0);
v___x_5061_ = lean_box(v___x_4951_);
lean_inc(v_decl_4448_);
v___f_5062_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__14___boxed), 10, 5);
lean_closure_set(v___f_5062_, 0, v_decl_4448_);
lean_closure_set(v___f_5062_, 1, v___x_5061_);
lean_closure_set(v___f_5062_, 2, v_cls_4625_);
lean_closure_set(v___f_5062_, 3, v___x_5056_);
lean_closure_set(v___f_5062_, 4, v___x_5060_);
switch(lean_obj_tag(v_decl_4448_))
{
case 2:
{
lean_object* v_val_5063_; lean_object* v___f_5064_; lean_object* v___x_5065_; 
lean_del_object(v___x_4948_);
v_val_5063_ = lean_ctor_get(v_decl_4448_, 0);
lean_inc_ref_n(v_val_5063_, 2);
lean_dec_ref_known(v_decl_4448_, 1);
v___f_5064_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__6___boxed), 7, 2);
lean_closure_set(v___f_5064_, 0, v_val_5063_);
lean_closure_set(v___f_5064_, 1, v___f_5062_);
v___x_5065_ = lean_st_ref_get(v_a_4451_);
if (v_forceExpose_4449_ == 0)
{
lean_object* v_env_5066_; lean_object* v___x_5067_; uint8_t v_isModule_5068_; 
v_env_5066_ = lean_ctor_get(v___x_5065_, 0);
lean_inc_ref(v_env_5066_);
lean_dec(v___x_5065_);
v___x_5067_ = l_Lean_Environment_header(v_env_5066_);
lean_dec_ref(v_env_5066_);
v_isModule_5068_ = lean_ctor_get_uint8(v___x_5067_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_5067_);
if (v_isModule_5068_ == 0)
{
lean_dec_ref(v_val_5063_);
v___y_4938_ = v___f_5064_;
v___y_4939_ = v___x_5040_;
v___y_4940_ = v_a_4946_;
v___y_4941_ = v___x_5060_;
goto v___jp_4937_;
}
else
{
if (v___x_4852_ == 0)
{
lean_object* v___x_5069_; lean_object* v___x_5070_; 
v___x_5069_ = lean_box(0);
v___x_5070_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__13(v_val_5063_, v___f_5064_, v___x_5069_, v_a_4450_, v_a_4451_);
lean_dec_ref(v_val_5063_);
v___y_4918_ = v___x_5040_;
v___y_4919_ = v_a_4946_;
v___y_4920_ = v___x_5070_;
goto v___jp_4917_;
}
else
{
lean_object* v_toConstantVal_5071_; lean_object* v_name_5072_; lean_object* v___x_5073_; lean_object* v___x_5074_; lean_object* v___x_5075_; lean_object* v___x_5076_; lean_object* v___x_5077_; lean_object* v___x_5078_; 
v_toConstantVal_5071_ = lean_ctor_get(v_val_5063_, 0);
v_name_5072_ = lean_ctor_get(v_toConstantVal_5071_, 0);
v___x_5073_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__2, &l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__2_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__2);
lean_inc(v_name_5072_);
v___x_5074_ = l_Lean_MessageData_ofName(v_name_5072_);
v___x_5075_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5075_, 0, v___x_5073_);
lean_ctor_set(v___x_5075_, 1, v___x_5074_);
v___x_5076_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3);
v___x_5077_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5077_, 0, v___x_5075_);
lean_ctor_set(v___x_5077_, 1, v___x_5076_);
v___x_5078_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4625_, v___x_5077_, v_a_4450_, v_a_4451_);
if (lean_obj_tag(v___x_5078_) == 0)
{
lean_object* v_a_5079_; lean_object* v___x_5080_; 
v_a_5079_ = lean_ctor_get(v___x_5078_, 0);
lean_inc(v_a_5079_);
lean_dec_ref_known(v___x_5078_, 1);
v___x_5080_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__13(v_val_5063_, v___f_5064_, v_a_5079_, v_a_4450_, v_a_4451_);
lean_dec_ref(v_val_5063_);
v___y_4918_ = v___x_5040_;
v___y_4919_ = v_a_4946_;
v___y_4920_ = v___x_5080_;
goto v___jp_4917_;
}
else
{
lean_object* v_a_5081_; 
lean_dec_ref(v___f_5064_);
lean_dec_ref(v_val_5063_);
v_a_5081_ = lean_ctor_get(v___x_5078_, 0);
lean_inc(v_a_5081_);
lean_dec_ref_known(v___x_5078_, 1);
v___y_4913_ = v___x_5040_;
v___y_4914_ = v_a_4946_;
v_a_4915_ = v_a_5081_;
goto v___jp_4912_;
}
}
}
}
else
{
lean_dec(v___x_5065_);
lean_dec_ref(v_val_5063_);
v___y_4938_ = v___f_5064_;
v___y_4939_ = v___x_5040_;
v___y_4940_ = v_a_4946_;
v___y_4941_ = v___x_5060_;
goto v___jp_4937_;
}
}
case 1:
{
lean_object* v_val_5082_; lean_object* v___x_5083_; 
lean_del_object(v___x_4948_);
v_val_5082_ = lean_ctor_get(v_decl_4448_, 0);
lean_inc_ref(v_val_5082_);
lean_dec_ref_known(v_decl_4448_, 1);
v___x_5083_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__11(v___f_5062_, v_forceExpose_4449_, v___x_5060_, v_cls_4625_, v_val_5082_, v_a_4450_, v_a_4451_);
v___y_4918_ = v___x_5040_;
v___y_4919_ = v_a_4946_;
v___y_4920_ = v___x_5083_;
goto v___jp_4917_;
}
case 5:
{
lean_object* v_defns_5084_; 
lean_del_object(v___x_4948_);
v_defns_5084_ = lean_ctor_get(v_decl_4448_, 0);
if (lean_obj_tag(v_defns_5084_) == 1)
{
lean_object* v_tail_5085_; 
v_tail_5085_ = lean_ctor_get(v_defns_5084_, 1);
if (lean_obj_tag(v_tail_5085_) == 0)
{
lean_object* v_head_5086_; lean_object* v___x_5087_; 
lean_inc_ref(v_defns_5084_);
lean_dec_ref_known(v_decl_4448_, 1);
v_head_5086_ = lean_ctor_get(v_defns_5084_, 0);
lean_inc(v_head_5086_);
lean_dec_ref_known(v_defns_5084_, 2);
v___x_5087_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__11(v___f_5062_, v_forceExpose_4449_, v___x_5060_, v_cls_4625_, v_head_5086_, v_a_4450_, v_a_4451_);
v___y_4918_ = v___x_5040_;
v___y_4919_ = v_a_4946_;
v___y_4920_ = v___x_5087_;
goto v___jp_4917_;
}
else
{
lean_object* v___x_5088_; 
lean_dec_ref(v___f_5062_);
lean_inc_ref(v_decl_4448_);
v___x_5088_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4(v_decl_4448_, v_cls_4625_, v_decl_4448_, v_a_4450_, v_a_4451_);
lean_dec_ref_known(v_decl_4448_, 1);
v___y_4918_ = v___x_5040_;
v___y_4919_ = v_a_4946_;
v___y_4920_ = v___x_5088_;
goto v___jp_4917_;
}
}
else
{
lean_object* v___x_5089_; 
lean_dec_ref(v___f_5062_);
lean_inc_ref(v_decl_4448_);
v___x_5089_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4(v_decl_4448_, v_cls_4625_, v_decl_4448_, v_a_4450_, v_a_4451_);
lean_dec_ref_known(v_decl_4448_, 1);
v___y_4918_ = v___x_5040_;
v___y_4919_ = v_a_4946_;
v___y_4920_ = v___x_5089_;
goto v___jp_4917_;
}
}
case 3:
{
lean_object* v_val_5090_; lean_object* v___f_5091_; lean_object* v___x_5092_; lean_object* v_env_5093_; lean_object* v___x_5094_; 
lean_del_object(v___x_4948_);
v_val_5090_ = lean_ctor_get(v_decl_4448_, 0);
lean_inc_ref_n(v_val_5090_, 2);
lean_dec_ref_known(v_decl_4448_, 1);
v___f_5091_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__8___boxed), 7, 2);
lean_closure_set(v___f_5091_, 0, v_val_5090_);
lean_closure_set(v___f_5091_, 1, v___f_5062_);
v___x_5092_ = lean_st_ref_get(v_a_4451_);
v_env_5093_ = lean_ctor_get(v___x_5092_, 0);
lean_inc_ref(v_env_5093_);
lean_dec(v___x_5092_);
v___x_5094_ = lean_st_ref_get(v_a_4451_);
if (v_forceExpose_4449_ == 0)
{
lean_object* v_env_5095_; lean_object* v___x_5096_; uint8_t v_isModule_5097_; 
v_env_5095_ = lean_ctor_get(v___x_5094_, 0);
lean_inc_ref(v_env_5095_);
lean_dec(v___x_5094_);
v___x_5096_ = l_Lean_Environment_header(v_env_5093_);
lean_dec_ref(v_env_5093_);
v_isModule_5097_ = lean_ctor_get_uint8(v___x_5096_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_5096_);
if (v_isModule_5097_ == 0)
{
lean_dec_ref(v_env_5095_);
lean_dec_ref(v_val_5090_);
v___y_4931_ = v___f_5091_;
v___y_4932_ = v___x_5040_;
v___y_4933_ = v_a_4946_;
v___y_4934_ = v___x_5060_;
goto v___jp_4930_;
}
else
{
uint8_t v_isExporting_5098_; 
v_isExporting_5098_ = lean_ctor_get_uint8(v_env_5095_, sizeof(void*)*13);
lean_dec_ref(v_env_5095_);
if (v_isExporting_5098_ == 0)
{
if (v___x_4852_ == 0)
{
lean_object* v___x_5099_; lean_object* v___x_5100_; 
v___x_5099_ = lean_box(0);
v___x_5100_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__10(v_val_5090_, v___f_5091_, v___x_5099_, v_a_4450_, v_a_4451_);
lean_dec_ref(v_val_5090_);
v___y_4918_ = v___x_5040_;
v___y_4919_ = v_a_4946_;
v___y_4920_ = v___x_5100_;
goto v___jp_4917_;
}
else
{
lean_object* v_toConstantVal_5101_; lean_object* v_name_5102_; lean_object* v___x_5103_; lean_object* v___x_5104_; lean_object* v___x_5105_; lean_object* v___x_5106_; lean_object* v___x_5107_; lean_object* v___x_5108_; 
v_toConstantVal_5101_ = lean_ctor_get(v_val_5090_, 0);
v_name_5102_ = lean_ctor_get(v_toConstantVal_5101_, 0);
v___x_5103_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__4, &l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__4_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__4);
lean_inc(v_name_5102_);
v___x_5104_ = l_Lean_MessageData_ofName(v_name_5102_);
v___x_5105_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5105_, 0, v___x_5103_);
lean_ctor_set(v___x_5105_, 1, v___x_5104_);
v___x_5106_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3);
v___x_5107_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5107_, 0, v___x_5105_);
lean_ctor_set(v___x_5107_, 1, v___x_5106_);
v___x_5108_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4625_, v___x_5107_, v_a_4450_, v_a_4451_);
if (lean_obj_tag(v___x_5108_) == 0)
{
lean_object* v_a_5109_; lean_object* v___x_5110_; 
v_a_5109_ = lean_ctor_get(v___x_5108_, 0);
lean_inc(v_a_5109_);
lean_dec_ref_known(v___x_5108_, 1);
v___x_5110_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__10(v_val_5090_, v___f_5091_, v_a_5109_, v_a_4450_, v_a_4451_);
lean_dec_ref(v_val_5090_);
v___y_4918_ = v___x_5040_;
v___y_4919_ = v_a_4946_;
v___y_4920_ = v___x_5110_;
goto v___jp_4917_;
}
else
{
lean_object* v_a_5111_; 
lean_dec_ref(v___f_5091_);
lean_dec_ref(v_val_5090_);
v_a_5111_ = lean_ctor_get(v___x_5108_, 0);
lean_inc(v_a_5111_);
lean_dec_ref_known(v___x_5108_, 1);
v___y_4913_ = v___x_5040_;
v___y_4914_ = v_a_4946_;
v_a_4915_ = v_a_5111_;
goto v___jp_4912_;
}
}
}
else
{
lean_dec_ref(v_val_5090_);
v___y_4931_ = v___f_5091_;
v___y_4932_ = v___x_5040_;
v___y_4933_ = v_a_4946_;
v___y_4934_ = v___x_5060_;
goto v___jp_4930_;
}
}
}
else
{
lean_dec(v___x_5094_);
lean_dec_ref(v_env_5093_);
lean_dec_ref(v_val_5090_);
v___y_4931_ = v___f_5091_;
v___y_4932_ = v___x_5040_;
v___y_4933_ = v_a_4946_;
v___y_4934_ = v___x_5060_;
goto v___jp_4930_;
}
}
case 0:
{
lean_object* v_val_5112_; lean_object* v_toConstantVal_5113_; lean_object* v_name_5114_; lean_object* v___x_5116_; 
lean_dec_ref(v___f_5062_);
v_val_5112_ = lean_ctor_get(v_decl_4448_, 0);
v_toConstantVal_5113_ = lean_ctor_get(v_val_5112_, 0);
v_name_5114_ = lean_ctor_get(v_toConstantVal_5113_, 0);
lean_inc_ref(v_val_5112_);
if (v_isShared_4949_ == 0)
{
lean_ctor_set(v___x_4948_, 0, v_val_5112_);
v___x_5116_ = v___x_4948_;
goto v_reusejp_5115_;
}
else
{
lean_object* v_reuseFailAlloc_5122_; 
v_reuseFailAlloc_5122_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5122_, 0, v_val_5112_);
v___x_5116_ = v_reuseFailAlloc_5122_;
goto v_reusejp_5115_;
}
v_reusejp_5115_:
{
uint8_t v___x_5117_; lean_object* v___x_5118_; lean_object* v___x_5119_; lean_object* v___x_5120_; lean_object* v___x_5121_; 
v___x_5117_ = 2;
v___x_5118_ = lean_box(v___x_5117_);
v___x_5119_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5119_, 0, v___x_5116_);
lean_ctor_set(v___x_5119_, 1, v___x_5118_);
lean_inc(v_name_5114_);
v___x_5120_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5120_, 0, v_name_5114_);
lean_ctor_set(v___x_5120_, 1, v___x_5119_);
v___x_5121_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__14(v_decl_4448_, v___x_4951_, v_cls_4625_, v___x_5056_, v___x_5060_, v___x_5120_, v___x_5060_, v_a_4450_, v_a_4451_);
v___y_4918_ = v___x_5040_;
v___y_4919_ = v_a_4946_;
v___y_4920_ = v___x_5121_;
goto v___jp_4917_;
}
}
default: 
{
lean_object* v___x_5123_; 
lean_dec_ref(v___f_5062_);
lean_del_object(v___x_4948_);
lean_inc(v_decl_4448_);
v___x_5123_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4(v_decl_4448_, v_cls_4625_, v_decl_4448_, v_a_4450_, v_a_4451_);
lean_dec(v_decl_4448_);
v___y_4918_ = v___x_5040_;
v___y_4919_ = v_a_4946_;
v___y_4920_ = v___x_5123_;
goto v___jp_4917_;
}
}
}
}
}
}
}
}
v___jp_4453_:
{
lean_object* v___x_4457_; lean_object* v___x_4459_; uint8_t v_isShared_4460_; uint8_t v_isSharedCheck_4464_; 
v___x_4457_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_4454_, v___y_4455_);
v_isSharedCheck_4464_ = !lean_is_exclusive(v___x_4457_);
if (v_isSharedCheck_4464_ == 0)
{
lean_object* v_unused_4465_; 
v_unused_4465_ = lean_ctor_get(v___x_4457_, 0);
lean_dec(v_unused_4465_);
v___x_4459_ = v___x_4457_;
v_isShared_4460_ = v_isSharedCheck_4464_;
goto v_resetjp_4458_;
}
else
{
lean_dec(v___x_4457_);
v___x_4459_ = lean_box(0);
v_isShared_4460_ = v_isSharedCheck_4464_;
goto v_resetjp_4458_;
}
v_resetjp_4458_:
{
lean_object* v___x_4462_; 
if (v_isShared_4460_ == 0)
{
lean_ctor_set_tag(v___x_4459_, 1);
lean_ctor_set(v___x_4459_, 0, v_a_4456_);
v___x_4462_ = v___x_4459_;
goto v_reusejp_4461_;
}
else
{
lean_object* v_reuseFailAlloc_4463_; 
v_reuseFailAlloc_4463_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4463_, 0, v_a_4456_);
v___x_4462_ = v_reuseFailAlloc_4463_;
goto v_reusejp_4461_;
}
v_reusejp_4461_:
{
return v___x_4462_;
}
}
}
v___jp_4466_:
{
lean_object* v___x_4470_; lean_object* v___x_4472_; uint8_t v_isShared_4473_; uint8_t v_isSharedCheck_4477_; 
v___x_4470_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_4468_, v___y_4467_);
v_isSharedCheck_4477_ = !lean_is_exclusive(v___x_4470_);
if (v_isSharedCheck_4477_ == 0)
{
lean_object* v_unused_4478_; 
v_unused_4478_ = lean_ctor_get(v___x_4470_, 0);
lean_dec(v_unused_4478_);
v___x_4472_ = v___x_4470_;
v_isShared_4473_ = v_isSharedCheck_4477_;
goto v_resetjp_4471_;
}
else
{
lean_dec(v___x_4470_);
v___x_4472_ = lean_box(0);
v_isShared_4473_ = v_isSharedCheck_4477_;
goto v_resetjp_4471_;
}
v_resetjp_4471_:
{
lean_object* v___x_4475_; 
if (v_isShared_4473_ == 0)
{
lean_ctor_set_tag(v___x_4472_, 1);
lean_ctor_set(v___x_4472_, 0, v_a_4469_);
v___x_4475_ = v___x_4472_;
goto v_reusejp_4474_;
}
else
{
lean_object* v_reuseFailAlloc_4476_; 
v_reuseFailAlloc_4476_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4476_, 0, v_a_4469_);
v___x_4475_ = v_reuseFailAlloc_4476_;
goto v_reusejp_4474_;
}
v_reusejp_4474_:
{
return v___x_4475_;
}
}
}
v___jp_4483_:
{
lean_object* v___x_4496_; 
lean_inc_ref(v___y_4492_);
v___x_4496_ = l_Lean_Environment_AddConstAsyncResult_commitConst(v___y_4487_, v___y_4492_, v___y_4489_, v___y_4495_);
if (lean_obj_tag(v___x_4496_) == 0)
{
lean_object* v___x_4497_; lean_object* v___x_4499_; uint8_t v_isShared_4500_; uint8_t v_isSharedCheck_4552_; 
lean_dec_ref_known(v___x_4496_, 1);
lean_dec(v___y_4493_);
lean_inc_ref(v___y_4488_);
v___x_4497_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_4488_, v___y_4484_);
v_isSharedCheck_4552_ = !lean_is_exclusive(v___x_4497_);
if (v_isSharedCheck_4552_ == 0)
{
lean_object* v_unused_4553_; 
v_unused_4553_ = lean_ctor_get(v___x_4497_, 0);
lean_dec(v_unused_4553_);
v___x_4499_ = v___x_4497_;
v_isShared_4500_ = v_isSharedCheck_4552_;
goto v_resetjp_4498_;
}
else
{
lean_dec(v___x_4497_);
v___x_4499_ = lean_box(0);
v_isShared_4500_ = v_isSharedCheck_4552_;
goto v_resetjp_4498_;
}
v_resetjp_4498_:
{
lean_object* v___x_4501_; lean_object* v___x_4502_; uint8_t v___x_4503_; 
v___x_4501_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_4486_);
v___x_4502_ = l_Lean_Elab_async;
v___x_4503_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v___x_4501_, v___x_4502_);
lean_dec_ref(v___x_4501_);
if (v___x_4503_ == 0)
{
lean_object* v___x_4504_; lean_object* v_r_4505_; 
lean_del_object(v___x_4499_);
lean_dec_ref(v___y_4494_);
lean_dec_ref(v___y_4490_);
v___x_4504_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_4492_, v___y_4484_);
lean_dec_ref(v___x_4504_);
v_r_4505_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_4448_, v___y_4486_, v___y_4484_);
if (lean_obj_tag(v_r_4505_) == 0)
{
lean_object* v_a_4506_; lean_object* v___x_4508_; uint8_t v_isShared_4509_; uint8_t v_isSharedCheck_4524_; 
v_a_4506_ = lean_ctor_get(v_r_4505_, 0);
v_isSharedCheck_4524_ = !lean_is_exclusive(v_r_4505_);
if (v_isSharedCheck_4524_ == 0)
{
v___x_4508_ = v_r_4505_;
v_isShared_4509_ = v_isSharedCheck_4524_;
goto v_resetjp_4507_;
}
else
{
lean_inc(v_a_4506_);
lean_dec(v_r_4505_);
v___x_4508_ = lean_box(0);
v_isShared_4509_ = v_isSharedCheck_4524_;
goto v_resetjp_4507_;
}
v_resetjp_4507_:
{
lean_object* v___x_4511_; 
lean_inc(v_a_4506_);
if (v_isShared_4509_ == 0)
{
lean_ctor_set_tag(v___x_4508_, 1);
v___x_4511_ = v___x_4508_;
goto v_reusejp_4510_;
}
else
{
lean_object* v_reuseFailAlloc_4523_; 
v_reuseFailAlloc_4523_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4523_, 0, v_a_4506_);
v___x_4511_ = v_reuseFailAlloc_4523_;
goto v_reusejp_4510_;
}
v_reusejp_4510_:
{
lean_object* v___x_4512_; 
v___x_4512_ = lean_apply_2(v___y_4491_, v___x_4511_, lean_box(0));
if (lean_obj_tag(v___x_4512_) == 0)
{
lean_object* v___x_4513_; lean_object* v___x_4515_; uint8_t v_isShared_4516_; uint8_t v_isSharedCheck_4520_; 
lean_dec_ref_known(v___x_4512_, 1);
v___x_4513_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_4488_, v___y_4484_);
v_isSharedCheck_4520_ = !lean_is_exclusive(v___x_4513_);
if (v_isSharedCheck_4520_ == 0)
{
lean_object* v_unused_4521_; 
v_unused_4521_ = lean_ctor_get(v___x_4513_, 0);
lean_dec(v_unused_4521_);
v___x_4515_ = v___x_4513_;
v_isShared_4516_ = v_isSharedCheck_4520_;
goto v_resetjp_4514_;
}
else
{
lean_dec(v___x_4513_);
v___x_4515_ = lean_box(0);
v_isShared_4516_ = v_isSharedCheck_4520_;
goto v_resetjp_4514_;
}
v_resetjp_4514_:
{
lean_object* v___x_4518_; 
if (v_isShared_4516_ == 0)
{
lean_ctor_set(v___x_4515_, 0, v_a_4506_);
v___x_4518_ = v___x_4515_;
goto v_reusejp_4517_;
}
else
{
lean_object* v_reuseFailAlloc_4519_; 
v_reuseFailAlloc_4519_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4519_, 0, v_a_4506_);
v___x_4518_ = v_reuseFailAlloc_4519_;
goto v_reusejp_4517_;
}
v_reusejp_4517_:
{
return v___x_4518_;
}
}
}
else
{
lean_object* v_a_4522_; 
lean_dec(v_a_4506_);
v_a_4522_ = lean_ctor_get(v___x_4512_, 0);
lean_inc(v_a_4522_);
lean_dec_ref_known(v___x_4512_, 1);
v___y_4467_ = v___y_4484_;
v___y_4468_ = v___y_4488_;
v_a_4469_ = v_a_4522_;
goto v___jp_4466_;
}
}
}
}
else
{
lean_object* v_a_4525_; lean_object* v___x_4526_; lean_object* v___x_4527_; 
v_a_4525_ = lean_ctor_get(v_r_4505_, 0);
lean_inc(v_a_4525_);
lean_dec_ref_known(v_r_4505_, 1);
v___x_4526_ = lean_box(0);
v___x_4527_ = lean_apply_2(v___y_4491_, v___x_4526_, lean_box(0));
if (lean_obj_tag(v___x_4527_) == 0)
{
lean_dec_ref_known(v___x_4527_, 1);
v___y_4467_ = v___y_4484_;
v___y_4468_ = v___y_4488_;
v_a_4469_ = v_a_4525_;
goto v___jp_4466_;
}
else
{
lean_object* v_a_4528_; 
lean_dec(v_a_4525_);
v_a_4528_ = lean_ctor_get(v___x_4527_, 0);
lean_inc(v_a_4528_);
lean_dec_ref_known(v___x_4527_, 1);
v___y_4467_ = v___y_4484_;
v___y_4468_ = v___y_4488_;
v_a_4469_ = v_a_4528_;
goto v___jp_4466_;
}
}
}
else
{
lean_object* v___x_4529_; lean_object* v___x_4531_; 
lean_dec_ref(v___y_4492_);
lean_dec_ref(v___y_4491_);
lean_dec_ref(v___y_4488_);
lean_dec(v_decl_4448_);
v___x_4529_ = l_IO_CancelToken_new();
if (v_isShared_4500_ == 0)
{
lean_ctor_set_tag(v___x_4499_, 1);
lean_ctor_set(v___x_4499_, 0, v___x_4529_);
v___x_4531_ = v___x_4499_;
goto v_reusejp_4530_;
}
else
{
lean_object* v_reuseFailAlloc_4551_; 
v_reuseFailAlloc_4551_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4551_, 0, v___x_4529_);
v___x_4531_ = v_reuseFailAlloc_4551_;
goto v_reusejp_4530_;
}
v_reusejp_4530_:
{
lean_object* v___x_4532_; lean_object* v___x_4533_; lean_object* v___x_4534_; lean_object* v___x_4535_; 
v___x_4532_ = lean_unsigned_to_nat(0u);
v___x_4533_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__1));
v___x_4534_ = l_Lean_Name_toString(v___x_4533_, v___y_4485_);
lean_inc_ref(v___x_4531_);
v___x_4535_ = l_Lean_Core_wrapAsyncAsSnapshot___redArg(v___y_4490_, v___x_4531_, v___x_4534_, v___y_4486_, v___y_4484_);
if (lean_obj_tag(v___x_4535_) == 0)
{
lean_object* v_a_4536_; lean_object* v_checked_4537_; lean_object* v___x_4538_; lean_object* v___x_4539_; lean_object* v___x_4540_; lean_object* v___x_4541_; lean_object* v___x_4542_; 
v_a_4536_ = lean_ctor_get(v___x_4535_, 0);
lean_inc(v_a_4536_);
lean_dec_ref_known(v___x_4535_, 1);
v_checked_4537_ = lean_ctor_get(v___y_4494_, 2);
lean_inc_ref(v_checked_4537_);
lean_dec_ref(v___y_4494_);
v___x_4538_ = lean_io_map_task(v_a_4536_, v_checked_4537_, v___x_4532_, v_hasTrace_4482_);
v___x_4539_ = lean_box(0);
v___x_4540_ = lean_box(2);
v___x_4541_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_4541_, 0, v___x_4539_);
lean_ctor_set(v___x_4541_, 1, v___x_4540_);
lean_ctor_set(v___x_4541_, 2, v___x_4531_);
lean_ctor_set(v___x_4541_, 3, v___x_4538_);
v___x_4542_ = l_Lean_Core_logSnapshotTask___redArg(v___x_4541_, v___y_4484_);
return v___x_4542_;
}
else
{
lean_object* v_a_4543_; lean_object* v___x_4545_; uint8_t v_isShared_4546_; uint8_t v_isSharedCheck_4550_; 
lean_dec_ref(v___x_4531_);
lean_dec_ref(v___y_4494_);
v_a_4543_ = lean_ctor_get(v___x_4535_, 0);
v_isSharedCheck_4550_ = !lean_is_exclusive(v___x_4535_);
if (v_isSharedCheck_4550_ == 0)
{
v___x_4545_ = v___x_4535_;
v_isShared_4546_ = v_isSharedCheck_4550_;
goto v_resetjp_4544_;
}
else
{
lean_inc(v_a_4543_);
lean_dec(v___x_4535_);
v___x_4545_ = lean_box(0);
v_isShared_4546_ = v_isSharedCheck_4550_;
goto v_resetjp_4544_;
}
v_resetjp_4544_:
{
lean_object* v___x_4548_; 
if (v_isShared_4546_ == 0)
{
v___x_4548_ = v___x_4545_;
goto v_reusejp_4547_;
}
else
{
lean_object* v_reuseFailAlloc_4549_; 
v_reuseFailAlloc_4549_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4549_, 0, v_a_4543_);
v___x_4548_ = v_reuseFailAlloc_4549_;
goto v_reusejp_4547_;
}
v_reusejp_4547_:
{
return v___x_4548_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_4554_; lean_object* v___x_4556_; uint8_t v_isShared_4557_; uint8_t v_isSharedCheck_4565_; 
lean_dec_ref(v___y_4494_);
lean_dec_ref(v___y_4492_);
lean_dec_ref(v___y_4491_);
lean_dec_ref(v___y_4490_);
lean_dec_ref(v___y_4488_);
lean_dec(v_decl_4448_);
v_a_4554_ = lean_ctor_get(v___x_4496_, 0);
v_isSharedCheck_4565_ = !lean_is_exclusive(v___x_4496_);
if (v_isSharedCheck_4565_ == 0)
{
v___x_4556_ = v___x_4496_;
v_isShared_4557_ = v_isSharedCheck_4565_;
goto v_resetjp_4555_;
}
else
{
lean_inc(v_a_4554_);
lean_dec(v___x_4496_);
v___x_4556_ = lean_box(0);
v_isShared_4557_ = v_isSharedCheck_4565_;
goto v_resetjp_4555_;
}
v_resetjp_4555_:
{
lean_object* v___x_4558_; lean_object* v___x_4559_; lean_object* v___x_4560_; lean_object* v___x_4561_; lean_object* v___x_4563_; 
v___x_4558_ = lean_io_error_to_string(v_a_4554_);
v___x_4559_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4559_, 0, v___x_4558_);
v___x_4560_ = l_Lean_MessageData_ofFormat(v___x_4559_);
v___x_4561_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4561_, 0, v___y_4493_);
lean_ctor_set(v___x_4561_, 1, v___x_4560_);
if (v_isShared_4557_ == 0)
{
lean_ctor_set(v___x_4556_, 0, v___x_4561_);
v___x_4563_ = v___x_4556_;
goto v_reusejp_4562_;
}
else
{
lean_object* v_reuseFailAlloc_4564_; 
v_reuseFailAlloc_4564_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4564_, 0, v___x_4561_);
v___x_4563_ = v_reuseFailAlloc_4564_;
goto v_reusejp_4562_;
}
v_reusejp_4562_:
{
return v___x_4563_;
}
}
}
}
v___jp_4566_:
{
lean_object* v_ref_4575_; uint8_t v___x_4576_; lean_object* v___x_4577_; 
v_ref_4575_ = lean_ctor_get(v___y_4570_, 2);
v___x_4576_ = 1;
lean_inc_ref(v___y_4573_);
v___x_4577_ = l_Lean_Environment_addConstAsync(v___y_4573_, v___y_4571_, v___y_4572_, v___y_4574_, v_hasTrace_4482_, v___x_4576_);
if (lean_obj_tag(v___x_4577_) == 0)
{
lean_object* v_a_4578_; lean_object* v_mainEnv_4579_; lean_object* v_asyncEnv_4580_; lean_object* v___f_4581_; lean_object* v___f_4582_; lean_object* v___x_4583_; 
v_a_4578_ = lean_ctor_get(v___x_4577_, 0);
lean_inc_n(v_a_4578_, 3);
lean_dec_ref_known(v___x_4577_, 1);
v_mainEnv_4579_ = lean_ctor_get(v_a_4578_, 0);
lean_inc_ref(v_mainEnv_4579_);
v_asyncEnv_4580_ = lean_ctor_get(v_a_4578_, 1);
lean_inc_ref_n(v_asyncEnv_4580_, 2);
lean_inc(v_ref_4575_);
lean_inc(v___y_4568_);
v___f_4581_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__0___boxed), 5, 3);
lean_closure_set(v___f_4581_, 0, v___y_4568_);
lean_closure_set(v___f_4581_, 1, v_a_4578_);
lean_closure_set(v___f_4581_, 2, v_ref_4575_);
lean_inc(v_decl_4448_);
v___f_4582_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__2___boxed), 7, 3);
lean_closure_set(v___f_4582_, 0, v_a_4578_);
lean_closure_set(v___f_4582_, 1, v_asyncEnv_4580_);
lean_closure_set(v___f_4582_, 2, v_decl_4448_);
v___x_4583_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4583_, 0, v___y_4569_);
if (lean_obj_tag(v___y_4567_) == 0)
{
lean_inc(v_ref_4575_);
lean_inc_ref(v___x_4583_);
v___y_4484_ = v___y_4568_;
v___y_4485_ = v___x_4576_;
v___y_4486_ = v___y_4570_;
v___y_4487_ = v_a_4578_;
v___y_4488_ = v_mainEnv_4579_;
v___y_4489_ = v___x_4583_;
v___y_4490_ = v___f_4582_;
v___y_4491_ = v___f_4581_;
v___y_4492_ = v_asyncEnv_4580_;
v___y_4493_ = v_ref_4575_;
v___y_4494_ = v___y_4573_;
v___y_4495_ = v___x_4583_;
goto v___jp_4483_;
}
else
{
lean_inc(v_ref_4575_);
v___y_4484_ = v___y_4568_;
v___y_4485_ = v___x_4576_;
v___y_4486_ = v___y_4570_;
v___y_4487_ = v_a_4578_;
v___y_4488_ = v_mainEnv_4579_;
v___y_4489_ = v___x_4583_;
v___y_4490_ = v___f_4582_;
v___y_4491_ = v___f_4581_;
v___y_4492_ = v_asyncEnv_4580_;
v___y_4493_ = v_ref_4575_;
v___y_4494_ = v___y_4573_;
v___y_4495_ = v___y_4567_;
goto v___jp_4483_;
}
}
else
{
lean_object* v_a_4584_; lean_object* v___x_4586_; uint8_t v_isShared_4587_; uint8_t v_isSharedCheck_4595_; 
lean_dec_ref(v___y_4573_);
lean_dec_ref(v___y_4569_);
lean_dec(v___y_4567_);
lean_dec(v_decl_4448_);
v_a_4584_ = lean_ctor_get(v___x_4577_, 0);
v_isSharedCheck_4595_ = !lean_is_exclusive(v___x_4577_);
if (v_isSharedCheck_4595_ == 0)
{
v___x_4586_ = v___x_4577_;
v_isShared_4587_ = v_isSharedCheck_4595_;
goto v_resetjp_4585_;
}
else
{
lean_inc(v_a_4584_);
lean_dec(v___x_4577_);
v___x_4586_ = lean_box(0);
v_isShared_4587_ = v_isSharedCheck_4595_;
goto v_resetjp_4585_;
}
v_resetjp_4585_:
{
lean_object* v___x_4588_; lean_object* v___x_4589_; lean_object* v___x_4590_; lean_object* v___x_4591_; lean_object* v___x_4593_; 
v___x_4588_ = lean_io_error_to_string(v_a_4584_);
v___x_4589_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4589_, 0, v___x_4588_);
v___x_4590_ = l_Lean_MessageData_ofFormat(v___x_4589_);
lean_inc(v_ref_4575_);
v___x_4591_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4591_, 0, v_ref_4575_);
lean_ctor_set(v___x_4591_, 1, v___x_4590_);
if (v_isShared_4587_ == 0)
{
lean_ctor_set(v___x_4586_, 0, v___x_4591_);
v___x_4593_ = v___x_4586_;
goto v_reusejp_4592_;
}
else
{
lean_object* v_reuseFailAlloc_4594_; 
v_reuseFailAlloc_4594_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4594_, 0, v___x_4591_);
v___x_4593_ = v_reuseFailAlloc_4594_;
goto v_reusejp_4592_;
}
v_reusejp_4592_:
{
return v___x_4593_;
}
}
}
}
v___jp_4596_:
{
lean_object* v___x_4603_; 
v___x_4603_ = lean_st_ref_get(v___y_4602_);
if (lean_obj_tag(v_exportedInfo_x3f_4600_) == 0)
{
lean_object* v_env_4604_; lean_object* v___x_4605_; 
v_env_4604_ = lean_ctor_get(v___x_4603_, 0);
lean_inc_ref(v_env_4604_);
lean_dec(v___x_4603_);
v___x_4605_ = lean_box(0);
v___y_4567_ = v_exportedInfo_x3f_4600_;
v___y_4568_ = v___y_4602_;
v___y_4569_ = v___y_4597_;
v___y_4570_ = v___y_4601_;
v___y_4571_ = v___y_4598_;
v___y_4572_ = v___y_4599_;
v___y_4573_ = v_env_4604_;
v___y_4574_ = v___x_4605_;
goto v___jp_4566_;
}
else
{
lean_object* v_env_4606_; lean_object* v_val_4607_; uint8_t v___x_4608_; lean_object* v___x_4609_; lean_object* v___x_4610_; 
v_env_4606_ = lean_ctor_get(v___x_4603_, 0);
lean_inc_ref(v_env_4606_);
lean_dec(v___x_4603_);
v_val_4607_ = lean_ctor_get(v_exportedInfo_x3f_4600_, 0);
v___x_4608_ = l_Lean_ConstantKind_ofConstantInfo(v_val_4607_);
v___x_4609_ = lean_box(v___x_4608_);
v___x_4610_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4610_, 0, v___x_4609_);
v___y_4567_ = v_exportedInfo_x3f_4600_;
v___y_4568_ = v___y_4602_;
v___y_4569_ = v___y_4597_;
v___y_4570_ = v___y_4601_;
v___y_4571_ = v___y_4598_;
v___y_4572_ = v___y_4599_;
v___y_4573_ = v_env_4606_;
v___y_4574_ = v___x_4610_;
goto v___jp_4566_;
}
}
v___jp_4611_:
{
lean_object* v___x_4617_; 
lean_inc_ref(v___y_4612_);
v___x_4617_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4617_, 0, v___y_4612_);
v___y_4597_ = v___y_4612_;
v___y_4598_ = v___y_4613_;
v___y_4599_ = v___y_4614_;
v_exportedInfo_x3f_4600_ = v___x_4617_;
v___y_4601_ = v___y_4615_;
v___y_4602_ = v___y_4616_;
goto v___jp_4596_;
}
v___jp_4618_:
{
lean_object* v___x_4624_; 
lean_inc_ref(v___y_4619_);
v___x_4624_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4624_, 0, v___y_4619_);
v___y_4597_ = v___y_4619_;
v___y_4598_ = v___y_4620_;
v___y_4599_ = v___y_4621_;
v_exportedInfo_x3f_4600_ = v___x_4624_;
v___y_4601_ = v___y_4622_;
v___y_4602_ = v___y_4623_;
goto v___jp_4596_;
}
v___jp_4626_:
{
lean_object* v___x_4631_; uint8_t v___x_4632_; 
v___x_4631_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0, &l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0);
v___x_4632_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4629_, v_options_4628_, v___x_4631_);
if (v___x_4632_ == 0)
{
lean_object* v___x_4633_; 
v___x_4633_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_4448_, v___y_4627_, v___y_4630_);
return v___x_4633_;
}
else
{
lean_object* v___x_4634_; lean_object* v___x_4635_; 
v___x_4634_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4___closed__1, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4___closed__1_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4___closed__1);
v___x_4635_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4625_, v___x_4634_, v___y_4627_, v___y_4630_);
if (lean_obj_tag(v___x_4635_) == 0)
{
lean_object* v___x_4636_; 
lean_dec_ref_known(v___x_4635_, 1);
v___x_4636_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_4448_, v___y_4627_, v___y_4630_);
return v___x_4636_;
}
else
{
lean_dec(v_decl_4448_);
return v___x_4635_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___boxed(lean_object* v_decl_5497_, lean_object* v_forceExpose_5498_, lean_object* v_a_5499_, lean_object* v_a_5500_, lean_object* v_a_5501_){
_start:
{
uint8_t v_forceExpose_boxed_5502_; lean_object* v_res_5503_; 
v_forceExpose_boxed_5502_ = lean_unbox(v_forceExpose_5498_);
v_res_5503_ = l___private_Lean_AddDecl_0__Lean_addDeclCore(v_decl_5497_, v_forceExpose_boxed_5502_, v_a_5499_, v_a_5500_);
lean_dec(v_a_5500_);
lean_dec_ref(v_a_5499_);
return v_res_5503_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3(lean_object* v_opt_5504_, lean_object* v___y_5505_, lean_object* v___y_5506_){
_start:
{
lean_object* v___x_5508_; 
v___x_5508_ = l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3___redArg(v_opt_5504_, v___y_5505_);
return v___x_5508_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3___boxed(lean_object* v_opt_5509_, lean_object* v___y_5510_, lean_object* v___y_5511_, lean_object* v___y_5512_){
_start:
{
lean_object* v_res_5513_; 
v_res_5513_ = l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3(v_opt_5509_, v___y_5510_, v___y_5511_);
lean_dec(v___y_5511_);
lean_dec_ref(v___y_5510_);
lean_dec_ref(v_opt_5509_);
return v_res_5513_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_addDecl_spec__0(lean_object* v_x_5514_, lean_object* v_x_5515_, lean_object* v___y_5516_, lean_object* v___y_5517_){
_start:
{
if (lean_obj_tag(v_x_5514_) == 0)
{
lean_object* v___x_5519_; lean_object* v___x_5520_; 
v___x_5519_ = l_List_reverse___redArg(v_x_5515_);
v___x_5520_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5520_, 0, v___x_5519_);
return v___x_5520_;
}
else
{
lean_object* v_head_5521_; lean_object* v_tail_5522_; lean_object* v___x_5524_; uint8_t v_isShared_5525_; uint8_t v_isSharedCheck_5540_; 
v_head_5521_ = lean_ctor_get(v_x_5514_, 0);
v_tail_5522_ = lean_ctor_get(v_x_5514_, 1);
v_isSharedCheck_5540_ = !lean_is_exclusive(v_x_5514_);
if (v_isSharedCheck_5540_ == 0)
{
v___x_5524_ = v_x_5514_;
v_isShared_5525_ = v_isSharedCheck_5540_;
goto v_resetjp_5523_;
}
else
{
lean_inc(v_tail_5522_);
lean_inc(v_head_5521_);
lean_dec(v_x_5514_);
v___x_5524_ = lean_box(0);
v_isShared_5525_ = v_isSharedCheck_5540_;
goto v_resetjp_5523_;
}
v_resetjp_5523_:
{
lean_object* v___x_5526_; 
v___x_5526_ = l_Lean_snapshotEnvLinterOptions(v_head_5521_, v___y_5516_, v___y_5517_);
if (lean_obj_tag(v___x_5526_) == 0)
{
lean_object* v_a_5527_; lean_object* v___x_5529_; 
v_a_5527_ = lean_ctor_get(v___x_5526_, 0);
lean_inc(v_a_5527_);
lean_dec_ref_known(v___x_5526_, 1);
if (v_isShared_5525_ == 0)
{
lean_ctor_set(v___x_5524_, 1, v_x_5515_);
lean_ctor_set(v___x_5524_, 0, v_a_5527_);
v___x_5529_ = v___x_5524_;
goto v_reusejp_5528_;
}
else
{
lean_object* v_reuseFailAlloc_5531_; 
v_reuseFailAlloc_5531_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5531_, 0, v_a_5527_);
lean_ctor_set(v_reuseFailAlloc_5531_, 1, v_x_5515_);
v___x_5529_ = v_reuseFailAlloc_5531_;
goto v_reusejp_5528_;
}
v_reusejp_5528_:
{
v_x_5514_ = v_tail_5522_;
v_x_5515_ = v___x_5529_;
goto _start;
}
}
else
{
lean_object* v_a_5532_; lean_object* v___x_5534_; uint8_t v_isShared_5535_; uint8_t v_isSharedCheck_5539_; 
lean_del_object(v___x_5524_);
lean_dec(v_tail_5522_);
lean_dec(v_x_5515_);
v_a_5532_ = lean_ctor_get(v___x_5526_, 0);
v_isSharedCheck_5539_ = !lean_is_exclusive(v___x_5526_);
if (v_isSharedCheck_5539_ == 0)
{
v___x_5534_ = v___x_5526_;
v_isShared_5535_ = v_isSharedCheck_5539_;
goto v_resetjp_5533_;
}
else
{
lean_inc(v_a_5532_);
lean_dec(v___x_5526_);
v___x_5534_ = lean_box(0);
v_isShared_5535_ = v_isSharedCheck_5539_;
goto v_resetjp_5533_;
}
v_resetjp_5533_:
{
lean_object* v___x_5537_; 
if (v_isShared_5535_ == 0)
{
v___x_5537_ = v___x_5534_;
goto v_reusejp_5536_;
}
else
{
lean_object* v_reuseFailAlloc_5538_; 
v_reuseFailAlloc_5538_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5538_, 0, v_a_5532_);
v___x_5537_ = v_reuseFailAlloc_5538_;
goto v_reusejp_5536_;
}
v_reusejp_5536_:
{
return v___x_5537_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_addDecl_spec__0___boxed(lean_object* v_x_5541_, lean_object* v_x_5542_, lean_object* v___y_5543_, lean_object* v___y_5544_, lean_object* v___y_5545_){
_start:
{
lean_object* v_res_5546_; 
v_res_5546_ = l_List_mapM_loop___at___00Lean_addDecl_spec__0(v_x_5541_, v_x_5542_, v___y_5543_, v___y_5544_);
lean_dec(v___y_5544_);
lean_dec_ref(v___y_5543_);
return v_res_5546_;
}
}
LEAN_EXPORT lean_object* l_Lean_addDecl(lean_object* v_decl_5547_, uint8_t v_forceExpose_5548_, lean_object* v_a_5549_, lean_object* v_a_5550_){
_start:
{
lean_object* v___x_5552_; 
lean_inc(v_decl_5547_);
v___x_5552_ = l___private_Lean_AddDecl_0__Lean_addDeclCore(v_decl_5547_, v_forceExpose_5548_, v_a_5549_, v_a_5550_);
if (lean_obj_tag(v___x_5552_) == 0)
{
lean_object* v___x_5553_; lean_object* v___x_5554_; lean_object* v___x_5555_; lean_object* v___x_5556_; 
lean_dec_ref_known(v___x_5552_, 1);
v___x_5553_ = l_Lean_Declaration_getTopLevelNames(v_decl_5547_);
v___x_5554_ = lean_box(0);
v___x_5555_ = lean_box(0);
v___x_5556_ = l_List_mapM_loop___at___00Lean_addDecl_spec__0(v___x_5553_, v___x_5554_, v_a_5549_, v_a_5550_);
if (lean_obj_tag(v___x_5556_) == 0)
{
lean_object* v___x_5558_; uint8_t v_isShared_5559_; uint8_t v_isSharedCheck_5563_; 
v_isSharedCheck_5563_ = !lean_is_exclusive(v___x_5556_);
if (v_isSharedCheck_5563_ == 0)
{
lean_object* v_unused_5564_; 
v_unused_5564_ = lean_ctor_get(v___x_5556_, 0);
lean_dec(v_unused_5564_);
v___x_5558_ = v___x_5556_;
v_isShared_5559_ = v_isSharedCheck_5563_;
goto v_resetjp_5557_;
}
else
{
lean_dec(v___x_5556_);
v___x_5558_ = lean_box(0);
v_isShared_5559_ = v_isSharedCheck_5563_;
goto v_resetjp_5557_;
}
v_resetjp_5557_:
{
lean_object* v___x_5561_; 
if (v_isShared_5559_ == 0)
{
lean_ctor_set(v___x_5558_, 0, v___x_5555_);
v___x_5561_ = v___x_5558_;
goto v_reusejp_5560_;
}
else
{
lean_object* v_reuseFailAlloc_5562_; 
v_reuseFailAlloc_5562_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5562_, 0, v___x_5555_);
v___x_5561_ = v_reuseFailAlloc_5562_;
goto v_reusejp_5560_;
}
v_reusejp_5560_:
{
return v___x_5561_;
}
}
}
else
{
lean_object* v_a_5565_; lean_object* v___x_5567_; uint8_t v_isShared_5568_; uint8_t v_isSharedCheck_5572_; 
v_a_5565_ = lean_ctor_get(v___x_5556_, 0);
v_isSharedCheck_5572_ = !lean_is_exclusive(v___x_5556_);
if (v_isSharedCheck_5572_ == 0)
{
v___x_5567_ = v___x_5556_;
v_isShared_5568_ = v_isSharedCheck_5572_;
goto v_resetjp_5566_;
}
else
{
lean_inc(v_a_5565_);
lean_dec(v___x_5556_);
v___x_5567_ = lean_box(0);
v_isShared_5568_ = v_isSharedCheck_5572_;
goto v_resetjp_5566_;
}
v_resetjp_5566_:
{
lean_object* v___x_5570_; 
if (v_isShared_5568_ == 0)
{
v___x_5570_ = v___x_5567_;
goto v_reusejp_5569_;
}
else
{
lean_object* v_reuseFailAlloc_5571_; 
v_reuseFailAlloc_5571_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5571_, 0, v_a_5565_);
v___x_5570_ = v_reuseFailAlloc_5571_;
goto v_reusejp_5569_;
}
v_reusejp_5569_:
{
return v___x_5570_;
}
}
}
}
else
{
lean_dec(v_decl_5547_);
return v___x_5552_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_addDecl___boxed(lean_object* v_decl_5573_, lean_object* v_forceExpose_5574_, lean_object* v_a_5575_, lean_object* v_a_5576_, lean_object* v_a_5577_){
_start:
{
uint8_t v_forceExpose_boxed_5578_; lean_object* v_res_5579_; 
v_forceExpose_boxed_5578_ = lean_unbox(v_forceExpose_5574_);
v_res_5579_ = l_Lean_addDecl(v_decl_5573_, v_forceExpose_boxed_5578_, v_a_5575_, v_a_5576_);
lean_dec(v_a_5576_);
lean_dec_ref(v_a_5575_);
return v_res_5579_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_addAndCompile_spec__0___redArg(lean_object* v_as_x27_5580_, lean_object* v_b_5581_, lean_object* v___y_5582_){
_start:
{
if (lean_obj_tag(v_as_x27_5580_) == 0)
{
lean_object* v___x_5584_; 
v___x_5584_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5584_, 0, v_b_5581_);
return v___x_5584_;
}
else
{
lean_object* v_head_5585_; lean_object* v_tail_5586_; lean_object* v___x_5587_; lean_object* v___x_5588_; lean_object* v_env_5589_; lean_object* v_nextMacroScope_5590_; lean_object* v_ngen_5591_; lean_object* v_auxDeclNGen_5592_; lean_object* v_traceState_5593_; lean_object* v_recordedDeps_5594_; lean_object* v_messages_5595_; lean_object* v_infoState_5596_; lean_object* v_snapshotTasks_5597_; lean_object* v___x_5599_; uint8_t v_isShared_5600_; uint8_t v_isSharedCheck_5608_; 
v_head_5585_ = lean_ctor_get(v_as_x27_5580_, 0);
v_tail_5586_ = lean_ctor_get(v_as_x27_5580_, 1);
v___x_5587_ = lean_box(0);
v___x_5588_ = lean_st_ref_take(v___y_5582_);
v_env_5589_ = lean_ctor_get(v___x_5588_, 0);
v_nextMacroScope_5590_ = lean_ctor_get(v___x_5588_, 1);
v_ngen_5591_ = lean_ctor_get(v___x_5588_, 2);
v_auxDeclNGen_5592_ = lean_ctor_get(v___x_5588_, 3);
v_traceState_5593_ = lean_ctor_get(v___x_5588_, 4);
v_recordedDeps_5594_ = lean_ctor_get(v___x_5588_, 6);
v_messages_5595_ = lean_ctor_get(v___x_5588_, 7);
v_infoState_5596_ = lean_ctor_get(v___x_5588_, 8);
v_snapshotTasks_5597_ = lean_ctor_get(v___x_5588_, 9);
v_isSharedCheck_5608_ = !lean_is_exclusive(v___x_5588_);
if (v_isSharedCheck_5608_ == 0)
{
lean_object* v_unused_5609_; 
v_unused_5609_ = lean_ctor_get(v___x_5588_, 5);
lean_dec(v_unused_5609_);
v___x_5599_ = v___x_5588_;
v_isShared_5600_ = v_isSharedCheck_5608_;
goto v_resetjp_5598_;
}
else
{
lean_inc(v_snapshotTasks_5597_);
lean_inc(v_infoState_5596_);
lean_inc(v_messages_5595_);
lean_inc(v_recordedDeps_5594_);
lean_inc(v_traceState_5593_);
lean_inc(v_auxDeclNGen_5592_);
lean_inc(v_ngen_5591_);
lean_inc(v_nextMacroScope_5590_);
lean_inc(v_env_5589_);
lean_dec(v___x_5588_);
v___x_5599_ = lean_box(0);
v_isShared_5600_ = v_isSharedCheck_5608_;
goto v_resetjp_5598_;
}
v_resetjp_5598_:
{
lean_object* v___x_5601_; lean_object* v___x_5602_; lean_object* v___x_5604_; 
lean_inc(v_head_5585_);
v___x_5601_ = l_Lean_markMeta(v_env_5589_, v_head_5585_);
v___x_5602_ = lean_obj_once(&l_Lean_snapshotEnvLinterOptions___closed__2, &l_Lean_snapshotEnvLinterOptions___closed__2_once, _init_l_Lean_snapshotEnvLinterOptions___closed__2);
if (v_isShared_5600_ == 0)
{
lean_ctor_set(v___x_5599_, 5, v___x_5602_);
lean_ctor_set(v___x_5599_, 0, v___x_5601_);
v___x_5604_ = v___x_5599_;
goto v_reusejp_5603_;
}
else
{
lean_object* v_reuseFailAlloc_5607_; 
v_reuseFailAlloc_5607_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_5607_, 0, v___x_5601_);
lean_ctor_set(v_reuseFailAlloc_5607_, 1, v_nextMacroScope_5590_);
lean_ctor_set(v_reuseFailAlloc_5607_, 2, v_ngen_5591_);
lean_ctor_set(v_reuseFailAlloc_5607_, 3, v_auxDeclNGen_5592_);
lean_ctor_set(v_reuseFailAlloc_5607_, 4, v_traceState_5593_);
lean_ctor_set(v_reuseFailAlloc_5607_, 5, v___x_5602_);
lean_ctor_set(v_reuseFailAlloc_5607_, 6, v_recordedDeps_5594_);
lean_ctor_set(v_reuseFailAlloc_5607_, 7, v_messages_5595_);
lean_ctor_set(v_reuseFailAlloc_5607_, 8, v_infoState_5596_);
lean_ctor_set(v_reuseFailAlloc_5607_, 9, v_snapshotTasks_5597_);
v___x_5604_ = v_reuseFailAlloc_5607_;
goto v_reusejp_5603_;
}
v_reusejp_5603_:
{
lean_object* v___x_5605_; 
v___x_5605_ = lean_st_ref_put(v___y_5582_, v___x_5604_);
v_as_x27_5580_ = v_tail_5586_;
v_b_5581_ = v___x_5587_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_addAndCompile_spec__0___redArg___boxed(lean_object* v_as_x27_5610_, lean_object* v_b_5611_, lean_object* v___y_5612_, lean_object* v___y_5613_){
_start:
{
lean_object* v_res_5614_; 
v_res_5614_ = l_List_forIn_x27_loop___at___00Lean_addAndCompile_spec__0___redArg(v_as_x27_5610_, v_b_5611_, v___y_5612_);
lean_dec(v___y_5612_);
lean_dec(v_as_x27_5610_);
return v_res_5614_;
}
}
LEAN_EXPORT lean_object* l_Lean_addAndCompile(lean_object* v_decl_5615_, uint8_t v_logCompileErrors_5616_, uint8_t v_markMeta_5617_, lean_object* v_a_5618_, lean_object* v_a_5619_){
_start:
{
uint8_t v___x_5621_; lean_object* v___x_5622_; 
v___x_5621_ = 0;
lean_inc(v_decl_5615_);
v___x_5622_ = l_Lean_addDecl(v_decl_5615_, v___x_5621_, v_a_5618_, v_a_5619_);
if (lean_obj_tag(v___x_5622_) == 0)
{
lean_dec_ref_known(v___x_5622_, 1);
if (v_markMeta_5617_ == 0)
{
lean_object* v___x_5623_; 
v___x_5623_ = l_Lean_compileDecl(v_decl_5615_, v_logCompileErrors_5616_, v_a_5618_, v_a_5619_);
return v___x_5623_;
}
else
{
lean_object* v___x_5624_; lean_object* v___x_5625_; lean_object* v___x_5626_; lean_object* v___x_5627_; 
lean_inc(v_decl_5615_);
v___x_5624_ = l_Lean_Declaration_getNames(v_decl_5615_);
v___x_5625_ = lean_box(0);
v___x_5626_ = l_List_forIn_x27_loop___at___00Lean_addAndCompile_spec__0___redArg(v___x_5624_, v___x_5625_, v_a_5619_);
lean_dec(v___x_5624_);
lean_dec_ref(v___x_5626_);
v___x_5627_ = l_Lean_compileDecl(v_decl_5615_, v_logCompileErrors_5616_, v_a_5618_, v_a_5619_);
return v___x_5627_;
}
}
else
{
lean_dec(v_decl_5615_);
return v___x_5622_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_addAndCompile___boxed(lean_object* v_decl_5628_, lean_object* v_logCompileErrors_5629_, lean_object* v_markMeta_5630_, lean_object* v_a_5631_, lean_object* v_a_5632_, lean_object* v_a_5633_){
_start:
{
uint8_t v_logCompileErrors_boxed_5634_; uint8_t v_markMeta_boxed_5635_; lean_object* v_res_5636_; 
v_logCompileErrors_boxed_5634_ = lean_unbox(v_logCompileErrors_5629_);
v_markMeta_boxed_5635_ = lean_unbox(v_markMeta_5630_);
v_res_5636_ = l_Lean_addAndCompile(v_decl_5628_, v_logCompileErrors_boxed_5634_, v_markMeta_boxed_5635_, v_a_5631_, v_a_5632_);
lean_dec(v_a_5632_);
lean_dec_ref(v_a_5631_);
return v_res_5636_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_addAndCompile_spec__0(lean_object* v_as_5637_, lean_object* v_as_x27_5638_, lean_object* v_b_5639_, lean_object* v_a_5640_, lean_object* v___y_5641_, lean_object* v___y_5642_){
_start:
{
lean_object* v___x_5644_; 
v___x_5644_ = l_List_forIn_x27_loop___at___00Lean_addAndCompile_spec__0___redArg(v_as_x27_5638_, v_b_5639_, v___y_5642_);
return v___x_5644_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_addAndCompile_spec__0___boxed(lean_object* v_as_5645_, lean_object* v_as_x27_5646_, lean_object* v_b_5647_, lean_object* v_a_5648_, lean_object* v___y_5649_, lean_object* v___y_5650_, lean_object* v___y_5651_){
_start:
{
lean_object* v_res_5652_; 
v_res_5652_ = l_List_forIn_x27_loop___at___00Lean_addAndCompile_spec__0(v_as_5645_, v_as_x27_5646_, v_b_5647_, v_a_5648_, v___y_5649_, v___y_5650_);
lean_dec(v___y_5650_);
lean_dec_ref(v___y_5649_);
lean_dec(v_as_x27_5646_);
lean_dec(v_as_5645_);
return v_res_5652_;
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
