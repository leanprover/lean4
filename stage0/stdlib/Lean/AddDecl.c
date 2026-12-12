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
lean_object* l_Lean_Expr_getSorry_x3f(lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* l_ST_Prim_mkRef___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_ST_Prim_Ref_get___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_expr_instantiate_rev(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_warnIfUsesSorry___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_warnIfUsesSorry___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__11_spec__19_spec__20_spec__24___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__11_spec__19_spec__20___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__11_spec__19___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__11_spec__18___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__11_spec__18___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__11_spec__20___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__11___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__12_spec__22_spec__24___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__12_spec__22_spec__24___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__12_spec__22_spec__24___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__12_spec__22_spec__24___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__12_spec__22___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__12_spec__22(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__12_spec__22___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__12_spec__22___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__12___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__12___closed__0 = (const lean_object*)&l_Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__12___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__13_spec__24___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__13_spec__24(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__13_spec__24___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__13_spec__24___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__14_spec__26_spec__29___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__14_spec__26_spec__29___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__14_spec__26___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__14_spec__26(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__14_spec__26___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__14_spec__26___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__10_spec__16___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__10_spec__16___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__10___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__10___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4___closed__0;
static lean_once_cell_t l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4___closed__1;
static lean_once_cell_t l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4___closed__2;
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__4_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__4_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__4_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__4_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__4_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1_spec__1___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1_spec__1___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1_spec__1___redArg___boxed(lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_warnIfUsesSorry_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_warnIfUsesSorry_spec__4___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_warnIfUsesSorry_spec__4___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_warnIfUsesSorry_spec__4(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_warnIfUsesSorry_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11_spec__14___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11_spec__14___closed__0;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11_spec__14___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11_spec__14___closed__1;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11_spec__14___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11_spec__14___closed__2;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11_spec__14___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11_spec__14___closed__3;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11_spec__14___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11_spec__14___closed__4;
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11_spec__14(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11___lam__0___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11___lam__0___closed__0_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11___lam__0___closed__1 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11___lam__0___closed__1_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "unsolvedGoals"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11___lam__0___closed__2 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11___lam__0___closed__2_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "synthPlaceholder"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11___lam__0___closed__3 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11___lam__0___closed__3_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lean"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11___lam__0___closed__4 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11___lam__0___closed__4_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "inductionWithNoAlts"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11___lam__0___closed__5 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11___lam__0___closed__5_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "_namedError"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11___lam__0___closed__6 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11___lam__0___closed__6_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11___lam__0___closed__7 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11___lam__0___closed__7_value;
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11___lam__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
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
static const lean_string_object l_Lean_warnIfUsesSorry___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "hasSorry"};
static const lean_object* l_Lean_warnIfUsesSorry___closed__11 = (const lean_object*)&l_Lean_warnIfUsesSorry___closed__11_value;
static const lean_ctor_object l_Lean_warnIfUsesSorry___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_warnIfUsesSorry___closed__11_value),LEAN_SCALAR_PTR_LITERAL(111, 250, 94, 52, 248, 92, 138, 251)}};
static const lean_object* l_Lean_warnIfUsesSorry___closed__12 = (const lean_object*)&l_Lean_warnIfUsesSorry___closed__12_value;
static const lean_string_object l_Lean_warnIfUsesSorry___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "declaration uses `"};
static const lean_object* l_Lean_warnIfUsesSorry___closed__13 = (const lean_object*)&l_Lean_warnIfUsesSorry___closed__13_value;
static lean_once_cell_t l_Lean_warnIfUsesSorry___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_warnIfUsesSorry___closed__14;
static const lean_string_object l_Lean_warnIfUsesSorry___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_warnIfUsesSorry___closed__15 = (const lean_object*)&l_Lean_warnIfUsesSorry___closed__15_value;
static lean_once_cell_t l_Lean_warnIfUsesSorry___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_warnIfUsesSorry___closed__16;
static const lean_string_object l_Lean_warnIfUsesSorry___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "declaration uses `sorry`"};
static const lean_object* l_Lean_warnIfUsesSorry___closed__17 = (const lean_object*)&l_Lean_warnIfUsesSorry___closed__17_value;
static lean_once_cell_t l_Lean_warnIfUsesSorry___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_warnIfUsesSorry___closed__18;
static lean_once_cell_t l_Lean_warnIfUsesSorry___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_warnIfUsesSorry___closed__19;
static const lean_ctor_object l_Lean_warnIfUsesSorry___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_warnIfUsesSorry___closed__20 = (const lean_object*)&l_Lean_warnIfUsesSorry___closed__20_value;
LEAN_EXPORT lean_object* l_Lean_warnIfUsesSorry(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_warnIfUsesSorry___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__10(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__10___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__11(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__10_spec__16(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__10_spec__16___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__11_spec__18(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__11_spec__18___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__11_spec__19(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__11_spec__20(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__12_spec__22_spec__24(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__12_spec__22_spec__24___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__14_spec__26_spec__29(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__14_spec__26_spec__29___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__11_spec__19_spec__20(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__11_spec__19_spec__20_spec__24(lean_object*, lean_object*, lean_object*);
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
static const lean_ctor_object l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11___lam__0___closed__7_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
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
LEAN_EXPORT lean_object* l_Lean_warnIfUsesSorry___lam__0(lean_object* v_s_360_, lean_object* v___y_361_, lean_object* v___y_362_, lean_object* v___y_363_, lean_object* v___y_364_, lean_object* v___y_365_){
_start:
{
lean_object* v___x_367_; lean_object* v___x_368_; lean_object* v_a_369_; lean_object* v___x_371_; uint8_t v_isShared_372_; uint8_t v_isSharedCheck_383_; 
lean_inc_ref(v_s_360_);
v___x_367_ = l_Lean_MessageData_ofExpr(v_s_360_);
v___x_368_ = l_Lean_addMessageContextFull___at___00Lean_warnIfUsesSorry_spec__0(v___x_367_, v___y_362_, v___y_363_, v___y_364_, v___y_365_);
v_a_369_ = lean_ctor_get(v___x_368_, 0);
v_isSharedCheck_383_ = !lean_is_exclusive(v___x_368_);
if (v_isSharedCheck_383_ == 0)
{
v___x_371_ = v___x_368_;
v_isShared_372_ = v_isSharedCheck_383_;
goto v_resetjp_370_;
}
else
{
lean_inc(v_a_369_);
lean_dec(v___x_368_);
v___x_371_ = lean_box(0);
v_isShared_372_ = v_isSharedCheck_383_;
goto v_resetjp_370_;
}
v_resetjp_370_:
{
lean_object* v___x_373_; lean_object* v___x_374_; uint8_t v___x_375_; lean_object* v___x_376_; lean_object* v___x_377_; lean_object* v___x_378_; lean_object* v___x_379_; lean_object* v___x_381_; 
v___x_373_ = lean_st_ref_take(v___y_361_);
v___x_374_ = lean_box(0);
v___x_375_ = l_Lean_Expr_isSyntheticSorry(v_s_360_);
lean_dec_ref(v_s_360_);
v___x_376_ = lean_box(v___x_375_);
v___x_377_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_377_, 0, v___x_376_);
lean_ctor_set(v___x_377_, 1, v_a_369_);
v___x_378_ = lean_array_push(v___x_373_, v___x_377_);
v___x_379_ = lean_st_ref_put(v___y_361_, v___x_378_);
if (v_isShared_372_ == 0)
{
lean_ctor_set(v___x_371_, 0, v___x_374_);
v___x_381_ = v___x_371_;
goto v_reusejp_380_;
}
else
{
lean_object* v_reuseFailAlloc_382_; 
v_reuseFailAlloc_382_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_382_, 0, v___x_374_);
v___x_381_ = v_reuseFailAlloc_382_;
goto v_reusejp_380_;
}
v_reusejp_380_:
{
return v___x_381_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_warnIfUsesSorry___lam__0___boxed(lean_object* v_s_384_, lean_object* v___y_385_, lean_object* v___y_386_, lean_object* v___y_387_, lean_object* v___y_388_, lean_object* v___y_389_, lean_object* v___y_390_){
_start:
{
lean_object* v_res_391_; 
v_res_391_ = l_Lean_warnIfUsesSorry___lam__0(v_s_384_, v___y_385_, v___y_386_, v___y_387_, v___y_388_, v___y_389_);
lean_dec(v___y_389_);
lean_dec_ref(v___y_388_);
lean_dec(v___y_387_);
lean_dec_ref(v___y_386_);
lean_dec(v___y_385_);
return v_res_391_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3___lam__0(lean_object* v_fn_392_, lean_object* v_e_393_, lean_object* v___y_394_, lean_object* v___y_395_, lean_object* v___y_396_, lean_object* v___y_397_, lean_object* v___y_398_){
_start:
{
lean_object* v___x_400_; 
v___x_400_ = l_Lean_Expr_getSorry_x3f(v_e_393_);
if (lean_obj_tag(v___x_400_) == 1)
{
lean_object* v_val_401_; lean_object* v___x_402_; 
v_val_401_ = lean_ctor_get(v___x_400_, 0);
lean_inc(v_val_401_);
lean_dec_ref_known(v___x_400_, 1);
lean_inc(v___y_398_);
lean_inc_ref(v___y_397_);
lean_inc(v___y_396_);
lean_inc_ref(v___y_395_);
lean_inc(v___y_394_);
v___x_402_ = lean_apply_7(v_fn_392_, v_val_401_, v___y_394_, v___y_395_, v___y_396_, v___y_397_, v___y_398_, lean_box(0));
if (lean_obj_tag(v___x_402_) == 0)
{
lean_object* v___x_404_; uint8_t v_isShared_405_; uint8_t v_isSharedCheck_411_; 
v_isSharedCheck_411_ = !lean_is_exclusive(v___x_402_);
if (v_isSharedCheck_411_ == 0)
{
lean_object* v_unused_412_; 
v_unused_412_ = lean_ctor_get(v___x_402_, 0);
lean_dec(v_unused_412_);
v___x_404_ = v___x_402_;
v_isShared_405_ = v_isSharedCheck_411_;
goto v_resetjp_403_;
}
else
{
lean_dec(v___x_402_);
v___x_404_ = lean_box(0);
v_isShared_405_ = v_isSharedCheck_411_;
goto v_resetjp_403_;
}
v_resetjp_403_:
{
uint8_t v___x_406_; lean_object* v___x_407_; lean_object* v___x_409_; 
v___x_406_ = 0;
v___x_407_ = lean_box(v___x_406_);
if (v_isShared_405_ == 0)
{
lean_ctor_set(v___x_404_, 0, v___x_407_);
v___x_409_ = v___x_404_;
goto v_reusejp_408_;
}
else
{
lean_object* v_reuseFailAlloc_410_; 
v_reuseFailAlloc_410_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_410_, 0, v___x_407_);
v___x_409_ = v_reuseFailAlloc_410_;
goto v_reusejp_408_;
}
v_reusejp_408_:
{
return v___x_409_;
}
}
}
else
{
lean_object* v_a_413_; lean_object* v___x_415_; uint8_t v_isShared_416_; uint8_t v_isSharedCheck_420_; 
v_a_413_ = lean_ctor_get(v___x_402_, 0);
v_isSharedCheck_420_ = !lean_is_exclusive(v___x_402_);
if (v_isSharedCheck_420_ == 0)
{
v___x_415_ = v___x_402_;
v_isShared_416_ = v_isSharedCheck_420_;
goto v_resetjp_414_;
}
else
{
lean_inc(v_a_413_);
lean_dec(v___x_402_);
v___x_415_ = lean_box(0);
v_isShared_416_ = v_isSharedCheck_420_;
goto v_resetjp_414_;
}
v_resetjp_414_:
{
lean_object* v___x_418_; 
if (v_isShared_416_ == 0)
{
v___x_418_ = v___x_415_;
goto v_reusejp_417_;
}
else
{
lean_object* v_reuseFailAlloc_419_; 
v_reuseFailAlloc_419_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_419_, 0, v_a_413_);
v___x_418_ = v_reuseFailAlloc_419_;
goto v_reusejp_417_;
}
v_reusejp_417_:
{
return v___x_418_;
}
}
}
}
else
{
uint8_t v___x_421_; lean_object* v___x_422_; lean_object* v___x_423_; 
lean_dec(v___x_400_);
lean_dec_ref(v_fn_392_);
v___x_421_ = 1;
v___x_422_ = lean_box(v___x_421_);
v___x_423_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_423_, 0, v___x_422_);
return v___x_423_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3___lam__0___boxed(lean_object* v_fn_424_, lean_object* v_e_425_, lean_object* v___y_426_, lean_object* v___y_427_, lean_object* v___y_428_, lean_object* v___y_429_, lean_object* v___y_430_, lean_object* v___y_431_){
_start:
{
lean_object* v_res_432_; 
v_res_432_ = l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3___lam__0(v_fn_424_, v_e_425_, v___y_426_, v___y_427_, v___y_428_, v___y_429_, v___y_430_);
lean_dec(v___y_430_);
lean_dec_ref(v___y_429_);
lean_dec(v___y_428_);
lean_dec_ref(v___y_427_);
lean_dec(v___y_426_);
lean_dec_ref(v_e_425_);
return v_res_432_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__11_spec__19_spec__20_spec__24___redArg(lean_object* v_x_433_, lean_object* v_x_434_){
_start:
{
if (lean_obj_tag(v_x_434_) == 0)
{
return v_x_433_;
}
else
{
lean_object* v_key_435_; lean_object* v_value_436_; lean_object* v_tail_437_; lean_object* v___x_439_; uint8_t v_isShared_440_; uint8_t v_isSharedCheck_460_; 
v_key_435_ = lean_ctor_get(v_x_434_, 0);
v_value_436_ = lean_ctor_get(v_x_434_, 1);
v_tail_437_ = lean_ctor_get(v_x_434_, 2);
v_isSharedCheck_460_ = !lean_is_exclusive(v_x_434_);
if (v_isSharedCheck_460_ == 0)
{
v___x_439_ = v_x_434_;
v_isShared_440_ = v_isSharedCheck_460_;
goto v_resetjp_438_;
}
else
{
lean_inc(v_tail_437_);
lean_inc(v_value_436_);
lean_inc(v_key_435_);
lean_dec(v_x_434_);
v___x_439_ = lean_box(0);
v_isShared_440_ = v_isSharedCheck_460_;
goto v_resetjp_438_;
}
v_resetjp_438_:
{
lean_object* v___x_441_; uint64_t v___x_442_; uint64_t v___x_443_; uint64_t v___x_444_; uint64_t v_fold_445_; uint64_t v___x_446_; uint64_t v___x_447_; uint64_t v___x_448_; size_t v___x_449_; size_t v___x_450_; size_t v___x_451_; size_t v___x_452_; size_t v___x_453_; lean_object* v___x_454_; lean_object* v___x_456_; 
v___x_441_ = lean_array_get_size(v_x_433_);
v___x_442_ = l_Lean_Expr_hash(v_key_435_);
v___x_443_ = 32ULL;
v___x_444_ = lean_uint64_shift_right(v___x_442_, v___x_443_);
v_fold_445_ = lean_uint64_xor(v___x_442_, v___x_444_);
v___x_446_ = 16ULL;
v___x_447_ = lean_uint64_shift_right(v_fold_445_, v___x_446_);
v___x_448_ = lean_uint64_xor(v_fold_445_, v___x_447_);
v___x_449_ = lean_uint64_to_usize(v___x_448_);
v___x_450_ = lean_usize_of_nat(v___x_441_);
v___x_451_ = ((size_t)1ULL);
v___x_452_ = lean_usize_sub(v___x_450_, v___x_451_);
v___x_453_ = lean_usize_land(v___x_449_, v___x_452_);
v___x_454_ = lean_array_uget_borrowed(v_x_433_, v___x_453_);
lean_inc(v___x_454_);
if (v_isShared_440_ == 0)
{
lean_ctor_set(v___x_439_, 2, v___x_454_);
v___x_456_ = v___x_439_;
goto v_reusejp_455_;
}
else
{
lean_object* v_reuseFailAlloc_459_; 
v_reuseFailAlloc_459_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_459_, 0, v_key_435_);
lean_ctor_set(v_reuseFailAlloc_459_, 1, v_value_436_);
lean_ctor_set(v_reuseFailAlloc_459_, 2, v___x_454_);
v___x_456_ = v_reuseFailAlloc_459_;
goto v_reusejp_455_;
}
v_reusejp_455_:
{
lean_object* v___x_457_; 
v___x_457_ = lean_array_uset(v_x_433_, v___x_453_, v___x_456_);
v_x_433_ = v___x_457_;
v_x_434_ = v_tail_437_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__11_spec__19_spec__20___redArg(lean_object* v_i_461_, lean_object* v_source_462_, lean_object* v_target_463_){
_start:
{
lean_object* v___x_464_; uint8_t v___x_465_; 
v___x_464_ = lean_array_get_size(v_source_462_);
v___x_465_ = lean_nat_dec_lt(v_i_461_, v___x_464_);
if (v___x_465_ == 0)
{
lean_dec_ref(v_source_462_);
lean_dec(v_i_461_);
return v_target_463_;
}
else
{
lean_object* v_es_466_; lean_object* v___x_467_; lean_object* v_source_468_; lean_object* v_target_469_; lean_object* v___x_470_; lean_object* v___x_471_; 
v_es_466_ = lean_array_fget(v_source_462_, v_i_461_);
v___x_467_ = lean_box(0);
v_source_468_ = lean_array_fset(v_source_462_, v_i_461_, v___x_467_);
v_target_469_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__11_spec__19_spec__20_spec__24___redArg(v_target_463_, v_es_466_);
v___x_470_ = lean_unsigned_to_nat(1u);
v___x_471_ = lean_nat_add(v_i_461_, v___x_470_);
lean_dec(v_i_461_);
v_i_461_ = v___x_471_;
v_source_462_ = v_source_468_;
v_target_463_ = v_target_469_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__11_spec__19___redArg(lean_object* v_data_473_){
_start:
{
lean_object* v___x_474_; lean_object* v___x_475_; lean_object* v_nbuckets_476_; lean_object* v___x_477_; lean_object* v___x_478_; lean_object* v___x_479_; lean_object* v___x_480_; lean_object* v___x_481_; 
v___x_474_ = lean_array_get_size(v_data_473_);
v___x_475_ = lean_unsigned_to_nat(2u);
v_nbuckets_476_ = lean_nat_mul(v___x_474_, v___x_475_);
v___x_477_ = lean_unsigned_to_nat(0u);
v___x_478_ = lean_box(0);
v___x_479_ = lean_mk_array(v_nbuckets_476_, v___x_478_);
v___x_480_ = lean_array_propagate_mark(v_data_473_, v___x_479_);
v___x_481_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__11_spec__19_spec__20___redArg(v___x_477_, v_data_473_, v___x_480_);
return v___x_481_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__11_spec__18___redArg(lean_object* v_a_482_, lean_object* v_x_483_){
_start:
{
if (lean_obj_tag(v_x_483_) == 0)
{
uint8_t v___x_484_; 
v___x_484_ = 0;
return v___x_484_;
}
else
{
lean_object* v_key_485_; lean_object* v_tail_486_; uint8_t v___x_487_; 
v_key_485_ = lean_ctor_get(v_x_483_, 0);
v_tail_486_ = lean_ctor_get(v_x_483_, 2);
v___x_487_ = lean_expr_eqv(v_key_485_, v_a_482_);
if (v___x_487_ == 0)
{
v_x_483_ = v_tail_486_;
goto _start;
}
else
{
return v___x_487_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__11_spec__18___redArg___boxed(lean_object* v_a_489_, lean_object* v_x_490_){
_start:
{
uint8_t v_res_491_; lean_object* v_r_492_; 
v_res_491_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__11_spec__18___redArg(v_a_489_, v_x_490_);
lean_dec(v_x_490_);
lean_dec_ref(v_a_489_);
v_r_492_ = lean_box(v_res_491_);
return v_r_492_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__11_spec__20___redArg(lean_object* v_a_493_, lean_object* v_b_494_, lean_object* v_x_495_){
_start:
{
if (lean_obj_tag(v_x_495_) == 0)
{
lean_dec(v_b_494_);
lean_dec_ref(v_a_493_);
return v_x_495_;
}
else
{
lean_object* v_key_496_; lean_object* v_value_497_; lean_object* v_tail_498_; lean_object* v___x_500_; uint8_t v_isShared_501_; uint8_t v_isSharedCheck_510_; 
v_key_496_ = lean_ctor_get(v_x_495_, 0);
v_value_497_ = lean_ctor_get(v_x_495_, 1);
v_tail_498_ = lean_ctor_get(v_x_495_, 2);
v_isSharedCheck_510_ = !lean_is_exclusive(v_x_495_);
if (v_isSharedCheck_510_ == 0)
{
v___x_500_ = v_x_495_;
v_isShared_501_ = v_isSharedCheck_510_;
goto v_resetjp_499_;
}
else
{
lean_inc(v_tail_498_);
lean_inc(v_value_497_);
lean_inc(v_key_496_);
lean_dec(v_x_495_);
v___x_500_ = lean_box(0);
v_isShared_501_ = v_isSharedCheck_510_;
goto v_resetjp_499_;
}
v_resetjp_499_:
{
uint8_t v___x_502_; 
v___x_502_ = lean_expr_eqv(v_key_496_, v_a_493_);
if (v___x_502_ == 0)
{
lean_object* v___x_503_; lean_object* v___x_505_; 
v___x_503_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__11_spec__20___redArg(v_a_493_, v_b_494_, v_tail_498_);
if (v_isShared_501_ == 0)
{
lean_ctor_set(v___x_500_, 2, v___x_503_);
v___x_505_ = v___x_500_;
goto v_reusejp_504_;
}
else
{
lean_object* v_reuseFailAlloc_506_; 
v_reuseFailAlloc_506_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_506_, 0, v_key_496_);
lean_ctor_set(v_reuseFailAlloc_506_, 1, v_value_497_);
lean_ctor_set(v_reuseFailAlloc_506_, 2, v___x_503_);
v___x_505_ = v_reuseFailAlloc_506_;
goto v_reusejp_504_;
}
v_reusejp_504_:
{
return v___x_505_;
}
}
else
{
lean_object* v___x_508_; 
lean_dec(v_value_497_);
lean_dec(v_key_496_);
if (v_isShared_501_ == 0)
{
lean_ctor_set(v___x_500_, 1, v_b_494_);
lean_ctor_set(v___x_500_, 0, v_a_493_);
v___x_508_ = v___x_500_;
goto v_reusejp_507_;
}
else
{
lean_object* v_reuseFailAlloc_509_; 
v_reuseFailAlloc_509_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_509_, 0, v_a_493_);
lean_ctor_set(v_reuseFailAlloc_509_, 1, v_b_494_);
lean_ctor_set(v_reuseFailAlloc_509_, 2, v_tail_498_);
v___x_508_ = v_reuseFailAlloc_509_;
goto v_reusejp_507_;
}
v_reusejp_507_:
{
return v___x_508_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__11___redArg(lean_object* v_m_511_, lean_object* v_a_512_, lean_object* v_b_513_){
_start:
{
lean_object* v_size_514_; lean_object* v_buckets_515_; lean_object* v___x_517_; uint8_t v_isShared_518_; uint8_t v_isSharedCheck_558_; 
v_size_514_ = lean_ctor_get(v_m_511_, 0);
v_buckets_515_ = lean_ctor_get(v_m_511_, 1);
v_isSharedCheck_558_ = !lean_is_exclusive(v_m_511_);
if (v_isSharedCheck_558_ == 0)
{
v___x_517_ = v_m_511_;
v_isShared_518_ = v_isSharedCheck_558_;
goto v_resetjp_516_;
}
else
{
lean_inc(v_buckets_515_);
lean_inc(v_size_514_);
lean_dec(v_m_511_);
v___x_517_ = lean_box(0);
v_isShared_518_ = v_isSharedCheck_558_;
goto v_resetjp_516_;
}
v_resetjp_516_:
{
lean_object* v___x_519_; uint64_t v___x_520_; uint64_t v___x_521_; uint64_t v___x_522_; uint64_t v_fold_523_; uint64_t v___x_524_; uint64_t v___x_525_; uint64_t v___x_526_; size_t v___x_527_; size_t v___x_528_; size_t v___x_529_; size_t v___x_530_; size_t v___x_531_; lean_object* v_bkt_532_; uint8_t v___x_533_; 
v___x_519_ = lean_array_get_size(v_buckets_515_);
v___x_520_ = l_Lean_Expr_hash(v_a_512_);
v___x_521_ = 32ULL;
v___x_522_ = lean_uint64_shift_right(v___x_520_, v___x_521_);
v_fold_523_ = lean_uint64_xor(v___x_520_, v___x_522_);
v___x_524_ = 16ULL;
v___x_525_ = lean_uint64_shift_right(v_fold_523_, v___x_524_);
v___x_526_ = lean_uint64_xor(v_fold_523_, v___x_525_);
v___x_527_ = lean_uint64_to_usize(v___x_526_);
v___x_528_ = lean_usize_of_nat(v___x_519_);
v___x_529_ = ((size_t)1ULL);
v___x_530_ = lean_usize_sub(v___x_528_, v___x_529_);
v___x_531_ = lean_usize_land(v___x_527_, v___x_530_);
v_bkt_532_ = lean_array_uget_borrowed(v_buckets_515_, v___x_531_);
v___x_533_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__11_spec__18___redArg(v_a_512_, v_bkt_532_);
if (v___x_533_ == 0)
{
lean_object* v___x_534_; lean_object* v_size_x27_535_; lean_object* v___x_536_; lean_object* v_buckets_x27_537_; lean_object* v___x_538_; lean_object* v___x_539_; lean_object* v___x_540_; lean_object* v___x_541_; lean_object* v___x_542_; uint8_t v___x_543_; 
v___x_534_ = lean_unsigned_to_nat(1u);
v_size_x27_535_ = lean_nat_add(v_size_514_, v___x_534_);
lean_dec(v_size_514_);
lean_inc(v_bkt_532_);
v___x_536_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_536_, 0, v_a_512_);
lean_ctor_set(v___x_536_, 1, v_b_513_);
lean_ctor_set(v___x_536_, 2, v_bkt_532_);
v_buckets_x27_537_ = lean_array_uset(v_buckets_515_, v___x_531_, v___x_536_);
v___x_538_ = lean_unsigned_to_nat(4u);
v___x_539_ = lean_nat_mul(v_size_x27_535_, v___x_538_);
v___x_540_ = lean_unsigned_to_nat(3u);
v___x_541_ = lean_nat_div(v___x_539_, v___x_540_);
lean_dec(v___x_539_);
v___x_542_ = lean_array_get_size(v_buckets_x27_537_);
v___x_543_ = lean_nat_dec_le(v___x_541_, v___x_542_);
lean_dec(v___x_541_);
if (v___x_543_ == 0)
{
lean_object* v_val_544_; lean_object* v___x_546_; 
v_val_544_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__11_spec__19___redArg(v_buckets_x27_537_);
if (v_isShared_518_ == 0)
{
lean_ctor_set(v___x_517_, 1, v_val_544_);
lean_ctor_set(v___x_517_, 0, v_size_x27_535_);
v___x_546_ = v___x_517_;
goto v_reusejp_545_;
}
else
{
lean_object* v_reuseFailAlloc_547_; 
v_reuseFailAlloc_547_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_547_, 0, v_size_x27_535_);
lean_ctor_set(v_reuseFailAlloc_547_, 1, v_val_544_);
v___x_546_ = v_reuseFailAlloc_547_;
goto v_reusejp_545_;
}
v_reusejp_545_:
{
return v___x_546_;
}
}
else
{
lean_object* v___x_549_; 
if (v_isShared_518_ == 0)
{
lean_ctor_set(v___x_517_, 1, v_buckets_x27_537_);
lean_ctor_set(v___x_517_, 0, v_size_x27_535_);
v___x_549_ = v___x_517_;
goto v_reusejp_548_;
}
else
{
lean_object* v_reuseFailAlloc_550_; 
v_reuseFailAlloc_550_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_550_, 0, v_size_x27_535_);
lean_ctor_set(v_reuseFailAlloc_550_, 1, v_buckets_x27_537_);
v___x_549_ = v_reuseFailAlloc_550_;
goto v_reusejp_548_;
}
v_reusejp_548_:
{
return v___x_549_;
}
}
}
else
{
lean_object* v___x_551_; lean_object* v_buckets_x27_552_; lean_object* v___x_553_; lean_object* v___x_554_; lean_object* v___x_556_; 
lean_inc(v_bkt_532_);
v___x_551_ = lean_box(0);
v_buckets_x27_552_ = lean_array_uset(v_buckets_515_, v___x_531_, v___x_551_);
v___x_553_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__11_spec__20___redArg(v_a_512_, v_b_513_, v_bkt_532_);
v___x_554_ = lean_array_uset(v_buckets_x27_552_, v___x_531_, v___x_553_);
if (v_isShared_518_ == 0)
{
lean_ctor_set(v___x_517_, 1, v___x_554_);
v___x_556_ = v___x_517_;
goto v_reusejp_555_;
}
else
{
lean_object* v_reuseFailAlloc_557_; 
v_reuseFailAlloc_557_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_557_, 0, v_size_514_);
lean_ctor_set(v_reuseFailAlloc_557_, 1, v___x_554_);
v___x_556_ = v_reuseFailAlloc_557_;
goto v_reusejp_555_;
}
v_reusejp_555_:
{
return v___x_556_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7___lam__1(lean_object* v_a_559_, lean_object* v_e_560_, lean_object* v_a_561_){
_start:
{
lean_object* v___x_563_; lean_object* v___x_564_; lean_object* v___x_565_; lean_object* v___x_566_; 
v___x_563_ = lean_st_ref_take(v_a_559_);
v___x_564_ = lean_box(0);
v___x_565_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__11___redArg(v___x_563_, v_e_560_, v_a_561_);
v___x_566_ = lean_st_ref_put(v_a_559_, v___x_565_);
return v___x_564_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7___lam__1___boxed(lean_object* v_a_567_, lean_object* v_e_568_, lean_object* v_a_569_, lean_object* v___y_570_){
_start:
{
lean_object* v_res_571_; 
v_res_571_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7___lam__1(v_a_567_, v_e_568_, v_a_569_);
lean_dec(v_a_567_);
return v_res_571_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__12_spec__22_spec__24___redArg___lam__0(lean_object* v_k_572_, lean_object* v___y_573_, lean_object* v___y_574_, lean_object* v_b_575_, lean_object* v___y_576_, lean_object* v___y_577_, lean_object* v___y_578_, lean_object* v___y_579_){
_start:
{
lean_object* v___x_581_; 
lean_inc(v___y_579_);
lean_inc_ref(v___y_578_);
lean_inc(v___y_577_);
lean_inc_ref(v___y_576_);
lean_inc(v___y_574_);
lean_inc(v___y_573_);
v___x_581_ = lean_apply_8(v_k_572_, v_b_575_, v___y_573_, v___y_574_, v___y_576_, v___y_577_, v___y_578_, v___y_579_, lean_box(0));
return v___x_581_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__12_spec__22_spec__24___redArg___lam__0___boxed(lean_object* v_k_582_, lean_object* v___y_583_, lean_object* v___y_584_, lean_object* v_b_585_, lean_object* v___y_586_, lean_object* v___y_587_, lean_object* v___y_588_, lean_object* v___y_589_, lean_object* v___y_590_){
_start:
{
lean_object* v_res_591_; 
v_res_591_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__12_spec__22_spec__24___redArg___lam__0(v_k_582_, v___y_583_, v___y_584_, v_b_585_, v___y_586_, v___y_587_, v___y_588_, v___y_589_);
lean_dec(v___y_589_);
lean_dec_ref(v___y_588_);
lean_dec(v___y_587_);
lean_dec_ref(v___y_586_);
lean_dec(v___y_584_);
lean_dec(v___y_583_);
return v_res_591_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__12_spec__22_spec__24___redArg(lean_object* v_name_592_, uint8_t v_bi_593_, lean_object* v_type_594_, lean_object* v_k_595_, uint8_t v_kind_596_, lean_object* v___y_597_, lean_object* v___y_598_, lean_object* v___y_599_, lean_object* v___y_600_, lean_object* v___y_601_, lean_object* v___y_602_){
_start:
{
lean_object* v___f_604_; lean_object* v___x_605_; 
lean_inc(v___y_598_);
lean_inc(v___y_597_);
v___f_604_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__12_spec__22_spec__24___redArg___lam__0___boxed), 9, 3);
lean_closure_set(v___f_604_, 0, v_k_595_);
lean_closure_set(v___f_604_, 1, v___y_597_);
lean_closure_set(v___f_604_, 2, v___y_598_);
v___x_605_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_592_, v_bi_593_, v_type_594_, v___f_604_, v_kind_596_, v___y_599_, v___y_600_, v___y_601_, v___y_602_);
if (lean_obj_tag(v___x_605_) == 0)
{
return v___x_605_;
}
else
{
lean_object* v_a_606_; lean_object* v___x_608_; uint8_t v_isShared_609_; uint8_t v_isSharedCheck_613_; 
v_a_606_ = lean_ctor_get(v___x_605_, 0);
v_isSharedCheck_613_ = !lean_is_exclusive(v___x_605_);
if (v_isSharedCheck_613_ == 0)
{
v___x_608_ = v___x_605_;
v_isShared_609_ = v_isSharedCheck_613_;
goto v_resetjp_607_;
}
else
{
lean_inc(v_a_606_);
lean_dec(v___x_605_);
v___x_608_ = lean_box(0);
v_isShared_609_ = v_isSharedCheck_613_;
goto v_resetjp_607_;
}
v_resetjp_607_:
{
lean_object* v___x_611_; 
if (v_isShared_609_ == 0)
{
v___x_611_ = v___x_608_;
goto v_reusejp_610_;
}
else
{
lean_object* v_reuseFailAlloc_612_; 
v_reuseFailAlloc_612_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_612_, 0, v_a_606_);
v___x_611_ = v_reuseFailAlloc_612_;
goto v_reusejp_610_;
}
v_reusejp_610_:
{
return v___x_611_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__12_spec__22_spec__24___redArg___boxed(lean_object* v_name_614_, lean_object* v_bi_615_, lean_object* v_type_616_, lean_object* v_k_617_, lean_object* v_kind_618_, lean_object* v___y_619_, lean_object* v___y_620_, lean_object* v___y_621_, lean_object* v___y_622_, lean_object* v___y_623_, lean_object* v___y_624_, lean_object* v___y_625_){
_start:
{
uint8_t v_bi_boxed_626_; uint8_t v_kind_boxed_627_; lean_object* v_res_628_; 
v_bi_boxed_626_ = lean_unbox(v_bi_615_);
v_kind_boxed_627_ = lean_unbox(v_kind_618_);
v_res_628_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__12_spec__22_spec__24___redArg(v_name_614_, v_bi_boxed_626_, v_type_616_, v_k_617_, v_kind_boxed_627_, v___y_619_, v___y_620_, v___y_621_, v___y_622_, v___y_623_, v___y_624_);
lean_dec(v___y_624_);
lean_dec_ref(v___y_623_);
lean_dec(v___y_622_);
lean_dec_ref(v___y_621_);
lean_dec(v___y_620_);
lean_dec(v___y_619_);
return v_res_628_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__12_spec__22___lam__0___boxed(lean_object* v_fvars_629_, lean_object* v_f_630_, lean_object* v_body_631_, lean_object* v_x_632_, lean_object* v___y_633_, lean_object* v___y_634_, lean_object* v___y_635_, lean_object* v___y_636_, lean_object* v___y_637_, lean_object* v___y_638_, lean_object* v___y_639_){
_start:
{
lean_object* v_res_640_; 
v_res_640_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__12_spec__22___lam__0(v_fvars_629_, v_f_630_, v_body_631_, v_x_632_, v___y_633_, v___y_634_, v___y_635_, v___y_636_, v___y_637_, v___y_638_);
lean_dec(v___y_638_);
lean_dec_ref(v___y_637_);
lean_dec(v___y_636_);
lean_dec_ref(v___y_635_);
lean_dec(v___y_634_);
lean_dec(v___y_633_);
return v_res_640_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__12_spec__22(lean_object* v_f_641_, lean_object* v_fvars_642_, lean_object* v_a_643_, lean_object* v___y_644_, lean_object* v___y_645_, lean_object* v___y_646_, lean_object* v___y_647_, lean_object* v___y_648_, lean_object* v___y_649_){
_start:
{
if (lean_obj_tag(v_a_643_) == 7)
{
lean_object* v_binderName_651_; lean_object* v_binderType_652_; lean_object* v_body_653_; uint8_t v_binderInfo_654_; lean_object* v___f_655_; lean_object* v_d_656_; lean_object* v___x_657_; 
v_binderName_651_ = lean_ctor_get(v_a_643_, 0);
lean_inc(v_binderName_651_);
v_binderType_652_ = lean_ctor_get(v_a_643_, 1);
lean_inc_ref(v_binderType_652_);
v_body_653_ = lean_ctor_get(v_a_643_, 2);
lean_inc_ref(v_body_653_);
v_binderInfo_654_ = lean_ctor_get_uint8(v_a_643_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_a_643_, 3);
lean_inc_ref(v_f_641_);
lean_inc_ref(v_fvars_642_);
v___f_655_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__12_spec__22___lam__0___boxed), 11, 3);
lean_closure_set(v___f_655_, 0, v_fvars_642_);
lean_closure_set(v___f_655_, 1, v_f_641_);
lean_closure_set(v___f_655_, 2, v_body_653_);
v_d_656_ = lean_expr_instantiate_rev(v_binderType_652_, v_fvars_642_);
lean_dec_ref(v_fvars_642_);
lean_dec_ref(v_binderType_652_);
lean_inc(v___y_649_);
lean_inc_ref(v___y_648_);
lean_inc(v___y_647_);
lean_inc_ref(v___y_646_);
lean_inc(v___y_645_);
lean_inc(v___y_644_);
lean_inc_ref(v_d_656_);
v___x_657_ = lean_apply_8(v_f_641_, v_d_656_, v___y_644_, v___y_645_, v___y_646_, v___y_647_, v___y_648_, v___y_649_, lean_box(0));
if (lean_obj_tag(v___x_657_) == 0)
{
uint8_t v___x_658_; lean_object* v___x_659_; 
lean_dec_ref_known(v___x_657_, 1);
v___x_658_ = 0;
v___x_659_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__12_spec__22_spec__24___redArg(v_binderName_651_, v_binderInfo_654_, v_d_656_, v___f_655_, v___x_658_, v___y_644_, v___y_645_, v___y_646_, v___y_647_, v___y_648_, v___y_649_);
return v___x_659_;
}
else
{
lean_dec_ref(v_d_656_);
lean_dec_ref(v___f_655_);
lean_dec(v_binderName_651_);
return v___x_657_;
}
}
else
{
lean_object* v___x_660_; lean_object* v___x_661_; 
v___x_660_ = lean_expr_instantiate_rev(v_a_643_, v_fvars_642_);
lean_dec_ref(v_fvars_642_);
lean_dec_ref(v_a_643_);
lean_inc(v___y_649_);
lean_inc_ref(v___y_648_);
lean_inc(v___y_647_);
lean_inc_ref(v___y_646_);
lean_inc(v___y_645_);
lean_inc(v___y_644_);
v___x_661_ = lean_apply_8(v_f_641_, v___x_660_, v___y_644_, v___y_645_, v___y_646_, v___y_647_, v___y_648_, v___y_649_, lean_box(0));
return v___x_661_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__12_spec__22___lam__0(lean_object* v_fvars_662_, lean_object* v_f_663_, lean_object* v_body_664_, lean_object* v_x_665_, lean_object* v___y_666_, lean_object* v___y_667_, lean_object* v___y_668_, lean_object* v___y_669_, lean_object* v___y_670_, lean_object* v___y_671_){
_start:
{
lean_object* v___x_673_; lean_object* v___x_674_; 
v___x_673_ = lean_array_push(v_fvars_662_, v_x_665_);
v___x_674_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__12_spec__22(v_f_663_, v___x_673_, v_body_664_, v___y_666_, v___y_667_, v___y_668_, v___y_669_, v___y_670_, v___y_671_);
return v___x_674_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__12_spec__22___boxed(lean_object* v_f_675_, lean_object* v_fvars_676_, lean_object* v_a_677_, lean_object* v___y_678_, lean_object* v___y_679_, lean_object* v___y_680_, lean_object* v___y_681_, lean_object* v___y_682_, lean_object* v___y_683_, lean_object* v___y_684_){
_start:
{
lean_object* v_res_685_; 
v_res_685_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__12_spec__22(v_f_675_, v_fvars_676_, v_a_677_, v___y_678_, v___y_679_, v___y_680_, v___y_681_, v___y_682_, v___y_683_);
lean_dec(v___y_683_);
lean_dec_ref(v___y_682_);
lean_dec(v___y_681_);
lean_dec_ref(v___y_680_);
lean_dec(v___y_679_);
lean_dec(v___y_678_);
return v_res_685_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__12(lean_object* v_f_688_, lean_object* v_e_689_, lean_object* v___y_690_, lean_object* v___y_691_, lean_object* v___y_692_, lean_object* v___y_693_, lean_object* v___y_694_, lean_object* v___y_695_){
_start:
{
lean_object* v___x_697_; lean_object* v___x_698_; 
v___x_697_ = ((lean_object*)(l_Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__12___closed__0));
v___x_698_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__12_spec__22(v_f_688_, v___x_697_, v_e_689_, v___y_690_, v___y_691_, v___y_692_, v___y_693_, v___y_694_, v___y_695_);
return v___x_698_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__12___boxed(lean_object* v_f_699_, lean_object* v_e_700_, lean_object* v___y_701_, lean_object* v___y_702_, lean_object* v___y_703_, lean_object* v___y_704_, lean_object* v___y_705_, lean_object* v___y_706_, lean_object* v___y_707_){
_start:
{
lean_object* v_res_708_; 
v_res_708_ = l_Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__12(v_f_699_, v_e_700_, v___y_701_, v___y_702_, v___y_703_, v___y_704_, v___y_705_, v___y_706_);
lean_dec(v___y_706_);
lean_dec_ref(v___y_705_);
lean_dec(v___y_704_);
lean_dec_ref(v___y_703_);
lean_dec(v___y_702_);
lean_dec(v___y_701_);
return v_res_708_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__13_spec__24___lam__0___boxed(lean_object* v_fvars_709_, lean_object* v_f_710_, lean_object* v_body_711_, lean_object* v_x_712_, lean_object* v___y_713_, lean_object* v___y_714_, lean_object* v___y_715_, lean_object* v___y_716_, lean_object* v___y_717_, lean_object* v___y_718_, lean_object* v___y_719_){
_start:
{
lean_object* v_res_720_; 
v_res_720_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__13_spec__24___lam__0(v_fvars_709_, v_f_710_, v_body_711_, v_x_712_, v___y_713_, v___y_714_, v___y_715_, v___y_716_, v___y_717_, v___y_718_);
lean_dec(v___y_718_);
lean_dec_ref(v___y_717_);
lean_dec(v___y_716_);
lean_dec_ref(v___y_715_);
lean_dec(v___y_714_);
lean_dec(v___y_713_);
return v_res_720_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__13_spec__24(lean_object* v_f_721_, lean_object* v_fvars_722_, lean_object* v_a_723_, lean_object* v___y_724_, lean_object* v___y_725_, lean_object* v___y_726_, lean_object* v___y_727_, lean_object* v___y_728_, lean_object* v___y_729_){
_start:
{
if (lean_obj_tag(v_a_723_) == 6)
{
lean_object* v_binderName_731_; lean_object* v_binderType_732_; lean_object* v_body_733_; uint8_t v_binderInfo_734_; lean_object* v___f_735_; lean_object* v_d_736_; lean_object* v___x_737_; 
v_binderName_731_ = lean_ctor_get(v_a_723_, 0);
lean_inc(v_binderName_731_);
v_binderType_732_ = lean_ctor_get(v_a_723_, 1);
lean_inc_ref(v_binderType_732_);
v_body_733_ = lean_ctor_get(v_a_723_, 2);
lean_inc_ref(v_body_733_);
v_binderInfo_734_ = lean_ctor_get_uint8(v_a_723_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_a_723_, 3);
lean_inc_ref(v_f_721_);
lean_inc_ref(v_fvars_722_);
v___f_735_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__13_spec__24___lam__0___boxed), 11, 3);
lean_closure_set(v___f_735_, 0, v_fvars_722_);
lean_closure_set(v___f_735_, 1, v_f_721_);
lean_closure_set(v___f_735_, 2, v_body_733_);
v_d_736_ = lean_expr_instantiate_rev(v_binderType_732_, v_fvars_722_);
lean_dec_ref(v_fvars_722_);
lean_dec_ref(v_binderType_732_);
lean_inc(v___y_729_);
lean_inc_ref(v___y_728_);
lean_inc(v___y_727_);
lean_inc_ref(v___y_726_);
lean_inc(v___y_725_);
lean_inc(v___y_724_);
lean_inc_ref(v_d_736_);
v___x_737_ = lean_apply_8(v_f_721_, v_d_736_, v___y_724_, v___y_725_, v___y_726_, v___y_727_, v___y_728_, v___y_729_, lean_box(0));
if (lean_obj_tag(v___x_737_) == 0)
{
uint8_t v___x_738_; lean_object* v___x_739_; 
lean_dec_ref_known(v___x_737_, 1);
v___x_738_ = 0;
v___x_739_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__12_spec__22_spec__24___redArg(v_binderName_731_, v_binderInfo_734_, v_d_736_, v___f_735_, v___x_738_, v___y_724_, v___y_725_, v___y_726_, v___y_727_, v___y_728_, v___y_729_);
return v___x_739_;
}
else
{
lean_dec_ref(v_d_736_);
lean_dec_ref(v___f_735_);
lean_dec(v_binderName_731_);
return v___x_737_;
}
}
else
{
lean_object* v___x_740_; lean_object* v___x_741_; 
v___x_740_ = lean_expr_instantiate_rev(v_a_723_, v_fvars_722_);
lean_dec_ref(v_fvars_722_);
lean_dec_ref(v_a_723_);
lean_inc(v___y_729_);
lean_inc_ref(v___y_728_);
lean_inc(v___y_727_);
lean_inc_ref(v___y_726_);
lean_inc(v___y_725_);
lean_inc(v___y_724_);
v___x_741_ = lean_apply_8(v_f_721_, v___x_740_, v___y_724_, v___y_725_, v___y_726_, v___y_727_, v___y_728_, v___y_729_, lean_box(0));
return v___x_741_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__13_spec__24___lam__0(lean_object* v_fvars_742_, lean_object* v_f_743_, lean_object* v_body_744_, lean_object* v_x_745_, lean_object* v___y_746_, lean_object* v___y_747_, lean_object* v___y_748_, lean_object* v___y_749_, lean_object* v___y_750_, lean_object* v___y_751_){
_start:
{
lean_object* v___x_753_; lean_object* v___x_754_; 
v___x_753_ = lean_array_push(v_fvars_742_, v_x_745_);
v___x_754_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__13_spec__24(v_f_743_, v___x_753_, v_body_744_, v___y_746_, v___y_747_, v___y_748_, v___y_749_, v___y_750_, v___y_751_);
return v___x_754_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__13_spec__24___boxed(lean_object* v_f_755_, lean_object* v_fvars_756_, lean_object* v_a_757_, lean_object* v___y_758_, lean_object* v___y_759_, lean_object* v___y_760_, lean_object* v___y_761_, lean_object* v___y_762_, lean_object* v___y_763_, lean_object* v___y_764_){
_start:
{
lean_object* v_res_765_; 
v_res_765_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__13_spec__24(v_f_755_, v_fvars_756_, v_a_757_, v___y_758_, v___y_759_, v___y_760_, v___y_761_, v___y_762_, v___y_763_);
lean_dec(v___y_763_);
lean_dec_ref(v___y_762_);
lean_dec(v___y_761_);
lean_dec_ref(v___y_760_);
lean_dec(v___y_759_);
lean_dec(v___y_758_);
return v_res_765_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__13(lean_object* v_f_766_, lean_object* v_e_767_, lean_object* v___y_768_, lean_object* v___y_769_, lean_object* v___y_770_, lean_object* v___y_771_, lean_object* v___y_772_, lean_object* v___y_773_){
_start:
{
lean_object* v___x_775_; lean_object* v___x_776_; 
v___x_775_ = ((lean_object*)(l_Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__12___closed__0));
v___x_776_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLambda_visit___at___00Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__13_spec__24(v_f_766_, v___x_775_, v_e_767_, v___y_768_, v___y_769_, v___y_770_, v___y_771_, v___y_772_, v___y_773_);
return v___x_776_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__13___boxed(lean_object* v_f_777_, lean_object* v_e_778_, lean_object* v___y_779_, lean_object* v___y_780_, lean_object* v___y_781_, lean_object* v___y_782_, lean_object* v___y_783_, lean_object* v___y_784_, lean_object* v___y_785_){
_start:
{
lean_object* v_res_786_; 
v_res_786_ = l_Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__13(v_f_777_, v_e_778_, v___y_779_, v___y_780_, v___y_781_, v___y_782_, v___y_783_, v___y_784_);
lean_dec(v___y_784_);
lean_dec_ref(v___y_783_);
lean_dec(v___y_782_);
lean_dec_ref(v___y_781_);
lean_dec(v___y_780_);
lean_dec(v___y_779_);
return v_res_786_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__14_spec__26_spec__29___redArg(lean_object* v_name_787_, lean_object* v_type_788_, lean_object* v_val_789_, lean_object* v_k_790_, uint8_t v_nondep_791_, uint8_t v_kind_792_, lean_object* v___y_793_, lean_object* v___y_794_, lean_object* v___y_795_, lean_object* v___y_796_, lean_object* v___y_797_, lean_object* v___y_798_){
_start:
{
lean_object* v___f_800_; lean_object* v___x_801_; 
lean_inc(v___y_794_);
lean_inc(v___y_793_);
v___f_800_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__12_spec__22_spec__24___redArg___lam__0___boxed), 9, 3);
lean_closure_set(v___f_800_, 0, v_k_790_);
lean_closure_set(v___f_800_, 1, v___y_793_);
lean_closure_set(v___f_800_, 2, v___y_794_);
v___x_801_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_box(0), v_name_787_, v_type_788_, v_val_789_, v___f_800_, v_nondep_791_, v_kind_792_, v___y_795_, v___y_796_, v___y_797_, v___y_798_);
if (lean_obj_tag(v___x_801_) == 0)
{
return v___x_801_;
}
else
{
lean_object* v_a_802_; lean_object* v___x_804_; uint8_t v_isShared_805_; uint8_t v_isSharedCheck_809_; 
v_a_802_ = lean_ctor_get(v___x_801_, 0);
v_isSharedCheck_809_ = !lean_is_exclusive(v___x_801_);
if (v_isSharedCheck_809_ == 0)
{
v___x_804_ = v___x_801_;
v_isShared_805_ = v_isSharedCheck_809_;
goto v_resetjp_803_;
}
else
{
lean_inc(v_a_802_);
lean_dec(v___x_801_);
v___x_804_ = lean_box(0);
v_isShared_805_ = v_isSharedCheck_809_;
goto v_resetjp_803_;
}
v_resetjp_803_:
{
lean_object* v___x_807_; 
if (v_isShared_805_ == 0)
{
v___x_807_ = v___x_804_;
goto v_reusejp_806_;
}
else
{
lean_object* v_reuseFailAlloc_808_; 
v_reuseFailAlloc_808_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_808_, 0, v_a_802_);
v___x_807_ = v_reuseFailAlloc_808_;
goto v_reusejp_806_;
}
v_reusejp_806_:
{
return v___x_807_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__14_spec__26_spec__29___redArg___boxed(lean_object* v_name_810_, lean_object* v_type_811_, lean_object* v_val_812_, lean_object* v_k_813_, lean_object* v_nondep_814_, lean_object* v_kind_815_, lean_object* v___y_816_, lean_object* v___y_817_, lean_object* v___y_818_, lean_object* v___y_819_, lean_object* v___y_820_, lean_object* v___y_821_, lean_object* v___y_822_){
_start:
{
uint8_t v_nondep_boxed_823_; uint8_t v_kind_boxed_824_; lean_object* v_res_825_; 
v_nondep_boxed_823_ = lean_unbox(v_nondep_814_);
v_kind_boxed_824_ = lean_unbox(v_kind_815_);
v_res_825_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__14_spec__26_spec__29___redArg(v_name_810_, v_type_811_, v_val_812_, v_k_813_, v_nondep_boxed_823_, v_kind_boxed_824_, v___y_816_, v___y_817_, v___y_818_, v___y_819_, v___y_820_, v___y_821_);
lean_dec(v___y_821_);
lean_dec_ref(v___y_820_);
lean_dec(v___y_819_);
lean_dec_ref(v___y_818_);
lean_dec(v___y_817_);
lean_dec(v___y_816_);
return v_res_825_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__14_spec__26___lam__0___boxed(lean_object* v_fvars_826_, lean_object* v_f_827_, lean_object* v_body_828_, lean_object* v_x_829_, lean_object* v___y_830_, lean_object* v___y_831_, lean_object* v___y_832_, lean_object* v___y_833_, lean_object* v___y_834_, lean_object* v___y_835_, lean_object* v___y_836_){
_start:
{
lean_object* v_res_837_; 
v_res_837_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__14_spec__26___lam__0(v_fvars_826_, v_f_827_, v_body_828_, v_x_829_, v___y_830_, v___y_831_, v___y_832_, v___y_833_, v___y_834_, v___y_835_);
lean_dec(v___y_835_);
lean_dec_ref(v___y_834_);
lean_dec(v___y_833_);
lean_dec_ref(v___y_832_);
lean_dec(v___y_831_);
lean_dec(v___y_830_);
return v_res_837_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__14_spec__26(lean_object* v_f_838_, lean_object* v_fvars_839_, lean_object* v_a_840_, lean_object* v___y_841_, lean_object* v___y_842_, lean_object* v___y_843_, lean_object* v___y_844_, lean_object* v___y_845_, lean_object* v___y_846_){
_start:
{
if (lean_obj_tag(v_a_840_) == 8)
{
lean_object* v_declName_848_; lean_object* v_type_849_; lean_object* v_value_850_; lean_object* v_body_851_; lean_object* v___f_852_; lean_object* v_d_853_; lean_object* v_v_854_; lean_object* v___x_855_; 
v_declName_848_ = lean_ctor_get(v_a_840_, 0);
lean_inc(v_declName_848_);
v_type_849_ = lean_ctor_get(v_a_840_, 1);
lean_inc_ref(v_type_849_);
v_value_850_ = lean_ctor_get(v_a_840_, 2);
lean_inc_ref(v_value_850_);
v_body_851_ = lean_ctor_get(v_a_840_, 3);
lean_inc_ref(v_body_851_);
lean_dec_ref_known(v_a_840_, 4);
lean_inc_ref_n(v_f_838_, 2);
lean_inc_ref(v_fvars_839_);
v___f_852_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__14_spec__26___lam__0___boxed), 11, 3);
lean_closure_set(v___f_852_, 0, v_fvars_839_);
lean_closure_set(v___f_852_, 1, v_f_838_);
lean_closure_set(v___f_852_, 2, v_body_851_);
v_d_853_ = lean_expr_instantiate_rev(v_type_849_, v_fvars_839_);
lean_dec_ref(v_type_849_);
v_v_854_ = lean_expr_instantiate_rev(v_value_850_, v_fvars_839_);
lean_dec_ref(v_fvars_839_);
lean_dec_ref(v_value_850_);
lean_inc(v___y_846_);
lean_inc_ref(v___y_845_);
lean_inc(v___y_844_);
lean_inc_ref(v___y_843_);
lean_inc(v___y_842_);
lean_inc(v___y_841_);
lean_inc_ref(v_d_853_);
v___x_855_ = lean_apply_8(v_f_838_, v_d_853_, v___y_841_, v___y_842_, v___y_843_, v___y_844_, v___y_845_, v___y_846_, lean_box(0));
if (lean_obj_tag(v___x_855_) == 0)
{
lean_object* v___x_856_; 
lean_dec_ref_known(v___x_855_, 1);
lean_inc(v___y_846_);
lean_inc_ref(v___y_845_);
lean_inc(v___y_844_);
lean_inc_ref(v___y_843_);
lean_inc(v___y_842_);
lean_inc(v___y_841_);
lean_inc_ref(v_v_854_);
v___x_856_ = lean_apply_8(v_f_838_, v_v_854_, v___y_841_, v___y_842_, v___y_843_, v___y_844_, v___y_845_, v___y_846_, lean_box(0));
if (lean_obj_tag(v___x_856_) == 0)
{
uint8_t v___x_857_; uint8_t v___x_858_; lean_object* v___x_859_; 
lean_dec_ref_known(v___x_856_, 1);
v___x_857_ = 0;
v___x_858_ = 0;
v___x_859_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__14_spec__26_spec__29___redArg(v_declName_848_, v_d_853_, v_v_854_, v___f_852_, v___x_857_, v___x_858_, v___y_841_, v___y_842_, v___y_843_, v___y_844_, v___y_845_, v___y_846_);
return v___x_859_;
}
else
{
lean_dec_ref(v_v_854_);
lean_dec_ref(v_d_853_);
lean_dec_ref(v___f_852_);
lean_dec(v_declName_848_);
return v___x_856_;
}
}
else
{
lean_dec_ref(v_v_854_);
lean_dec_ref(v_d_853_);
lean_dec_ref(v___f_852_);
lean_dec(v_declName_848_);
lean_dec_ref(v_f_838_);
return v___x_855_;
}
}
else
{
lean_object* v___x_860_; lean_object* v___x_861_; 
v___x_860_ = lean_expr_instantiate_rev(v_a_840_, v_fvars_839_);
lean_dec_ref(v_fvars_839_);
lean_dec_ref(v_a_840_);
lean_inc(v___y_846_);
lean_inc_ref(v___y_845_);
lean_inc(v___y_844_);
lean_inc_ref(v___y_843_);
lean_inc(v___y_842_);
lean_inc(v___y_841_);
v___x_861_ = lean_apply_8(v_f_838_, v___x_860_, v___y_841_, v___y_842_, v___y_843_, v___y_844_, v___y_845_, v___y_846_, lean_box(0));
return v___x_861_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__14_spec__26___lam__0(lean_object* v_fvars_862_, lean_object* v_f_863_, lean_object* v_body_864_, lean_object* v_x_865_, lean_object* v___y_866_, lean_object* v___y_867_, lean_object* v___y_868_, lean_object* v___y_869_, lean_object* v___y_870_, lean_object* v___y_871_){
_start:
{
lean_object* v___x_873_; lean_object* v___x_874_; 
v___x_873_ = lean_array_push(v_fvars_862_, v_x_865_);
v___x_874_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__14_spec__26(v_f_863_, v___x_873_, v_body_864_, v___y_866_, v___y_867_, v___y_868_, v___y_869_, v___y_870_, v___y_871_);
return v___x_874_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__14_spec__26___boxed(lean_object* v_f_875_, lean_object* v_fvars_876_, lean_object* v_a_877_, lean_object* v___y_878_, lean_object* v___y_879_, lean_object* v___y_880_, lean_object* v___y_881_, lean_object* v___y_882_, lean_object* v___y_883_, lean_object* v___y_884_){
_start:
{
lean_object* v_res_885_; 
v_res_885_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__14_spec__26(v_f_875_, v_fvars_876_, v_a_877_, v___y_878_, v___y_879_, v___y_880_, v___y_881_, v___y_882_, v___y_883_);
lean_dec(v___y_883_);
lean_dec_ref(v___y_882_);
lean_dec(v___y_881_);
lean_dec_ref(v___y_880_);
lean_dec(v___y_879_);
lean_dec(v___y_878_);
return v_res_885_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__14(lean_object* v_f_886_, lean_object* v_e_887_, lean_object* v___y_888_, lean_object* v___y_889_, lean_object* v___y_890_, lean_object* v___y_891_, lean_object* v___y_892_, lean_object* v___y_893_){
_start:
{
lean_object* v___x_895_; lean_object* v___x_896_; 
v___x_895_ = ((lean_object*)(l_Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__12___closed__0));
v___x_896_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__14_spec__26(v_f_886_, v___x_895_, v_e_887_, v___y_888_, v___y_889_, v___y_890_, v___y_891_, v___y_892_, v___y_893_);
return v___x_896_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__14___boxed(lean_object* v_f_897_, lean_object* v_e_898_, lean_object* v___y_899_, lean_object* v___y_900_, lean_object* v___y_901_, lean_object* v___y_902_, lean_object* v___y_903_, lean_object* v___y_904_, lean_object* v___y_905_){
_start:
{
lean_object* v_res_906_; 
v_res_906_ = l_Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__14(v_f_897_, v_e_898_, v___y_899_, v___y_900_, v___y_901_, v___y_902_, v___y_903_, v___y_904_);
lean_dec(v___y_904_);
lean_dec_ref(v___y_903_);
lean_dec(v___y_902_);
lean_dec_ref(v___y_901_);
lean_dec(v___y_900_);
lean_dec(v___y_899_);
return v_res_906_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7___lam__0(lean_object* v_00_u03b1_907_, lean_object* v_x_908_, lean_object* v___y_909_, lean_object* v___y_910_, lean_object* v___y_911_, lean_object* v___y_912_, lean_object* v___y_913_){
_start:
{
lean_object* v___x_915_; lean_object* v___x_916_; 
v___x_915_ = lean_apply_1(v_x_908_, lean_box(0));
v___x_916_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_916_, 0, v___x_915_);
return v___x_916_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7___lam__0___boxed(lean_object* v_00_u03b1_917_, lean_object* v_x_918_, lean_object* v___y_919_, lean_object* v___y_920_, lean_object* v___y_921_, lean_object* v___y_922_, lean_object* v___y_923_, lean_object* v___y_924_){
_start:
{
lean_object* v_res_925_; 
v_res_925_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7___lam__0(v_00_u03b1_917_, v_x_918_, v___y_919_, v___y_920_, v___y_921_, v___y_922_, v___y_923_);
lean_dec(v___y_923_);
lean_dec_ref(v___y_922_);
lean_dec(v___y_921_);
lean_dec_ref(v___y_920_);
lean_dec(v___y_919_);
return v_res_925_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__10_spec__16___redArg(lean_object* v_a_926_, lean_object* v_x_927_){
_start:
{
if (lean_obj_tag(v_x_927_) == 0)
{
lean_object* v___x_928_; 
v___x_928_ = lean_box(0);
return v___x_928_;
}
else
{
lean_object* v_key_929_; lean_object* v_value_930_; lean_object* v_tail_931_; uint8_t v___x_932_; 
v_key_929_ = lean_ctor_get(v_x_927_, 0);
v_value_930_ = lean_ctor_get(v_x_927_, 1);
v_tail_931_ = lean_ctor_get(v_x_927_, 2);
v___x_932_ = lean_expr_eqv(v_key_929_, v_a_926_);
if (v___x_932_ == 0)
{
v_x_927_ = v_tail_931_;
goto _start;
}
else
{
lean_object* v___x_934_; 
lean_inc(v_value_930_);
v___x_934_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_934_, 0, v_value_930_);
return v___x_934_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__10_spec__16___redArg___boxed(lean_object* v_a_935_, lean_object* v_x_936_){
_start:
{
lean_object* v_res_937_; 
v_res_937_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__10_spec__16___redArg(v_a_935_, v_x_936_);
lean_dec(v_x_936_);
lean_dec_ref(v_a_935_);
return v_res_937_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__10___redArg(lean_object* v_m_938_, lean_object* v_a_939_){
_start:
{
lean_object* v_buckets_940_; lean_object* v___x_941_; uint64_t v___x_942_; uint64_t v___x_943_; uint64_t v___x_944_; uint64_t v_fold_945_; uint64_t v___x_946_; uint64_t v___x_947_; uint64_t v___x_948_; size_t v___x_949_; size_t v___x_950_; size_t v___x_951_; size_t v___x_952_; size_t v___x_953_; lean_object* v___x_954_; lean_object* v___x_955_; 
v_buckets_940_ = lean_ctor_get(v_m_938_, 1);
v___x_941_ = lean_array_get_size(v_buckets_940_);
v___x_942_ = l_Lean_Expr_hash(v_a_939_);
v___x_943_ = 32ULL;
v___x_944_ = lean_uint64_shift_right(v___x_942_, v___x_943_);
v_fold_945_ = lean_uint64_xor(v___x_942_, v___x_944_);
v___x_946_ = 16ULL;
v___x_947_ = lean_uint64_shift_right(v_fold_945_, v___x_946_);
v___x_948_ = lean_uint64_xor(v_fold_945_, v___x_947_);
v___x_949_ = lean_uint64_to_usize(v___x_948_);
v___x_950_ = lean_usize_of_nat(v___x_941_);
v___x_951_ = ((size_t)1ULL);
v___x_952_ = lean_usize_sub(v___x_950_, v___x_951_);
v___x_953_ = lean_usize_land(v___x_949_, v___x_952_);
v___x_954_ = lean_array_uget_borrowed(v_buckets_940_, v___x_953_);
v___x_955_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__10_spec__16___redArg(v_a_939_, v___x_954_);
return v___x_955_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__10___redArg___boxed(lean_object* v_m_956_, lean_object* v_a_957_){
_start:
{
lean_object* v_res_958_; 
v_res_958_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__10___redArg(v_m_956_, v_a_957_);
lean_dec_ref(v_a_957_);
lean_dec_ref(v_m_956_);
return v_res_958_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7___boxed(lean_object* v_fn_959_, lean_object* v_e_960_, lean_object* v_a_961_, lean_object* v___y_962_, lean_object* v___y_963_, lean_object* v___y_964_, lean_object* v___y_965_, lean_object* v___y_966_, lean_object* v___y_967_){
_start:
{
lean_object* v_res_968_; 
v_res_968_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7(v_fn_959_, v_e_960_, v_a_961_, v___y_962_, v___y_963_, v___y_964_, v___y_965_, v___y_966_);
lean_dec(v___y_966_);
lean_dec_ref(v___y_965_);
lean_dec(v___y_964_);
lean_dec_ref(v___y_963_);
lean_dec(v___y_962_);
lean_dec(v_a_961_);
return v_res_968_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7(lean_object* v_fn_969_, lean_object* v_e_970_, lean_object* v_a_971_, lean_object* v___y_972_, lean_object* v___y_973_, lean_object* v___y_974_, lean_object* v___y_975_, lean_object* v___y_976_){
_start:
{
lean_object* v_a_979_; lean_object* v___y_991_; lean_object* v___x_993_; lean_object* v___x_994_; 
lean_inc(v_a_971_);
v___x_993_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_993_, 0, lean_box(0));
lean_closure_set(v___x_993_, 1, lean_box(0));
lean_closure_set(v___x_993_, 2, v_a_971_);
v___x_994_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7___lam__0(lean_box(0), v___x_993_, v___y_972_, v___y_973_, v___y_974_, v___y_975_, v___y_976_);
if (lean_obj_tag(v___x_994_) == 0)
{
lean_object* v_a_995_; lean_object* v___x_997_; uint8_t v_isShared_998_; uint8_t v_isSharedCheck_1031_; 
v_a_995_ = lean_ctor_get(v___x_994_, 0);
v_isSharedCheck_1031_ = !lean_is_exclusive(v___x_994_);
if (v_isSharedCheck_1031_ == 0)
{
v___x_997_ = v___x_994_;
v_isShared_998_ = v_isSharedCheck_1031_;
goto v_resetjp_996_;
}
else
{
lean_inc(v_a_995_);
lean_dec(v___x_994_);
v___x_997_ = lean_box(0);
v_isShared_998_ = v_isSharedCheck_1031_;
goto v_resetjp_996_;
}
v_resetjp_996_:
{
lean_object* v___x_999_; 
v___x_999_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__10___redArg(v_a_995_, v_e_970_);
lean_dec(v_a_995_);
if (lean_obj_tag(v___x_999_) == 0)
{
lean_object* v___x_1000_; 
lean_del_object(v___x_997_);
lean_inc_ref(v_fn_969_);
lean_inc(v___y_976_);
lean_inc_ref(v___y_975_);
lean_inc(v___y_974_);
lean_inc_ref(v___y_973_);
lean_inc(v___y_972_);
lean_inc_ref(v_e_970_);
v___x_1000_ = lean_apply_7(v_fn_969_, v_e_970_, v___y_972_, v___y_973_, v___y_974_, v___y_975_, v___y_976_, lean_box(0));
if (lean_obj_tag(v___x_1000_) == 0)
{
lean_object* v_a_1001_; uint8_t v___x_1002_; 
v_a_1001_ = lean_ctor_get(v___x_1000_, 0);
lean_inc(v_a_1001_);
lean_dec_ref_known(v___x_1000_, 1);
v___x_1002_ = lean_unbox(v_a_1001_);
lean_dec(v_a_1001_);
if (v___x_1002_ == 0)
{
lean_object* v___x_1003_; 
lean_dec_ref(v_fn_969_);
v___x_1003_ = lean_box(0);
v_a_979_ = v___x_1003_;
goto v___jp_978_;
}
else
{
switch(lean_obj_tag(v_e_970_))
{
case 7:
{
lean_object* v___x_1004_; lean_object* v___x_1005_; 
v___x_1004_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7___boxed), 9, 1);
lean_closure_set(v___x_1004_, 0, v_fn_969_);
lean_inc_ref(v_e_970_);
v___x_1005_ = l_Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__12(v___x_1004_, v_e_970_, v_a_971_, v___y_972_, v___y_973_, v___y_974_, v___y_975_, v___y_976_);
v___y_991_ = v___x_1005_;
goto v___jp_990_;
}
case 6:
{
lean_object* v___x_1006_; lean_object* v___x_1007_; 
v___x_1006_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7___boxed), 9, 1);
lean_closure_set(v___x_1006_, 0, v_fn_969_);
lean_inc_ref(v_e_970_);
v___x_1007_ = l_Lean_Meta_visitLambda___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__13(v___x_1006_, v_e_970_, v_a_971_, v___y_972_, v___y_973_, v___y_974_, v___y_975_, v___y_976_);
v___y_991_ = v___x_1007_;
goto v___jp_990_;
}
case 8:
{
lean_object* v___x_1008_; lean_object* v___x_1009_; 
v___x_1008_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7___boxed), 9, 1);
lean_closure_set(v___x_1008_, 0, v_fn_969_);
lean_inc_ref(v_e_970_);
v___x_1009_ = l_Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__14(v___x_1008_, v_e_970_, v_a_971_, v___y_972_, v___y_973_, v___y_974_, v___y_975_, v___y_976_);
v___y_991_ = v___x_1009_;
goto v___jp_990_;
}
case 5:
{
lean_object* v_fn_1010_; lean_object* v_arg_1011_; lean_object* v___x_1012_; 
v_fn_1010_ = lean_ctor_get(v_e_970_, 0);
v_arg_1011_ = lean_ctor_get(v_e_970_, 1);
lean_inc_ref(v_fn_1010_);
lean_inc_ref(v_fn_969_);
v___x_1012_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7(v_fn_969_, v_fn_1010_, v_a_971_, v___y_972_, v___y_973_, v___y_974_, v___y_975_, v___y_976_);
if (lean_obj_tag(v___x_1012_) == 0)
{
lean_object* v___x_1013_; 
lean_dec_ref_known(v___x_1012_, 1);
lean_inc_ref(v_arg_1011_);
v___x_1013_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7(v_fn_969_, v_arg_1011_, v_a_971_, v___y_972_, v___y_973_, v___y_974_, v___y_975_, v___y_976_);
v___y_991_ = v___x_1013_;
goto v___jp_990_;
}
else
{
lean_dec_ref_known(v_e_970_, 2);
lean_dec_ref(v_fn_969_);
return v___x_1012_;
}
}
case 10:
{
lean_object* v_expr_1014_; lean_object* v___x_1015_; 
v_expr_1014_ = lean_ctor_get(v_e_970_, 1);
lean_inc_ref(v_expr_1014_);
v___x_1015_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7(v_fn_969_, v_expr_1014_, v_a_971_, v___y_972_, v___y_973_, v___y_974_, v___y_975_, v___y_976_);
v___y_991_ = v___x_1015_;
goto v___jp_990_;
}
case 11:
{
lean_object* v_struct_1016_; lean_object* v___x_1017_; 
v_struct_1016_ = lean_ctor_get(v_e_970_, 2);
lean_inc_ref(v_struct_1016_);
v___x_1017_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7(v_fn_969_, v_struct_1016_, v_a_971_, v___y_972_, v___y_973_, v___y_974_, v___y_975_, v___y_976_);
v___y_991_ = v___x_1017_;
goto v___jp_990_;
}
default: 
{
lean_object* v___x_1018_; 
lean_dec_ref(v_fn_969_);
v___x_1018_ = lean_box(0);
v_a_979_ = v___x_1018_;
goto v___jp_978_;
}
}
}
}
else
{
lean_object* v_a_1019_; lean_object* v___x_1021_; uint8_t v_isShared_1022_; uint8_t v_isSharedCheck_1026_; 
lean_dec_ref(v_e_970_);
lean_dec_ref(v_fn_969_);
v_a_1019_ = lean_ctor_get(v___x_1000_, 0);
v_isSharedCheck_1026_ = !lean_is_exclusive(v___x_1000_);
if (v_isSharedCheck_1026_ == 0)
{
v___x_1021_ = v___x_1000_;
v_isShared_1022_ = v_isSharedCheck_1026_;
goto v_resetjp_1020_;
}
else
{
lean_inc(v_a_1019_);
lean_dec(v___x_1000_);
v___x_1021_ = lean_box(0);
v_isShared_1022_ = v_isSharedCheck_1026_;
goto v_resetjp_1020_;
}
v_resetjp_1020_:
{
lean_object* v___x_1024_; 
if (v_isShared_1022_ == 0)
{
v___x_1024_ = v___x_1021_;
goto v_reusejp_1023_;
}
else
{
lean_object* v_reuseFailAlloc_1025_; 
v_reuseFailAlloc_1025_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1025_, 0, v_a_1019_);
v___x_1024_ = v_reuseFailAlloc_1025_;
goto v_reusejp_1023_;
}
v_reusejp_1023_:
{
return v___x_1024_;
}
}
}
}
else
{
lean_object* v_val_1027_; lean_object* v___x_1029_; 
lean_dec_ref(v_e_970_);
lean_dec_ref(v_fn_969_);
v_val_1027_ = lean_ctor_get(v___x_999_, 0);
lean_inc(v_val_1027_);
lean_dec_ref_known(v___x_999_, 1);
if (v_isShared_998_ == 0)
{
lean_ctor_set(v___x_997_, 0, v_val_1027_);
v___x_1029_ = v___x_997_;
goto v_reusejp_1028_;
}
else
{
lean_object* v_reuseFailAlloc_1030_; 
v_reuseFailAlloc_1030_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1030_, 0, v_val_1027_);
v___x_1029_ = v_reuseFailAlloc_1030_;
goto v_reusejp_1028_;
}
v_reusejp_1028_:
{
return v___x_1029_;
}
}
}
}
else
{
lean_object* v_a_1032_; lean_object* v___x_1034_; uint8_t v_isShared_1035_; uint8_t v_isSharedCheck_1039_; 
lean_dec_ref(v_e_970_);
lean_dec_ref(v_fn_969_);
v_a_1032_ = lean_ctor_get(v___x_994_, 0);
v_isSharedCheck_1039_ = !lean_is_exclusive(v___x_994_);
if (v_isSharedCheck_1039_ == 0)
{
v___x_1034_ = v___x_994_;
v_isShared_1035_ = v_isSharedCheck_1039_;
goto v_resetjp_1033_;
}
else
{
lean_inc(v_a_1032_);
lean_dec(v___x_994_);
v___x_1034_ = lean_box(0);
v_isShared_1035_ = v_isSharedCheck_1039_;
goto v_resetjp_1033_;
}
v_resetjp_1033_:
{
lean_object* v___x_1037_; 
if (v_isShared_1035_ == 0)
{
v___x_1037_ = v___x_1034_;
goto v_reusejp_1036_;
}
else
{
lean_object* v_reuseFailAlloc_1038_; 
v_reuseFailAlloc_1038_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1038_, 0, v_a_1032_);
v___x_1037_ = v_reuseFailAlloc_1038_;
goto v_reusejp_1036_;
}
v_reusejp_1036_:
{
return v___x_1037_;
}
}
}
v___jp_978_:
{
lean_object* v___f_980_; lean_object* v___x_981_; 
lean_inc(v_a_971_);
v___f_980_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7___lam__1___boxed), 4, 3);
lean_closure_set(v___f_980_, 0, v_a_971_);
lean_closure_set(v___f_980_, 1, v_e_970_);
lean_closure_set(v___f_980_, 2, v_a_979_);
v___x_981_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7___lam__0(lean_box(0), v___f_980_, v___y_972_, v___y_973_, v___y_974_, v___y_975_, v___y_976_);
if (lean_obj_tag(v___x_981_) == 0)
{
lean_object* v___x_983_; uint8_t v_isShared_984_; uint8_t v_isSharedCheck_988_; 
v_isSharedCheck_988_ = !lean_is_exclusive(v___x_981_);
if (v_isSharedCheck_988_ == 0)
{
lean_object* v_unused_989_; 
v_unused_989_ = lean_ctor_get(v___x_981_, 0);
lean_dec(v_unused_989_);
v___x_983_ = v___x_981_;
v_isShared_984_ = v_isSharedCheck_988_;
goto v_resetjp_982_;
}
else
{
lean_dec(v___x_981_);
v___x_983_ = lean_box(0);
v_isShared_984_ = v_isSharedCheck_988_;
goto v_resetjp_982_;
}
v_resetjp_982_:
{
lean_object* v___x_986_; 
if (v_isShared_984_ == 0)
{
lean_ctor_set(v___x_983_, 0, v_a_979_);
v___x_986_ = v___x_983_;
goto v_reusejp_985_;
}
else
{
lean_object* v_reuseFailAlloc_987_; 
v_reuseFailAlloc_987_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_987_, 0, v_a_979_);
v___x_986_ = v_reuseFailAlloc_987_;
goto v_reusejp_985_;
}
v_reusejp_985_:
{
return v___x_986_;
}
}
}
else
{
return v___x_981_;
}
}
v___jp_990_:
{
if (lean_obj_tag(v___y_991_) == 0)
{
lean_object* v_a_992_; 
v_a_992_ = lean_ctor_get(v___y_991_, 0);
lean_inc(v_a_992_);
lean_dec_ref_known(v___y_991_, 1);
v_a_979_ = v_a_992_;
goto v___jp_978_;
}
else
{
lean_dec_ref(v_e_970_);
return v___y_991_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4___lam__0(lean_object* v_00_u03b1_1040_, lean_object* v_x_1041_, lean_object* v___y_1042_, lean_object* v___y_1043_, lean_object* v___y_1044_, lean_object* v___y_1045_, lean_object* v___y_1046_){
_start:
{
lean_object* v___x_1048_; lean_object* v___x_1049_; 
v___x_1048_ = lean_apply_1(v_x_1041_, lean_box(0));
v___x_1049_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1049_, 0, v___x_1048_);
return v___x_1049_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4___lam__0___boxed(lean_object* v_00_u03b1_1050_, lean_object* v_x_1051_, lean_object* v___y_1052_, lean_object* v___y_1053_, lean_object* v___y_1054_, lean_object* v___y_1055_, lean_object* v___y_1056_, lean_object* v___y_1057_){
_start:
{
lean_object* v_res_1058_; 
v_res_1058_ = l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4___lam__0(v_00_u03b1_1050_, v_x_1051_, v___y_1052_, v___y_1053_, v___y_1054_, v___y_1055_, v___y_1056_);
lean_dec(v___y_1056_);
lean_dec_ref(v___y_1055_);
lean_dec(v___y_1054_);
lean_dec_ref(v___y_1053_);
lean_dec(v___y_1052_);
return v_res_1058_;
}
}
static lean_object* _init_l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4___closed__0(void){
_start:
{
lean_object* v___x_1059_; lean_object* v___x_1060_; lean_object* v___x_1061_; 
v___x_1059_ = lean_box(0);
v___x_1060_ = lean_unsigned_to_nat(16u);
v___x_1061_ = lean_mk_array(v___x_1060_, v___x_1059_);
return v___x_1061_;
}
}
static lean_object* _init_l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4___closed__1(void){
_start:
{
lean_object* v___x_1062_; lean_object* v___x_1063_; lean_object* v___x_1064_; 
v___x_1062_ = lean_obj_once(&l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4___closed__0, &l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4___closed__0_once, _init_l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4___closed__0);
v___x_1063_ = lean_unsigned_to_nat(0u);
v___x_1064_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1064_, 0, v___x_1063_);
lean_ctor_set(v___x_1064_, 1, v___x_1062_);
return v___x_1064_;
}
}
static lean_object* _init_l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4___closed__2(void){
_start:
{
lean_object* v___x_1065_; lean_object* v___x_1066_; 
v___x_1065_ = lean_obj_once(&l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4___closed__1, &l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4___closed__1_once, _init_l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4___closed__1);
v___x_1066_ = lean_alloc_closure((void*)(l_ST_Prim_mkRef___boxed), 4, 3);
lean_closure_set(v___x_1066_, 0, lean_box(0));
lean_closure_set(v___x_1066_, 1, lean_box(0));
lean_closure_set(v___x_1066_, 2, v___x_1065_);
return v___x_1066_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4(lean_object* v_input_1067_, lean_object* v_fn_1068_, lean_object* v___y_1069_, lean_object* v___y_1070_, lean_object* v___y_1071_, lean_object* v___y_1072_, lean_object* v___y_1073_){
_start:
{
lean_object* v___x_1075_; lean_object* v___x_1076_; lean_object* v_a_1077_; lean_object* v___x_1078_; 
v___x_1075_ = lean_obj_once(&l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4___closed__2, &l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4___closed__2_once, _init_l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4___closed__2);
v___x_1076_ = l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4___lam__0(lean_box(0), v___x_1075_, v___y_1069_, v___y_1070_, v___y_1071_, v___y_1072_, v___y_1073_);
v_a_1077_ = lean_ctor_get(v___x_1076_, 0);
lean_inc(v_a_1077_);
lean_dec_ref(v___x_1076_);
v___x_1078_ = l___private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7(v_fn_1068_, v_input_1067_, v_a_1077_, v___y_1069_, v___y_1070_, v___y_1071_, v___y_1072_, v___y_1073_);
if (lean_obj_tag(v___x_1078_) == 0)
{
lean_object* v_a_1079_; lean_object* v___x_1080_; lean_object* v___x_1081_; lean_object* v___x_1083_; uint8_t v_isShared_1084_; uint8_t v_isSharedCheck_1088_; 
v_a_1079_ = lean_ctor_get(v___x_1078_, 0);
lean_inc(v_a_1079_);
lean_dec_ref_known(v___x_1078_, 1);
v___x_1080_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_1080_, 0, lean_box(0));
lean_closure_set(v___x_1080_, 1, lean_box(0));
lean_closure_set(v___x_1080_, 2, v_a_1077_);
v___x_1081_ = l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4___lam__0(lean_box(0), v___x_1080_, v___y_1069_, v___y_1070_, v___y_1071_, v___y_1072_, v___y_1073_);
v_isSharedCheck_1088_ = !lean_is_exclusive(v___x_1081_);
if (v_isSharedCheck_1088_ == 0)
{
lean_object* v_unused_1089_; 
v_unused_1089_ = lean_ctor_get(v___x_1081_, 0);
lean_dec(v_unused_1089_);
v___x_1083_ = v___x_1081_;
v_isShared_1084_ = v_isSharedCheck_1088_;
goto v_resetjp_1082_;
}
else
{
lean_dec(v___x_1081_);
v___x_1083_ = lean_box(0);
v_isShared_1084_ = v_isSharedCheck_1088_;
goto v_resetjp_1082_;
}
v_resetjp_1082_:
{
lean_object* v___x_1086_; 
if (v_isShared_1084_ == 0)
{
lean_ctor_set(v___x_1083_, 0, v_a_1079_);
v___x_1086_ = v___x_1083_;
goto v_reusejp_1085_;
}
else
{
lean_object* v_reuseFailAlloc_1087_; 
v_reuseFailAlloc_1087_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1087_, 0, v_a_1079_);
v___x_1086_ = v_reuseFailAlloc_1087_;
goto v_reusejp_1085_;
}
v_reusejp_1085_:
{
return v___x_1086_;
}
}
}
else
{
lean_dec(v_a_1077_);
return v___x_1078_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4___boxed(lean_object* v_input_1090_, lean_object* v_fn_1091_, lean_object* v___y_1092_, lean_object* v___y_1093_, lean_object* v___y_1094_, lean_object* v___y_1095_, lean_object* v___y_1096_, lean_object* v___y_1097_){
_start:
{
lean_object* v_res_1098_; 
v_res_1098_ = l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4(v_input_1090_, v_fn_1091_, v___y_1092_, v___y_1093_, v___y_1094_, v___y_1095_, v___y_1096_);
lean_dec(v___y_1096_);
lean_dec_ref(v___y_1095_);
lean_dec(v___y_1094_);
lean_dec_ref(v___y_1093_);
lean_dec(v___y_1092_);
return v_res_1098_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3(lean_object* v_input_1099_, lean_object* v_fn_1100_, lean_object* v___y_1101_, lean_object* v___y_1102_, lean_object* v___y_1103_, lean_object* v___y_1104_, lean_object* v___y_1105_){
_start:
{
lean_object* v___f_1107_; lean_object* v___x_1108_; 
v___f_1107_ = lean_alloc_closure((void*)(l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3___lam__0___boxed), 8, 1);
lean_closure_set(v___f_1107_, 0, v_fn_1100_);
v___x_1108_ = l_Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4(v_input_1099_, v___f_1107_, v___y_1101_, v___y_1102_, v___y_1103_, v___y_1104_, v___y_1105_);
return v___x_1108_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3___boxed(lean_object* v_input_1109_, lean_object* v_fn_1110_, lean_object* v___y_1111_, lean_object* v___y_1112_, lean_object* v___y_1113_, lean_object* v___y_1114_, lean_object* v___y_1115_, lean_object* v___y_1116_){
_start:
{
lean_object* v_res_1117_; 
v_res_1117_ = l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3(v_input_1109_, v_fn_1110_, v___y_1111_, v___y_1112_, v___y_1113_, v___y_1114_, v___y_1115_);
lean_dec(v___y_1115_);
lean_dec_ref(v___y_1114_);
lean_dec(v___y_1113_);
lean_dec_ref(v___y_1112_);
lean_dec(v___y_1111_);
return v_res_1117_;
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__4_spec__7(lean_object* v_fn_1118_, lean_object* v_x_1119_, lean_object* v_x_1120_, lean_object* v___y_1121_, lean_object* v___y_1122_, lean_object* v___y_1123_, lean_object* v___y_1124_, lean_object* v___y_1125_){
_start:
{
if (lean_obj_tag(v_x_1120_) == 0)
{
lean_object* v___x_1127_; 
lean_dec_ref(v_fn_1118_);
v___x_1127_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1127_, 0, v_x_1119_);
return v___x_1127_;
}
else
{
lean_object* v_head_1128_; lean_object* v_toConstantVal_1129_; lean_object* v_tail_1130_; lean_object* v_value_1131_; lean_object* v_type_1132_; lean_object* v___x_1133_; 
v_head_1128_ = lean_ctor_get(v_x_1120_, 0);
lean_inc(v_head_1128_);
v_toConstantVal_1129_ = lean_ctor_get(v_head_1128_, 0);
lean_inc_ref(v_toConstantVal_1129_);
v_tail_1130_ = lean_ctor_get(v_x_1120_, 1);
lean_inc(v_tail_1130_);
lean_dec_ref_known(v_x_1120_, 2);
v_value_1131_ = lean_ctor_get(v_head_1128_, 1);
lean_inc_ref(v_value_1131_);
lean_dec(v_head_1128_);
v_type_1132_ = lean_ctor_get(v_toConstantVal_1129_, 2);
lean_inc_ref(v_type_1132_);
lean_dec_ref(v_toConstantVal_1129_);
lean_inc_ref(v_fn_1118_);
v___x_1133_ = l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3(v_type_1132_, v_fn_1118_, v___y_1121_, v___y_1122_, v___y_1123_, v___y_1124_, v___y_1125_);
if (lean_obj_tag(v___x_1133_) == 0)
{
lean_object* v___x_1134_; 
lean_dec_ref_known(v___x_1133_, 1);
lean_inc_ref(v_fn_1118_);
v___x_1134_ = l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3(v_value_1131_, v_fn_1118_, v___y_1121_, v___y_1122_, v___y_1123_, v___y_1124_, v___y_1125_);
if (lean_obj_tag(v___x_1134_) == 0)
{
lean_object* v_a_1135_; 
v_a_1135_ = lean_ctor_get(v___x_1134_, 0);
lean_inc(v_a_1135_);
lean_dec_ref_known(v___x_1134_, 1);
v_x_1119_ = v_a_1135_;
v_x_1120_ = v_tail_1130_;
goto _start;
}
else
{
lean_dec(v_tail_1130_);
lean_dec_ref(v_fn_1118_);
return v___x_1134_;
}
}
else
{
lean_dec_ref(v_value_1131_);
lean_dec(v_tail_1130_);
lean_dec_ref(v_fn_1118_);
return v___x_1133_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__4_spec__7___boxed(lean_object* v_fn_1137_, lean_object* v_x_1138_, lean_object* v_x_1139_, lean_object* v___y_1140_, lean_object* v___y_1141_, lean_object* v___y_1142_, lean_object* v___y_1143_, lean_object* v___y_1144_, lean_object* v___y_1145_){
_start:
{
lean_object* v_res_1146_; 
v_res_1146_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__4_spec__7(v_fn_1137_, v_x_1138_, v_x_1139_, v___y_1140_, v___y_1141_, v___y_1142_, v___y_1143_, v___y_1144_);
lean_dec(v___y_1144_);
lean_dec_ref(v___y_1143_);
lean_dec(v___y_1142_);
lean_dec_ref(v___y_1141_);
lean_dec(v___y_1140_);
return v_res_1146_;
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__4_spec__6(lean_object* v_fn_1147_, lean_object* v_x_1148_, lean_object* v_x_1149_, lean_object* v___y_1150_, lean_object* v___y_1151_, lean_object* v___y_1152_, lean_object* v___y_1153_, lean_object* v___y_1154_){
_start:
{
if (lean_obj_tag(v_x_1149_) == 0)
{
lean_object* v___x_1156_; 
lean_dec_ref(v_fn_1147_);
v___x_1156_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1156_, 0, v_x_1148_);
return v___x_1156_;
}
else
{
lean_object* v_head_1157_; lean_object* v_tail_1158_; lean_object* v_type_1159_; lean_object* v___x_1160_; 
v_head_1157_ = lean_ctor_get(v_x_1149_, 0);
lean_inc(v_head_1157_);
v_tail_1158_ = lean_ctor_get(v_x_1149_, 1);
lean_inc(v_tail_1158_);
lean_dec_ref_known(v_x_1149_, 2);
v_type_1159_ = lean_ctor_get(v_head_1157_, 1);
lean_inc_ref(v_type_1159_);
lean_dec(v_head_1157_);
lean_inc_ref(v_fn_1147_);
v___x_1160_ = l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3(v_type_1159_, v_fn_1147_, v___y_1150_, v___y_1151_, v___y_1152_, v___y_1153_, v___y_1154_);
if (lean_obj_tag(v___x_1160_) == 0)
{
lean_object* v_a_1161_; 
v_a_1161_ = lean_ctor_get(v___x_1160_, 0);
lean_inc(v_a_1161_);
lean_dec_ref_known(v___x_1160_, 1);
v_x_1148_ = v_a_1161_;
v_x_1149_ = v_tail_1158_;
goto _start;
}
else
{
lean_dec(v_tail_1158_);
lean_dec_ref(v_fn_1147_);
return v___x_1160_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__4_spec__6___boxed(lean_object* v_fn_1163_, lean_object* v_x_1164_, lean_object* v_x_1165_, lean_object* v___y_1166_, lean_object* v___y_1167_, lean_object* v___y_1168_, lean_object* v___y_1169_, lean_object* v___y_1170_, lean_object* v___y_1171_){
_start:
{
lean_object* v_res_1172_; 
v_res_1172_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__4_spec__6(v_fn_1163_, v_x_1164_, v_x_1165_, v___y_1166_, v___y_1167_, v___y_1168_, v___y_1169_, v___y_1170_);
lean_dec(v___y_1170_);
lean_dec_ref(v___y_1169_);
lean_dec(v___y_1168_);
lean_dec_ref(v___y_1167_);
lean_dec(v___y_1166_);
return v_res_1172_;
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__4_spec__8(lean_object* v_fn_1173_, lean_object* v_x_1174_, lean_object* v_x_1175_, lean_object* v___y_1176_, lean_object* v___y_1177_, lean_object* v___y_1178_, lean_object* v___y_1179_, lean_object* v___y_1180_){
_start:
{
if (lean_obj_tag(v_x_1175_) == 0)
{
lean_object* v___x_1182_; 
lean_dec_ref(v_fn_1173_);
v___x_1182_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1182_, 0, v_x_1174_);
return v___x_1182_;
}
else
{
lean_object* v_head_1183_; lean_object* v_tail_1184_; lean_object* v_type_1185_; lean_object* v_ctors_1186_; lean_object* v___x_1187_; 
v_head_1183_ = lean_ctor_get(v_x_1175_, 0);
lean_inc(v_head_1183_);
v_tail_1184_ = lean_ctor_get(v_x_1175_, 1);
lean_inc(v_tail_1184_);
lean_dec_ref_known(v_x_1175_, 2);
v_type_1185_ = lean_ctor_get(v_head_1183_, 1);
lean_inc_ref(v_type_1185_);
v_ctors_1186_ = lean_ctor_get(v_head_1183_, 2);
lean_inc(v_ctors_1186_);
lean_dec(v_head_1183_);
lean_inc_ref(v_fn_1173_);
v___x_1187_ = l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3(v_type_1185_, v_fn_1173_, v___y_1176_, v___y_1177_, v___y_1178_, v___y_1179_, v___y_1180_);
if (lean_obj_tag(v___x_1187_) == 0)
{
lean_object* v_a_1188_; lean_object* v___x_1189_; 
v_a_1188_ = lean_ctor_get(v___x_1187_, 0);
lean_inc(v_a_1188_);
lean_dec_ref_known(v___x_1187_, 1);
lean_inc_ref(v_fn_1173_);
v___x_1189_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__4_spec__6(v_fn_1173_, v_a_1188_, v_ctors_1186_, v___y_1176_, v___y_1177_, v___y_1178_, v___y_1179_, v___y_1180_);
if (lean_obj_tag(v___x_1189_) == 0)
{
lean_object* v_a_1190_; 
v_a_1190_ = lean_ctor_get(v___x_1189_, 0);
lean_inc(v_a_1190_);
lean_dec_ref_known(v___x_1189_, 1);
v_x_1174_ = v_a_1190_;
v_x_1175_ = v_tail_1184_;
goto _start;
}
else
{
lean_dec(v_tail_1184_);
lean_dec_ref(v_fn_1173_);
return v___x_1189_;
}
}
else
{
lean_dec(v_ctors_1186_);
lean_dec(v_tail_1184_);
lean_dec_ref(v_fn_1173_);
return v___x_1187_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__4_spec__8___boxed(lean_object* v_fn_1192_, lean_object* v_x_1193_, lean_object* v_x_1194_, lean_object* v___y_1195_, lean_object* v___y_1196_, lean_object* v___y_1197_, lean_object* v___y_1198_, lean_object* v___y_1199_, lean_object* v___y_1200_){
_start:
{
lean_object* v_res_1201_; 
v_res_1201_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__4_spec__8(v_fn_1192_, v_x_1193_, v_x_1194_, v___y_1195_, v___y_1196_, v___y_1197_, v___y_1198_, v___y_1199_);
lean_dec(v___y_1199_);
lean_dec_ref(v___y_1198_);
lean_dec(v___y_1197_);
lean_dec_ref(v___y_1196_);
lean_dec(v___y_1195_);
return v_res_1201_;
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__4(lean_object* v_fn_1202_, lean_object* v_d_1203_, lean_object* v_a_1204_, lean_object* v___y_1205_, lean_object* v___y_1206_, lean_object* v___y_1207_, lean_object* v___y_1208_, lean_object* v___y_1209_){
_start:
{
switch(lean_obj_tag(v_d_1203_))
{
case 0:
{
lean_object* v_val_1211_; lean_object* v_toConstantVal_1212_; lean_object* v_type_1213_; lean_object* v___x_1214_; 
v_val_1211_ = lean_ctor_get(v_d_1203_, 0);
lean_inc_ref(v_val_1211_);
lean_dec_ref_known(v_d_1203_, 1);
v_toConstantVal_1212_ = lean_ctor_get(v_val_1211_, 0);
lean_inc_ref(v_toConstantVal_1212_);
lean_dec_ref(v_val_1211_);
v_type_1213_ = lean_ctor_get(v_toConstantVal_1212_, 2);
lean_inc_ref(v_type_1213_);
lean_dec_ref(v_toConstantVal_1212_);
v___x_1214_ = l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3(v_type_1213_, v_fn_1202_, v___y_1205_, v___y_1206_, v___y_1207_, v___y_1208_, v___y_1209_);
return v___x_1214_;
}
case 4:
{
lean_object* v___x_1215_; 
lean_dec_ref(v_fn_1202_);
v___x_1215_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1215_, 0, v_a_1204_);
return v___x_1215_;
}
case 5:
{
lean_object* v_defns_1216_; lean_object* v___x_1217_; 
v_defns_1216_ = lean_ctor_get(v_d_1203_, 0);
lean_inc(v_defns_1216_);
lean_dec_ref_known(v_d_1203_, 1);
v___x_1217_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__4_spec__7(v_fn_1202_, v_a_1204_, v_defns_1216_, v___y_1205_, v___y_1206_, v___y_1207_, v___y_1208_, v___y_1209_);
return v___x_1217_;
}
case 6:
{
lean_object* v_types_1218_; lean_object* v___x_1219_; 
v_types_1218_ = lean_ctor_get(v_d_1203_, 2);
lean_inc(v_types_1218_);
lean_dec_ref_known(v_d_1203_, 3);
v___x_1219_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__4_spec__8(v_fn_1202_, v_a_1204_, v_types_1218_, v___y_1205_, v___y_1206_, v___y_1207_, v___y_1208_, v___y_1209_);
return v___x_1219_;
}
default: 
{
lean_object* v_val_1220_; lean_object* v_toConstantVal_1221_; lean_object* v_value_1222_; lean_object* v_type_1223_; lean_object* v___x_1224_; 
v_val_1220_ = lean_ctor_get(v_d_1203_, 0);
lean_inc_ref(v_val_1220_);
lean_dec(v_d_1203_);
v_toConstantVal_1221_ = lean_ctor_get(v_val_1220_, 0);
lean_inc_ref(v_toConstantVal_1221_);
v_value_1222_ = lean_ctor_get(v_val_1220_, 1);
lean_inc_ref(v_value_1222_);
lean_dec_ref(v_val_1220_);
v_type_1223_ = lean_ctor_get(v_toConstantVal_1221_, 2);
lean_inc_ref(v_type_1223_);
lean_dec_ref(v_toConstantVal_1221_);
lean_inc_ref(v_fn_1202_);
v___x_1224_ = l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3(v_type_1223_, v_fn_1202_, v___y_1205_, v___y_1206_, v___y_1207_, v___y_1208_, v___y_1209_);
if (lean_obj_tag(v___x_1224_) == 0)
{
lean_object* v___x_1225_; 
lean_dec_ref_known(v___x_1224_, 1);
v___x_1225_ = l_Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3(v_value_1222_, v_fn_1202_, v___y_1205_, v___y_1206_, v___y_1207_, v___y_1208_, v___y_1209_);
return v___x_1225_;
}
else
{
lean_dec_ref(v_value_1222_);
lean_dec_ref(v_fn_1202_);
return v___x_1224_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__4___boxed(lean_object* v_fn_1226_, lean_object* v_d_1227_, lean_object* v_a_1228_, lean_object* v___y_1229_, lean_object* v___y_1230_, lean_object* v___y_1231_, lean_object* v___y_1232_, lean_object* v___y_1233_, lean_object* v___y_1234_){
_start:
{
lean_object* v_res_1235_; 
v_res_1235_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__4(v_fn_1226_, v_d_1227_, v_a_1228_, v___y_1229_, v___y_1230_, v___y_1231_, v___y_1232_, v___y_1233_);
lean_dec(v___y_1233_);
lean_dec_ref(v___y_1232_);
lean_dec(v___y_1231_);
lean_dec_ref(v___y_1230_);
lean_dec(v___y_1229_);
return v_res_1235_;
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2(lean_object* v_decl_1236_, lean_object* v_fn_1237_, lean_object* v___y_1238_, lean_object* v___y_1239_, lean_object* v___y_1240_, lean_object* v___y_1241_, lean_object* v___y_1242_){
_start:
{
lean_object* v___x_1244_; lean_object* v___x_1245_; 
v___x_1244_ = lean_box(0);
v___x_1245_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__4(v_fn_1237_, v_decl_1236_, v___x_1244_, v___y_1238_, v___y_1239_, v___y_1240_, v___y_1241_, v___y_1242_);
return v___x_1245_;
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2___boxed(lean_object* v_decl_1246_, lean_object* v_fn_1247_, lean_object* v___y_1248_, lean_object* v___y_1249_, lean_object* v___y_1250_, lean_object* v___y_1251_, lean_object* v___y_1252_, lean_object* v___y_1253_){
_start:
{
lean_object* v_res_1254_; 
v_res_1254_ = l_Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2(v_decl_1246_, v_fn_1247_, v___y_1248_, v___y_1249_, v___y_1250_, v___y_1251_, v___y_1252_);
lean_dec(v___y_1252_);
lean_dec_ref(v___y_1251_);
lean_dec(v___y_1250_);
lean_dec_ref(v___y_1249_);
lean_dec(v___y_1248_);
return v_res_1254_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_1255_; lean_object* v___x_1256_; 
v___x_1255_ = lean_obj_once(&l_Lean_snapshotEnvLinterOptions___closed__0, &l_Lean_snapshotEnvLinterOptions___closed__0_once, _init_l_Lean_snapshotEnvLinterOptions___closed__0);
v___x_1256_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1256_, 0, v___x_1255_);
return v___x_1256_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1_spec__1___redArg(){
_start:
{
lean_object* v___x_1258_; 
v___x_1258_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1_spec__1___redArg___closed__0);
return v___x_1258_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1_spec__1___redArg___boxed(lean_object* v___dummy_1259_){
_start:
{
lean_object* v_res_1260_; 
v_res_1260_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1_spec__1___redArg();
return v_res_1260_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_warnIfUsesSorry_spec__4(lean_object* v_as_1264_, size_t v_sz_1265_, size_t v_i_1266_, lean_object* v_b_1267_){
_start:
{
uint8_t v___x_1268_; 
v___x_1268_ = lean_usize_dec_lt(v_i_1266_, v_sz_1265_);
if (v___x_1268_ == 0)
{
lean_inc_ref(v_b_1267_);
return v_b_1267_;
}
else
{
lean_object* v_a_1269_; lean_object* v_fst_1270_; lean_object* v___x_1271_; uint8_t v___x_1272_; 
v_a_1269_ = lean_array_uget_borrowed(v_as_1264_, v_i_1266_);
v_fst_1270_ = lean_ctor_get(v_a_1269_, 0);
v___x_1271_ = lean_box(0);
v___x_1272_ = lean_unbox(v_fst_1270_);
if (v___x_1272_ == 0)
{
lean_object* v___x_1273_; size_t v___x_1274_; size_t v___x_1275_; 
v___x_1273_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_warnIfUsesSorry_spec__4___closed__0));
v___x_1274_ = ((size_t)1ULL);
v___x_1275_ = lean_usize_add(v_i_1266_, v___x_1274_);
v_i_1266_ = v___x_1275_;
v_b_1267_ = v___x_1273_;
goto _start;
}
else
{
lean_object* v___x_1277_; lean_object* v___x_1278_; lean_object* v___x_1279_; 
lean_inc(v_a_1269_);
v___x_1277_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1277_, 0, v_a_1269_);
v___x_1278_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1278_, 0, v___x_1277_);
v___x_1279_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1279_, 0, v___x_1278_);
lean_ctor_set(v___x_1279_, 1, v___x_1271_);
return v___x_1279_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_warnIfUsesSorry_spec__4___boxed(lean_object* v_as_1280_, lean_object* v_sz_1281_, lean_object* v_i_1282_, lean_object* v_b_1283_){
_start:
{
size_t v_sz_boxed_1284_; size_t v_i_boxed_1285_; lean_object* v_res_1286_; 
v_sz_boxed_1284_ = lean_unbox_usize(v_sz_1281_);
lean_dec(v_sz_1281_);
v_i_boxed_1285_ = lean_unbox_usize(v_i_1282_);
lean_dec(v_i_1282_);
v_res_1286_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_warnIfUsesSorry_spec__4(v_as_1280_, v_sz_boxed_1284_, v_i_boxed_1285_, v_b_1283_);
lean_dec_ref(v_b_1283_);
lean_dec_ref(v_as_1280_);
return v_res_1286_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11_spec__14___closed__0(void){
_start:
{
lean_object* v___x_1287_; lean_object* v___x_1288_; 
v___x_1287_ = lean_obj_once(&l_Lean_snapshotEnvLinterOptions___closed__0, &l_Lean_snapshotEnvLinterOptions___closed__0_once, _init_l_Lean_snapshotEnvLinterOptions___closed__0);
v___x_1288_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1288_, 0, v___x_1287_);
return v___x_1288_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11_spec__14___closed__1(void){
_start:
{
lean_object* v___x_1289_; lean_object* v___x_1290_; lean_object* v___x_1291_; 
v___x_1289_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11_spec__14___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11_spec__14___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11_spec__14___closed__0);
v___x_1290_ = lean_unsigned_to_nat(0u);
v___x_1291_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_1291_, 0, v___x_1290_);
lean_ctor_set(v___x_1291_, 1, v___x_1290_);
lean_ctor_set(v___x_1291_, 2, v___x_1290_);
lean_ctor_set(v___x_1291_, 3, v___x_1290_);
lean_ctor_set(v___x_1291_, 4, v___x_1289_);
lean_ctor_set(v___x_1291_, 5, v___x_1289_);
lean_ctor_set(v___x_1291_, 6, v___x_1289_);
lean_ctor_set(v___x_1291_, 7, v___x_1289_);
lean_ctor_set(v___x_1291_, 8, v___x_1289_);
lean_ctor_set(v___x_1291_, 9, v___x_1289_);
lean_ctor_set(v___x_1291_, 10, v___x_1289_);
return v___x_1291_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11_spec__14___closed__2(void){
_start:
{
lean_object* v___x_1292_; lean_object* v___x_1293_; lean_object* v___x_1294_; 
v___x_1292_ = lean_unsigned_to_nat(32u);
v___x_1293_ = lean_mk_empty_array_with_capacity(v___x_1292_);
v___x_1294_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1294_, 0, v___x_1293_);
return v___x_1294_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11_spec__14___closed__3(void){
_start:
{
size_t v___x_1295_; lean_object* v___x_1296_; lean_object* v___x_1297_; lean_object* v___x_1298_; lean_object* v___x_1299_; lean_object* v___x_1300_; 
v___x_1295_ = ((size_t)5ULL);
v___x_1296_ = lean_unsigned_to_nat(0u);
v___x_1297_ = lean_unsigned_to_nat(32u);
v___x_1298_ = lean_mk_empty_array_with_capacity(v___x_1297_);
v___x_1299_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11_spec__14___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11_spec__14___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11_spec__14___closed__2);
v___x_1300_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1300_, 0, v___x_1299_);
lean_ctor_set(v___x_1300_, 1, v___x_1298_);
lean_ctor_set(v___x_1300_, 2, v___x_1296_);
lean_ctor_set(v___x_1300_, 3, v___x_1296_);
lean_ctor_set_usize(v___x_1300_, 4, v___x_1295_);
return v___x_1300_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11_spec__14___closed__4(void){
_start:
{
lean_object* v___x_1301_; lean_object* v___x_1302_; lean_object* v___x_1303_; lean_object* v___x_1304_; 
v___x_1301_ = lean_box(1);
v___x_1302_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11_spec__14___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11_spec__14___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11_spec__14___closed__3);
v___x_1303_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11_spec__14___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11_spec__14___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11_spec__14___closed__0);
v___x_1304_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1304_, 0, v___x_1303_);
lean_ctor_set(v___x_1304_, 1, v___x_1302_);
lean_ctor_set(v___x_1304_, 2, v___x_1301_);
return v___x_1304_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11_spec__14(lean_object* v_msgData_1305_, lean_object* v___y_1306_, lean_object* v___y_1307_){
_start:
{
lean_object* v___x_1309_; lean_object* v_toCold_1310_; lean_object* v_env_1311_; lean_object* v_options_1312_; uint8_t v___x_1313_; lean_object* v_env_1314_; lean_object* v___x_1315_; lean_object* v___x_1316_; lean_object* v___x_1317_; lean_object* v___x_1318_; lean_object* v___x_1319_; 
v___x_1309_ = lean_st_ref_get(v___y_1307_);
v_toCold_1310_ = lean_ctor_get(v___y_1306_, 0);
v_env_1311_ = lean_ctor_get(v___x_1309_, 0);
lean_inc_ref(v_env_1311_);
lean_dec(v___x_1309_);
v_options_1312_ = lean_ctor_get(v_toCold_1310_, 2);
v___x_1313_ = 0;
v_env_1314_ = l_Lean_Environment_setRecordingDeps(v_env_1311_, v___x_1313_);
v___x_1315_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11_spec__14___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11_spec__14___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11_spec__14___closed__1);
v___x_1316_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11_spec__14___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11_spec__14___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11_spec__14___closed__4);
lean_inc_ref(v_options_1312_);
v___x_1317_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1317_, 0, v_env_1314_);
lean_ctor_set(v___x_1317_, 1, v___x_1315_);
lean_ctor_set(v___x_1317_, 2, v___x_1316_);
lean_ctor_set(v___x_1317_, 3, v_options_1312_);
v___x_1318_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1318_, 0, v___x_1317_);
lean_ctor_set(v___x_1318_, 1, v_msgData_1305_);
v___x_1319_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1319_, 0, v___x_1318_);
return v___x_1319_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11_spec__14___boxed(lean_object* v_msgData_1320_, lean_object* v___y_1321_, lean_object* v___y_1322_, lean_object* v___y_1323_){
_start:
{
lean_object* v_res_1324_; 
v_res_1324_ = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11_spec__14(v_msgData_1320_, v___y_1321_, v___y_1322_);
lean_dec(v___y_1322_);
lean_dec_ref(v___y_1321_);
return v_res_1324_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11___lam__0(uint8_t v_suppressElabErrors_1333_, lean_object* v_x_1334_){
_start:
{
if (lean_obj_tag(v_x_1334_) == 1)
{
lean_object* v_pre_1335_; 
v_pre_1335_ = lean_ctor_get(v_x_1334_, 0);
switch(lean_obj_tag(v_pre_1335_))
{
case 1:
{
lean_object* v_pre_1336_; 
v_pre_1336_ = lean_ctor_get(v_pre_1335_, 0);
switch(lean_obj_tag(v_pre_1336_))
{
case 0:
{
lean_object* v_str_1337_; lean_object* v_str_1338_; lean_object* v___x_1339_; uint8_t v___x_1340_; 
v_str_1337_ = lean_ctor_get(v_x_1334_, 1);
v_str_1338_ = lean_ctor_get(v_pre_1335_, 1);
v___x_1339_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11___lam__0___closed__0));
v___x_1340_ = lean_string_dec_eq(v_str_1338_, v___x_1339_);
if (v___x_1340_ == 0)
{
lean_object* v___x_1341_; uint8_t v___x_1342_; 
v___x_1341_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11___lam__0___closed__1));
v___x_1342_ = lean_string_dec_eq(v_str_1338_, v___x_1341_);
if (v___x_1342_ == 0)
{
return v___x_1342_;
}
else
{
lean_object* v___x_1343_; uint8_t v___x_1344_; 
v___x_1343_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11___lam__0___closed__2));
v___x_1344_ = lean_string_dec_eq(v_str_1337_, v___x_1343_);
if (v___x_1344_ == 0)
{
return v___x_1344_;
}
else
{
return v_suppressElabErrors_1333_;
}
}
}
else
{
lean_object* v___x_1345_; uint8_t v___x_1346_; 
v___x_1345_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11___lam__0___closed__3));
v___x_1346_ = lean_string_dec_eq(v_str_1337_, v___x_1345_);
if (v___x_1346_ == 0)
{
return v___x_1346_;
}
else
{
return v_suppressElabErrors_1333_;
}
}
}
case 1:
{
lean_object* v_pre_1347_; 
v_pre_1347_ = lean_ctor_get(v_pre_1336_, 0);
if (lean_obj_tag(v_pre_1347_) == 0)
{
lean_object* v_str_1348_; lean_object* v_str_1349_; lean_object* v_str_1350_; lean_object* v___x_1351_; uint8_t v___x_1352_; 
v_str_1348_ = lean_ctor_get(v_x_1334_, 1);
v_str_1349_ = lean_ctor_get(v_pre_1335_, 1);
v_str_1350_ = lean_ctor_get(v_pre_1336_, 1);
v___x_1351_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11___lam__0___closed__4));
v___x_1352_ = lean_string_dec_eq(v_str_1350_, v___x_1351_);
if (v___x_1352_ == 0)
{
return v___x_1352_;
}
else
{
lean_object* v___x_1353_; uint8_t v___x_1354_; 
v___x_1353_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11___lam__0___closed__5));
v___x_1354_ = lean_string_dec_eq(v_str_1349_, v___x_1353_);
if (v___x_1354_ == 0)
{
return v___x_1354_;
}
else
{
lean_object* v___x_1355_; uint8_t v___x_1356_; 
v___x_1355_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11___lam__0___closed__6));
v___x_1356_ = lean_string_dec_eq(v_str_1348_, v___x_1355_);
if (v___x_1356_ == 0)
{
return v___x_1356_;
}
else
{
return v_suppressElabErrors_1333_;
}
}
}
}
else
{
uint8_t v___x_1357_; 
v___x_1357_ = 0;
return v___x_1357_;
}
}
default: 
{
uint8_t v___x_1358_; 
v___x_1358_ = 0;
return v___x_1358_;
}
}
}
case 0:
{
lean_object* v_str_1359_; lean_object* v___x_1360_; uint8_t v___x_1361_; 
v_str_1359_ = lean_ctor_get(v_x_1334_, 1);
v___x_1360_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11___lam__0___closed__7));
v___x_1361_ = lean_string_dec_eq(v_str_1359_, v___x_1360_);
if (v___x_1361_ == 0)
{
return v___x_1361_;
}
else
{
return v_suppressElabErrors_1333_;
}
}
default: 
{
uint8_t v___x_1362_; 
v___x_1362_ = 0;
return v___x_1362_;
}
}
}
else
{
uint8_t v___x_1363_; 
v___x_1363_ = 0;
return v___x_1363_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11___lam__0___boxed(lean_object* v_suppressElabErrors_1364_, lean_object* v_x_1365_){
_start:
{
uint8_t v_suppressElabErrors_boxed_1366_; uint8_t v_res_1367_; lean_object* v_r_1368_; 
v_suppressElabErrors_boxed_1366_ = lean_unbox(v_suppressElabErrors_1364_);
v_res_1367_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11___lam__0(v_suppressElabErrors_boxed_1366_, v_x_1365_);
lean_dec(v_x_1365_);
v_r_1368_ = lean_box(v_res_1367_);
return v_r_1368_;
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11(lean_object* v_ref_1370_, lean_object* v_msgData_1371_, uint8_t v_severity_1372_, uint8_t v_isSilent_1373_, lean_object* v___y_1374_, lean_object* v___y_1375_){
_start:
{
uint8_t v___y_1378_; lean_object* v___y_1379_; uint8_t v___y_1380_; lean_object* v___y_1381_; lean_object* v___y_1382_; lean_object* v___y_1383_; lean_object* v___y_1384_; lean_object* v_toCold_1385_; lean_object* v___y_1386_; lean_object* v___y_1415_; lean_object* v___y_1416_; uint8_t v___y_1417_; lean_object* v___y_1418_; uint8_t v___y_1419_; uint8_t v___y_1420_; lean_object* v___y_1421_; lean_object* v___y_1422_; lean_object* v___y_1442_; uint8_t v___y_1443_; lean_object* v___y_1444_; uint8_t v___y_1445_; uint8_t v___y_1446_; lean_object* v___y_1447_; lean_object* v___y_1448_; uint8_t v___y_1452_; uint8_t v___y_1453_; uint8_t v___x_1463_; uint8_t v___y_1465_; uint8_t v___x_1471_; 
v___x_1463_ = 2;
v___x_1471_ = l_Lean_instBEqMessageSeverity_beq(v_severity_1372_, v___x_1463_);
if (v___x_1471_ == 0)
{
v___y_1465_ = v___x_1471_;
goto v___jp_1464_;
}
else
{
uint8_t v___x_1472_; 
lean_inc_ref(v_msgData_1371_);
v___x_1472_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_1371_);
if (v___x_1472_ == 0)
{
v___y_1465_ = v___x_1472_;
goto v___jp_1464_;
}
else
{
lean_object* v___x_1473_; lean_object* v___x_1474_; 
lean_dec_ref(v_msgData_1371_);
v___x_1473_ = lean_box(0);
v___x_1474_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1474_, 0, v___x_1473_);
return v___x_1474_;
}
}
v___jp_1377_:
{
lean_object* v_currNamespace_1387_; lean_object* v_openDecls_1388_; lean_object* v___x_1389_; lean_object* v___x_1390_; lean_object* v___x_1391_; lean_object* v___x_1392_; lean_object* v_env_1393_; lean_object* v_nextMacroScope_1394_; lean_object* v_ngen_1395_; lean_object* v_auxDeclNGen_1396_; lean_object* v_traceState_1397_; lean_object* v_cache_1398_; lean_object* v_recordedDeps_1399_; lean_object* v_messages_1400_; lean_object* v_infoState_1401_; lean_object* v_snapshotTasks_1402_; lean_object* v___x_1404_; uint8_t v_isShared_1405_; uint8_t v_isSharedCheck_1413_; 
v_currNamespace_1387_ = lean_ctor_get(v_toCold_1385_, 4);
v_openDecls_1388_ = lean_ctor_get(v_toCold_1385_, 5);
lean_inc(v_openDecls_1388_);
lean_inc(v_currNamespace_1387_);
v___x_1389_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1389_, 0, v_currNamespace_1387_);
lean_ctor_set(v___x_1389_, 1, v_openDecls_1388_);
v___x_1390_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1390_, 0, v___x_1389_);
lean_ctor_set(v___x_1390_, 1, v___y_1381_);
lean_inc_ref(v___y_1382_);
lean_inc_ref(v___y_1384_);
v___x_1391_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_1391_, 0, v___y_1384_);
lean_ctor_set(v___x_1391_, 1, v___y_1383_);
lean_ctor_set(v___x_1391_, 2, v___y_1379_);
lean_ctor_set(v___x_1391_, 3, v___y_1382_);
lean_ctor_set(v___x_1391_, 4, v___x_1390_);
lean_ctor_set_uint8(v___x_1391_, sizeof(void*)*5, v___y_1378_);
lean_ctor_set_uint8(v___x_1391_, sizeof(void*)*5 + 1, v___y_1380_);
lean_ctor_set_uint8(v___x_1391_, sizeof(void*)*5 + 2, v_isSilent_1373_);
v___x_1392_ = lean_st_ref_take(v___y_1386_);
v_env_1393_ = lean_ctor_get(v___x_1392_, 0);
v_nextMacroScope_1394_ = lean_ctor_get(v___x_1392_, 1);
v_ngen_1395_ = lean_ctor_get(v___x_1392_, 2);
v_auxDeclNGen_1396_ = lean_ctor_get(v___x_1392_, 3);
v_traceState_1397_ = lean_ctor_get(v___x_1392_, 4);
v_cache_1398_ = lean_ctor_get(v___x_1392_, 5);
v_recordedDeps_1399_ = lean_ctor_get(v___x_1392_, 6);
v_messages_1400_ = lean_ctor_get(v___x_1392_, 7);
v_infoState_1401_ = lean_ctor_get(v___x_1392_, 8);
v_snapshotTasks_1402_ = lean_ctor_get(v___x_1392_, 9);
v_isSharedCheck_1413_ = !lean_is_exclusive(v___x_1392_);
if (v_isSharedCheck_1413_ == 0)
{
v___x_1404_ = v___x_1392_;
v_isShared_1405_ = v_isSharedCheck_1413_;
goto v_resetjp_1403_;
}
else
{
lean_inc(v_snapshotTasks_1402_);
lean_inc(v_infoState_1401_);
lean_inc(v_messages_1400_);
lean_inc(v_recordedDeps_1399_);
lean_inc(v_cache_1398_);
lean_inc(v_traceState_1397_);
lean_inc(v_auxDeclNGen_1396_);
lean_inc(v_ngen_1395_);
lean_inc(v_nextMacroScope_1394_);
lean_inc(v_env_1393_);
lean_dec(v___x_1392_);
v___x_1404_ = lean_box(0);
v_isShared_1405_ = v_isSharedCheck_1413_;
goto v_resetjp_1403_;
}
v_resetjp_1403_:
{
lean_object* v___x_1406_; lean_object* v___x_1407_; lean_object* v___x_1409_; 
v___x_1406_ = lean_box(0);
v___x_1407_ = l_Lean_MessageLog_add(v___x_1391_, v_messages_1400_);
if (v_isShared_1405_ == 0)
{
lean_ctor_set(v___x_1404_, 7, v___x_1407_);
v___x_1409_ = v___x_1404_;
goto v_reusejp_1408_;
}
else
{
lean_object* v_reuseFailAlloc_1412_; 
v_reuseFailAlloc_1412_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1412_, 0, v_env_1393_);
lean_ctor_set(v_reuseFailAlloc_1412_, 1, v_nextMacroScope_1394_);
lean_ctor_set(v_reuseFailAlloc_1412_, 2, v_ngen_1395_);
lean_ctor_set(v_reuseFailAlloc_1412_, 3, v_auxDeclNGen_1396_);
lean_ctor_set(v_reuseFailAlloc_1412_, 4, v_traceState_1397_);
lean_ctor_set(v_reuseFailAlloc_1412_, 5, v_cache_1398_);
lean_ctor_set(v_reuseFailAlloc_1412_, 6, v_recordedDeps_1399_);
lean_ctor_set(v_reuseFailAlloc_1412_, 7, v___x_1407_);
lean_ctor_set(v_reuseFailAlloc_1412_, 8, v_infoState_1401_);
lean_ctor_set(v_reuseFailAlloc_1412_, 9, v_snapshotTasks_1402_);
v___x_1409_ = v_reuseFailAlloc_1412_;
goto v_reusejp_1408_;
}
v_reusejp_1408_:
{
lean_object* v___x_1410_; lean_object* v___x_1411_; 
v___x_1410_ = lean_st_ref_put(v___y_1386_, v___x_1409_);
v___x_1411_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1411_, 0, v___x_1406_);
return v___x_1411_;
}
}
}
v___jp_1414_:
{
lean_object* v_fileName_1423_; lean_object* v_fileMap_1424_; lean_object* v___x_1425_; lean_object* v___x_1426_; lean_object* v_a_1427_; lean_object* v___x_1429_; uint8_t v_isShared_1430_; uint8_t v_isSharedCheck_1440_; 
v_fileName_1423_ = lean_ctor_get(v___y_1418_, 0);
v_fileMap_1424_ = lean_ctor_get(v___y_1418_, 1);
v___x_1425_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_1371_);
v___x_1426_ = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11_spec__14(v___x_1425_, v___y_1374_, v___y_1375_);
v_a_1427_ = lean_ctor_get(v___x_1426_, 0);
v_isSharedCheck_1440_ = !lean_is_exclusive(v___x_1426_);
if (v_isSharedCheck_1440_ == 0)
{
v___x_1429_ = v___x_1426_;
v_isShared_1430_ = v_isSharedCheck_1440_;
goto v_resetjp_1428_;
}
else
{
lean_inc(v_a_1427_);
lean_dec(v___x_1426_);
v___x_1429_ = lean_box(0);
v_isShared_1430_ = v_isSharedCheck_1440_;
goto v_resetjp_1428_;
}
v_resetjp_1428_:
{
lean_object* v___x_1431_; lean_object* v___x_1432_; lean_object* v___x_1433_; lean_object* v___x_1434_; 
lean_inc_ref_n(v_fileMap_1424_, 2);
v___x_1431_ = l_Lean_FileMap_toPosition(v_fileMap_1424_, v___y_1421_);
lean_dec(v___y_1421_);
v___x_1432_ = l_Lean_FileMap_toPosition(v_fileMap_1424_, v___y_1422_);
lean_dec(v___y_1422_);
v___x_1433_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1433_, 0, v___x_1432_);
v___x_1434_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11___closed__0));
if (v___y_1419_ == 0)
{
lean_del_object(v___x_1429_);
lean_dec_ref(v___y_1416_);
v___y_1378_ = v___y_1417_;
v___y_1379_ = v___x_1433_;
v___y_1380_ = v___y_1420_;
v___y_1381_ = v_a_1427_;
v___y_1382_ = v___x_1434_;
v___y_1383_ = v___x_1431_;
v___y_1384_ = v_fileName_1423_;
v_toCold_1385_ = v___y_1415_;
v___y_1386_ = v___y_1375_;
goto v___jp_1377_;
}
else
{
uint8_t v___x_1435_; 
lean_inc(v_a_1427_);
v___x_1435_ = l_Lean_MessageData_hasTag(v___y_1416_, v_a_1427_);
if (v___x_1435_ == 0)
{
lean_object* v___x_1436_; lean_object* v___x_1438_; 
lean_dec_ref_known(v___x_1433_, 1);
lean_dec_ref(v___x_1431_);
lean_dec(v_a_1427_);
v___x_1436_ = lean_box(0);
if (v_isShared_1430_ == 0)
{
lean_ctor_set(v___x_1429_, 0, v___x_1436_);
v___x_1438_ = v___x_1429_;
goto v_reusejp_1437_;
}
else
{
lean_object* v_reuseFailAlloc_1439_; 
v_reuseFailAlloc_1439_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1439_, 0, v___x_1436_);
v___x_1438_ = v_reuseFailAlloc_1439_;
goto v_reusejp_1437_;
}
v_reusejp_1437_:
{
return v___x_1438_;
}
}
else
{
lean_del_object(v___x_1429_);
v___y_1378_ = v___y_1417_;
v___y_1379_ = v___x_1433_;
v___y_1380_ = v___y_1420_;
v___y_1381_ = v_a_1427_;
v___y_1382_ = v___x_1434_;
v___y_1383_ = v___x_1431_;
v___y_1384_ = v_fileName_1423_;
v_toCold_1385_ = v___y_1415_;
v___y_1386_ = v___y_1375_;
goto v___jp_1377_;
}
}
}
}
v___jp_1441_:
{
lean_object* v___x_1449_; 
v___x_1449_ = l_Lean_Syntax_getTailPos_x3f(v___y_1447_, v___y_1445_);
lean_dec(v___y_1447_);
if (lean_obj_tag(v___x_1449_) == 0)
{
lean_inc(v___y_1448_);
v___y_1415_ = v___y_1442_;
v___y_1416_ = v___y_1444_;
v___y_1417_ = v___y_1445_;
v___y_1418_ = v___y_1442_;
v___y_1419_ = v___y_1443_;
v___y_1420_ = v___y_1446_;
v___y_1421_ = v___y_1448_;
v___y_1422_ = v___y_1448_;
goto v___jp_1414_;
}
else
{
lean_object* v_val_1450_; 
v_val_1450_ = lean_ctor_get(v___x_1449_, 0);
lean_inc(v_val_1450_);
lean_dec_ref_known(v___x_1449_, 1);
v___y_1415_ = v___y_1442_;
v___y_1416_ = v___y_1444_;
v___y_1417_ = v___y_1445_;
v___y_1418_ = v___y_1442_;
v___y_1419_ = v___y_1443_;
v___y_1420_ = v___y_1446_;
v___y_1421_ = v___y_1448_;
v___y_1422_ = v_val_1450_;
goto v___jp_1414_;
}
}
v___jp_1451_:
{
lean_object* v_toCold_1454_; lean_object* v_ref_1455_; uint8_t v_suppressElabErrors_1456_; lean_object* v___x_1457_; lean_object* v___f_1458_; lean_object* v_ref_1459_; lean_object* v___x_1460_; 
v_toCold_1454_ = lean_ctor_get(v___y_1374_, 0);
v_ref_1455_ = lean_ctor_get(v___y_1374_, 2);
v_suppressElabErrors_1456_ = lean_ctor_get_uint8(v___y_1374_, sizeof(void*)*3 + 2);
v___x_1457_ = lean_box(v_suppressElabErrors_1456_);
v___f_1458_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1458_, 0, v___x_1457_);
v_ref_1459_ = l_Lean_replaceRef(v_ref_1370_, v_ref_1455_);
v___x_1460_ = l_Lean_Syntax_getPos_x3f(v_ref_1459_, v___y_1452_);
if (lean_obj_tag(v___x_1460_) == 0)
{
lean_object* v___x_1461_; 
v___x_1461_ = lean_unsigned_to_nat(0u);
v___y_1442_ = v_toCold_1454_;
v___y_1443_ = v_suppressElabErrors_1456_;
v___y_1444_ = v___f_1458_;
v___y_1445_ = v___y_1452_;
v___y_1446_ = v___y_1453_;
v___y_1447_ = v_ref_1459_;
v___y_1448_ = v___x_1461_;
goto v___jp_1441_;
}
else
{
lean_object* v_val_1462_; 
v_val_1462_ = lean_ctor_get(v___x_1460_, 0);
lean_inc(v_val_1462_);
lean_dec_ref_known(v___x_1460_, 1);
v___y_1442_ = v_toCold_1454_;
v___y_1443_ = v_suppressElabErrors_1456_;
v___y_1444_ = v___f_1458_;
v___y_1445_ = v___y_1452_;
v___y_1446_ = v___y_1453_;
v___y_1447_ = v_ref_1459_;
v___y_1448_ = v_val_1462_;
goto v___jp_1441_;
}
}
v___jp_1464_:
{
uint8_t v___x_1466_; uint8_t v___x_1467_; 
v___x_1466_ = 1;
v___x_1467_ = l_Lean_instBEqMessageSeverity_beq(v_severity_1372_, v___x_1466_);
if (v___x_1467_ == 0)
{
v___y_1452_ = v___y_1465_;
v___y_1453_ = v_severity_1372_;
goto v___jp_1451_;
}
else
{
lean_object* v___x_1468_; lean_object* v___x_1469_; uint8_t v___x_1470_; 
v___x_1468_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1374_);
v___x_1469_ = l_Lean_warningAsError;
v___x_1470_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v___x_1468_, v___x_1469_);
lean_dec_ref(v___x_1468_);
if (v___x_1470_ == 0)
{
v___y_1452_ = v___y_1465_;
v___y_1453_ = v_severity_1372_;
goto v___jp_1451_;
}
else
{
v___y_1452_ = v___y_1465_;
v___y_1453_ = v___x_1463_;
goto v___jp_1451_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11___boxed(lean_object* v_ref_1475_, lean_object* v_msgData_1476_, lean_object* v_severity_1477_, lean_object* v_isSilent_1478_, lean_object* v___y_1479_, lean_object* v___y_1480_, lean_object* v___y_1481_){
_start:
{
uint8_t v_severity_boxed_1482_; uint8_t v_isSilent_boxed_1483_; lean_object* v_res_1484_; 
v_severity_boxed_1482_ = lean_unbox(v_severity_1477_);
v_isSilent_boxed_1483_ = lean_unbox(v_isSilent_1478_);
v_res_1484_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11(v_ref_1475_, v_msgData_1476_, v_severity_boxed_1482_, v_isSilent_boxed_1483_, v___y_1479_, v___y_1480_);
lean_dec(v___y_1480_);
lean_dec_ref(v___y_1479_);
lean_dec(v_ref_1475_);
return v_res_1484_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6(lean_object* v_msgData_1485_, uint8_t v_severity_1486_, uint8_t v_isSilent_1487_, lean_object* v___y_1488_, lean_object* v___y_1489_){
_start:
{
lean_object* v_ref_1491_; lean_object* v___x_1492_; 
v_ref_1491_ = lean_ctor_get(v___y_1488_, 2);
v___x_1492_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11(v_ref_1491_, v_msgData_1485_, v_severity_1486_, v_isSilent_1487_, v___y_1488_, v___y_1489_);
return v___x_1492_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6___boxed(lean_object* v_msgData_1493_, lean_object* v_severity_1494_, lean_object* v_isSilent_1495_, lean_object* v___y_1496_, lean_object* v___y_1497_, lean_object* v___y_1498_){
_start:
{
uint8_t v_severity_boxed_1499_; uint8_t v_isSilent_boxed_1500_; lean_object* v_res_1501_; 
v_severity_boxed_1499_ = lean_unbox(v_severity_1494_);
v_isSilent_boxed_1500_ = lean_unbox(v_isSilent_1495_);
v_res_1501_ = l_Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6(v_msgData_1493_, v_severity_boxed_1499_, v_isSilent_boxed_1500_, v___y_1496_, v___y_1497_);
lean_dec(v___y_1497_);
lean_dec_ref(v___y_1496_);
return v_res_1501_;
}
}
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3(lean_object* v_msgData_1502_, lean_object* v___y_1503_, lean_object* v___y_1504_){
_start:
{
uint8_t v___x_1506_; uint8_t v___x_1507_; lean_object* v___x_1508_; 
v___x_1506_ = 1;
v___x_1507_ = 0;
v___x_1508_ = l_Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6(v_msgData_1502_, v___x_1506_, v___x_1507_, v___y_1503_, v___y_1504_);
return v___x_1508_;
}
}
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3___boxed(lean_object* v_msgData_1509_, lean_object* v___y_1510_, lean_object* v___y_1511_, lean_object* v___y_1512_){
_start:
{
lean_object* v_res_1513_; 
v_res_1513_ = l_Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3(v_msgData_1509_, v___y_1510_, v___y_1511_);
lean_dec(v___y_1511_);
lean_dec_ref(v___y_1510_);
return v_res_1513_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__2(void){
_start:
{
lean_object* v___x_1517_; lean_object* v___x_1518_; 
v___x_1517_ = lean_obj_once(&l_Lean_snapshotEnvLinterOptions___closed__0, &l_Lean_snapshotEnvLinterOptions___closed__0_once, _init_l_Lean_snapshotEnvLinterOptions___closed__0);
v___x_1518_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1518_, 0, v___x_1517_);
return v___x_1518_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__3(void){
_start:
{
lean_object* v___x_1519_; lean_object* v___x_1520_; lean_object* v___x_1521_; lean_object* v___x_1522_; 
v___x_1519_ = lean_box(1);
v___x_1520_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11_spec__14___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11_spec__14___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11_spec__14___closed__3);
v___x_1521_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__2, &l_Lean_warnIfUsesSorry___closed__2_once, _init_l_Lean_warnIfUsesSorry___closed__2);
v___x_1522_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1522_, 0, v___x_1521_);
lean_ctor_set(v___x_1522_, 1, v___x_1520_);
lean_ctor_set(v___x_1522_, 2, v___x_1519_);
return v___x_1522_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__4(void){
_start:
{
lean_object* v___x_1523_; lean_object* v___x_1524_; lean_object* v___x_1525_; 
v___x_1523_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__2, &l_Lean_warnIfUsesSorry___closed__2_once, _init_l_Lean_warnIfUsesSorry___closed__2);
v___x_1524_ = lean_unsigned_to_nat(0u);
v___x_1525_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_1525_, 0, v___x_1524_);
lean_ctor_set(v___x_1525_, 1, v___x_1524_);
lean_ctor_set(v___x_1525_, 2, v___x_1524_);
lean_ctor_set(v___x_1525_, 3, v___x_1524_);
lean_ctor_set(v___x_1525_, 4, v___x_1523_);
lean_ctor_set(v___x_1525_, 5, v___x_1523_);
lean_ctor_set(v___x_1525_, 6, v___x_1523_);
lean_ctor_set(v___x_1525_, 7, v___x_1523_);
lean_ctor_set(v___x_1525_, 8, v___x_1523_);
lean_ctor_set(v___x_1525_, 9, v___x_1523_);
lean_ctor_set(v___x_1525_, 10, v___x_1523_);
return v___x_1525_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__5(void){
_start:
{
lean_object* v___x_1526_; 
v___x_1526_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1_spec__1___redArg();
return v___x_1526_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__6(void){
_start:
{
lean_object* v___x_1527_; lean_object* v___x_1528_; 
v___x_1527_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__2, &l_Lean_warnIfUsesSorry___closed__2_once, _init_l_Lean_warnIfUsesSorry___closed__2);
v___x_1528_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1528_, 0, v___x_1527_);
lean_ctor_set(v___x_1528_, 1, v___x_1527_);
return v___x_1528_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__7(void){
_start:
{
lean_object* v___x_1529_; lean_object* v___x_1530_; lean_object* v___x_1531_; 
v___x_1529_ = lean_unsigned_to_nat(0u);
v___x_1530_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__2, &l_Lean_warnIfUsesSorry___closed__2_once, _init_l_Lean_warnIfUsesSorry___closed__2);
v___x_1531_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1531_, 0, v___x_1530_);
lean_ctor_set(v___x_1531_, 1, v___x_1530_);
lean_ctor_set(v___x_1531_, 2, v___x_1529_);
return v___x_1531_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__8(void){
_start:
{
lean_object* v___x_1532_; lean_object* v___x_1533_; lean_object* v___x_1534_; lean_object* v___x_1535_; lean_object* v___x_1536_; 
v___x_1532_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__7, &l_Lean_warnIfUsesSorry___closed__7_once, _init_l_Lean_warnIfUsesSorry___closed__7);
v___x_1533_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__6, &l_Lean_warnIfUsesSorry___closed__6_once, _init_l_Lean_warnIfUsesSorry___closed__6);
v___x_1534_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__2, &l_Lean_warnIfUsesSorry___closed__2_once, _init_l_Lean_warnIfUsesSorry___closed__2);
v___x_1535_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__5, &l_Lean_warnIfUsesSorry___closed__5_once, _init_l_Lean_warnIfUsesSorry___closed__5);
v___x_1536_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v___x_1536_, 0, v___x_1535_);
lean_ctor_set(v___x_1536_, 1, v___x_1534_);
lean_ctor_set(v___x_1536_, 2, v___x_1533_);
lean_ctor_set(v___x_1536_, 3, v___x_1534_);
lean_ctor_set(v___x_1536_, 4, v___x_1534_);
lean_ctor_set(v___x_1536_, 5, v___x_1534_);
lean_ctor_set(v___x_1536_, 6, v___x_1532_);
return v___x_1536_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__9(void){
_start:
{
lean_object* v___x_1537_; lean_object* v___x_1538_; 
v___x_1537_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__2, &l_Lean_warnIfUsesSorry___closed__2_once, _init_l_Lean_warnIfUsesSorry___closed__2);
v___x_1538_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1538_, 0, v___x_1537_);
lean_ctor_set(v___x_1538_, 1, v___x_1537_);
lean_ctor_set(v___x_1538_, 2, v___x_1537_);
lean_ctor_set(v___x_1538_, 3, v___x_1537_);
lean_ctor_set(v___x_1538_, 4, v___x_1537_);
return v___x_1538_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__10(void){
_start:
{
lean_object* v___x_1539_; lean_object* v___x_1540_; lean_object* v___x_1541_; lean_object* v___x_1542_; lean_object* v___x_1543_; lean_object* v___x_1544_; 
v___x_1539_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__9, &l_Lean_warnIfUsesSorry___closed__9_once, _init_l_Lean_warnIfUsesSorry___closed__9);
v___x_1540_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11_spec__14___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11_spec__14___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11_spec__14___closed__3);
v___x_1541_ = lean_box(1);
v___x_1542_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__8, &l_Lean_warnIfUsesSorry___closed__8_once, _init_l_Lean_warnIfUsesSorry___closed__8);
v___x_1543_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__4, &l_Lean_warnIfUsesSorry___closed__4_once, _init_l_Lean_warnIfUsesSorry___closed__4);
v___x_1544_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1544_, 0, v___x_1543_);
lean_ctor_set(v___x_1544_, 1, v___x_1542_);
lean_ctor_set(v___x_1544_, 2, v___x_1541_);
lean_ctor_set(v___x_1544_, 3, v___x_1540_);
lean_ctor_set(v___x_1544_, 4, v___x_1539_);
return v___x_1544_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__14(void){
_start:
{
lean_object* v___x_1549_; lean_object* v___x_1550_; 
v___x_1549_ = ((lean_object*)(l_Lean_warnIfUsesSorry___closed__13));
v___x_1550_ = l_Lean_stringToMessageData(v___x_1549_);
return v___x_1550_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__16(void){
_start:
{
lean_object* v___x_1552_; lean_object* v___x_1553_; 
v___x_1552_ = ((lean_object*)(l_Lean_warnIfUsesSorry___closed__15));
v___x_1553_ = l_Lean_stringToMessageData(v___x_1552_);
return v___x_1553_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__18(void){
_start:
{
lean_object* v___x_1555_; lean_object* v___x_1556_; 
v___x_1555_ = ((lean_object*)(l_Lean_warnIfUsesSorry___closed__17));
v___x_1556_ = l_Lean_stringToMessageData(v___x_1555_);
return v___x_1556_;
}
}
static lean_object* _init_l_Lean_warnIfUsesSorry___closed__19(void){
_start:
{
lean_object* v___x_1557_; lean_object* v___x_1558_; lean_object* v___x_1559_; 
v___x_1557_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__18, &l_Lean_warnIfUsesSorry___closed__18_once, _init_l_Lean_warnIfUsesSorry___closed__18);
v___x_1558_ = ((lean_object*)(l_Lean_warnIfUsesSorry___closed__12));
v___x_1559_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1559_, 0, v___x_1558_);
lean_ctor_set(v___x_1559_, 1, v___x_1557_);
return v___x_1559_;
}
}
LEAN_EXPORT lean_object* l_Lean_warnIfUsesSorry(lean_object* v_decl_1563_, lean_object* v_a_1564_, lean_object* v_a_1565_){
_start:
{
lean_object* v___x_1567_; lean_object* v___x_1568_; uint8_t v___x_1569_; 
v___x_1567_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_1564_);
v___x_1568_ = l_Lean_warn_sorry;
v___x_1569_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v___x_1567_, v___x_1568_);
lean_dec_ref(v___x_1567_);
if (v___x_1569_ == 0)
{
lean_object* v___x_1570_; lean_object* v___x_1571_; 
lean_dec(v_decl_1563_);
v___x_1570_ = lean_box(0);
v___x_1571_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1571_, 0, v___x_1570_);
return v___x_1571_;
}
else
{
lean_object* v___f_1572_; lean_object* v___x_1573_; lean_object* v___x_1574_; lean_object* v_messages_1578_; uint8_t v___x_1579_; 
v___f_1572_ = ((lean_object*)(l_Lean_warnIfUsesSorry___closed__0));
v___x_1573_ = lean_box(1);
v___x_1574_ = lean_st_ref_get(v_a_1565_);
v_messages_1578_ = lean_ctor_get(v___x_1574_, 7);
lean_inc_ref(v_messages_1578_);
lean_dec(v___x_1574_);
v___x_1579_ = l_Lean_MessageLog_hasErrors(v_messages_1578_);
lean_dec_ref(v_messages_1578_);
if (v___x_1579_ == 0)
{
uint8_t v___x_1580_; 
v___x_1580_ = l_Lean_Declaration_hasSorry(v_decl_1563_);
if (v___x_1580_ == 0)
{
lean_dec(v_decl_1563_);
goto v___jp_1575_;
}
else
{
lean_object* v___x_1581_; lean_object* v___x_1582_; uint8_t v___x_1583_; uint8_t v___x_1584_; uint8_t v___x_1585_; lean_object* v___x_1586_; uint64_t v___x_1587_; lean_object* v___x_1588_; lean_object* v___x_1589_; lean_object* v___x_1590_; lean_object* v___x_1591_; lean_object* v___x_1592_; lean_object* v___x_1593_; lean_object* v___x_1594_; lean_object* v___x_1595_; 
v___x_1581_ = lean_unsigned_to_nat(0u);
v___x_1582_ = ((lean_object*)(l_Lean_warnIfUsesSorry___closed__1));
v___x_1583_ = 1;
v___x_1584_ = 0;
v___x_1585_ = 2;
v___x_1586_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v___x_1586_, 0, v___x_1579_);
lean_ctor_set_uint8(v___x_1586_, 1, v___x_1579_);
lean_ctor_set_uint8(v___x_1586_, 2, v___x_1579_);
lean_ctor_set_uint8(v___x_1586_, 3, v___x_1579_);
lean_ctor_set_uint8(v___x_1586_, 4, v___x_1579_);
lean_ctor_set_uint8(v___x_1586_, 5, v___x_1580_);
lean_ctor_set_uint8(v___x_1586_, 6, v___x_1580_);
lean_ctor_set_uint8(v___x_1586_, 7, v___x_1579_);
lean_ctor_set_uint8(v___x_1586_, 8, v___x_1580_);
lean_ctor_set_uint8(v___x_1586_, 9, v___x_1583_);
lean_ctor_set_uint8(v___x_1586_, 10, v___x_1584_);
lean_ctor_set_uint8(v___x_1586_, 11, v___x_1580_);
lean_ctor_set_uint8(v___x_1586_, 12, v___x_1580_);
lean_ctor_set_uint8(v___x_1586_, 13, v___x_1580_);
lean_ctor_set_uint8(v___x_1586_, 14, v___x_1585_);
lean_ctor_set_uint8(v___x_1586_, 15, v___x_1580_);
lean_ctor_set_uint8(v___x_1586_, 16, v___x_1580_);
lean_ctor_set_uint8(v___x_1586_, 17, v___x_1580_);
lean_ctor_set_uint8(v___x_1586_, 18, v___x_1580_);
lean_ctor_set_uint8(v___x_1586_, 19, v___x_1579_);
lean_ctor_set_uint8(v___x_1586_, 20, v___x_1580_);
v___x_1587_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_1586_);
v___x_1588_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_1588_, 0, v___x_1586_);
lean_ctor_set_uint64(v___x_1588_, sizeof(void*)*1, v___x_1587_);
v___x_1589_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__3, &l_Lean_warnIfUsesSorry___closed__3_once, _init_l_Lean_warnIfUsesSorry___closed__3);
v___x_1590_ = lean_box(0);
v___x_1591_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_1591_, 0, v___x_1588_);
lean_ctor_set(v___x_1591_, 1, v___x_1573_);
lean_ctor_set(v___x_1591_, 2, v___x_1589_);
lean_ctor_set(v___x_1591_, 3, v___x_1582_);
lean_ctor_set(v___x_1591_, 4, v___x_1590_);
lean_ctor_set(v___x_1591_, 5, v___x_1581_);
lean_ctor_set(v___x_1591_, 6, v___x_1590_);
lean_ctor_set_uint8(v___x_1591_, sizeof(void*)*7, v___x_1579_);
lean_ctor_set_uint8(v___x_1591_, sizeof(void*)*7 + 1, v___x_1579_);
lean_ctor_set_uint8(v___x_1591_, sizeof(void*)*7 + 2, v___x_1579_);
lean_ctor_set_uint8(v___x_1591_, sizeof(void*)*7 + 3, v___x_1569_);
v___x_1592_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__10, &l_Lean_warnIfUsesSorry___closed__10_once, _init_l_Lean_warnIfUsesSorry___closed__10);
v___x_1593_ = lean_st_mk_ref(v___x_1592_);
v___x_1594_ = lean_st_mk_ref(v___x_1582_);
v___x_1595_ = l_Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2(v_decl_1563_, v___f_1572_, v___x_1594_, v___x_1591_, v___x_1593_, v_a_1564_, v_a_1565_);
lean_dec_ref_known(v___x_1591_, 7);
if (lean_obj_tag(v___x_1595_) == 0)
{
lean_object* v___x_1596_; lean_object* v___x_1597_; lean_object* v_val_1599_; lean_object* v___x_1621_; size_t v_sz_1622_; size_t v___x_1623_; lean_object* v___x_1624_; lean_object* v_fst_1625_; 
lean_dec_ref_known(v___x_1595_, 1);
v___x_1596_ = lean_st_ref_get(v___x_1594_);
lean_dec(v___x_1594_);
v___x_1597_ = lean_st_ref_get(v___x_1593_);
lean_dec(v___x_1593_);
lean_dec(v___x_1597_);
v___x_1621_ = ((lean_object*)(l_Lean_warnIfUsesSorry___closed__20));
v_sz_1622_ = lean_array_size(v___x_1596_);
v___x_1623_ = ((size_t)0ULL);
v___x_1624_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_warnIfUsesSorry_spec__4(v___x_1596_, v_sz_1622_, v___x_1623_, v___x_1621_);
v_fst_1625_ = lean_ctor_get(v___x_1624_, 0);
lean_inc(v_fst_1625_);
lean_dec_ref(v___x_1624_);
if (lean_obj_tag(v_fst_1625_) == 0)
{
goto v___jp_1615_;
}
else
{
lean_object* v_val_1626_; 
v_val_1626_ = lean_ctor_get(v_fst_1625_, 0);
lean_inc(v_val_1626_);
lean_dec_ref_known(v_fst_1625_, 1);
if (lean_obj_tag(v_val_1626_) == 0)
{
goto v___jp_1615_;
}
else
{
lean_object* v_val_1627_; 
lean_dec(v___x_1596_);
v_val_1627_ = lean_ctor_get(v_val_1626_, 0);
lean_inc(v_val_1627_);
lean_dec_ref_known(v_val_1626_, 1);
v_val_1599_ = v_val_1627_;
goto v___jp_1598_;
}
}
v___jp_1598_:
{
lean_object* v_snd_1600_; lean_object* v___x_1602_; uint8_t v_isShared_1603_; uint8_t v_isSharedCheck_1613_; 
v_snd_1600_ = lean_ctor_get(v_val_1599_, 1);
v_isSharedCheck_1613_ = !lean_is_exclusive(v_val_1599_);
if (v_isSharedCheck_1613_ == 0)
{
lean_object* v_unused_1614_; 
v_unused_1614_ = lean_ctor_get(v_val_1599_, 0);
lean_dec(v_unused_1614_);
v___x_1602_ = v_val_1599_;
v_isShared_1603_ = v_isSharedCheck_1613_;
goto v_resetjp_1601_;
}
else
{
lean_inc(v_snd_1600_);
lean_dec(v_val_1599_);
v___x_1602_ = lean_box(0);
v_isShared_1603_ = v_isSharedCheck_1613_;
goto v_resetjp_1601_;
}
v_resetjp_1601_:
{
lean_object* v___x_1604_; lean_object* v___x_1605_; lean_object* v___x_1607_; 
v___x_1604_ = ((lean_object*)(l_Lean_warnIfUsesSorry___closed__12));
v___x_1605_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__14, &l_Lean_warnIfUsesSorry___closed__14_once, _init_l_Lean_warnIfUsesSorry___closed__14);
if (v_isShared_1603_ == 0)
{
lean_ctor_set_tag(v___x_1602_, 7);
lean_ctor_set(v___x_1602_, 0, v___x_1605_);
v___x_1607_ = v___x_1602_;
goto v_reusejp_1606_;
}
else
{
lean_object* v_reuseFailAlloc_1612_; 
v_reuseFailAlloc_1612_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1612_, 0, v___x_1605_);
lean_ctor_set(v_reuseFailAlloc_1612_, 1, v_snd_1600_);
v___x_1607_ = v_reuseFailAlloc_1612_;
goto v_reusejp_1606_;
}
v_reusejp_1606_:
{
lean_object* v___x_1608_; lean_object* v___x_1609_; lean_object* v___x_1610_; lean_object* v___x_1611_; 
v___x_1608_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__16, &l_Lean_warnIfUsesSorry___closed__16_once, _init_l_Lean_warnIfUsesSorry___closed__16);
v___x_1609_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1609_, 0, v___x_1607_);
lean_ctor_set(v___x_1609_, 1, v___x_1608_);
v___x_1610_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1610_, 0, v___x_1604_);
lean_ctor_set(v___x_1610_, 1, v___x_1609_);
v___x_1611_ = l_Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3(v___x_1610_, v_a_1564_, v_a_1565_);
return v___x_1611_;
}
}
}
v___jp_1615_:
{
lean_object* v___x_1616_; uint8_t v___x_1617_; 
v___x_1616_ = lean_array_get_size(v___x_1596_);
v___x_1617_ = lean_nat_dec_lt(v___x_1581_, v___x_1616_);
if (v___x_1617_ == 0)
{
lean_object* v___x_1618_; lean_object* v___x_1619_; 
lean_dec(v___x_1596_);
v___x_1618_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__19, &l_Lean_warnIfUsesSorry___closed__19_once, _init_l_Lean_warnIfUsesSorry___closed__19);
v___x_1619_ = l_Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3(v___x_1618_, v_a_1564_, v_a_1565_);
return v___x_1619_;
}
else
{
lean_object* v___x_1620_; 
v___x_1620_ = lean_array_fget(v___x_1596_, v___x_1581_);
lean_dec(v___x_1596_);
v_val_1599_ = v___x_1620_;
goto v___jp_1598_;
}
}
}
else
{
lean_dec(v___x_1594_);
lean_dec(v___x_1593_);
return v___x_1595_;
}
}
}
else
{
lean_dec(v_decl_1563_);
goto v___jp_1575_;
}
v___jp_1575_:
{
lean_object* v___x_1576_; lean_object* v___x_1577_; 
v___x_1576_ = lean_box(0);
v___x_1577_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1577_, 0, v___x_1576_);
return v___x_1577_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_warnIfUsesSorry___boxed(lean_object* v_decl_1628_, lean_object* v_a_1629_, lean_object* v_a_1630_, lean_object* v_a_1631_){
_start:
{
lean_object* v_res_1632_; 
v_res_1632_ = l_Lean_warnIfUsesSorry(v_decl_1628_, v_a_1629_, v_a_1630_);
lean_dec(v_a_1630_);
lean_dec_ref(v_a_1629_);
return v_res_1632_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1_spec__1(lean_object* v_00_u03b2_1633_){
_start:
{
lean_object* v___x_1634_; 
v___x_1634_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__5, &l_Lean_warnIfUsesSorry___closed__5_once, _init_l_Lean_warnIfUsesSorry___closed__5);
return v___x_1634_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1___redArg(){
_start:
{
lean_object* v___x_1636_; 
v___x_1636_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__5, &l_Lean_warnIfUsesSorry___closed__5_once, _init_l_Lean_warnIfUsesSorry___closed__5);
return v___x_1636_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1___redArg___boxed(lean_object* v___dummy_1637_){
_start:
{
lean_object* v_res_1638_; 
v_res_1638_ = l_Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1___redArg();
return v_res_1638_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_warnIfUsesSorry_spec__1(lean_object* v_00_u03b2_1639_){
_start:
{
lean_object* v___x_1640_; 
v___x_1640_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__5, &l_Lean_warnIfUsesSorry___closed__5_once, _init_l_Lean_warnIfUsesSorry___closed__5);
return v___x_1640_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__10(lean_object* v_00_u03b2_1641_, lean_object* v_m_1642_, lean_object* v_a_1643_){
_start:
{
lean_object* v___x_1644_; 
v___x_1644_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__10___redArg(v_m_1642_, v_a_1643_);
return v___x_1644_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__10___boxed(lean_object* v_00_u03b2_1645_, lean_object* v_m_1646_, lean_object* v_a_1647_){
_start:
{
lean_object* v_res_1648_; 
v_res_1648_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__10(v_00_u03b2_1645_, v_m_1646_, v_a_1647_);
lean_dec_ref(v_a_1647_);
lean_dec_ref(v_m_1646_);
return v_res_1648_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__11(lean_object* v_00_u03b2_1649_, lean_object* v_m_1650_, lean_object* v_a_1651_, lean_object* v_b_1652_){
_start:
{
lean_object* v___x_1653_; 
v___x_1653_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__11___redArg(v_m_1650_, v_a_1651_, v_b_1652_);
return v___x_1653_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__10_spec__16(lean_object* v_00_u03b2_1654_, lean_object* v_a_1655_, lean_object* v_x_1656_){
_start:
{
lean_object* v___x_1657_; 
v___x_1657_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__10_spec__16___redArg(v_a_1655_, v_x_1656_);
return v___x_1657_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__10_spec__16___boxed(lean_object* v_00_u03b2_1658_, lean_object* v_a_1659_, lean_object* v_x_1660_){
_start:
{
lean_object* v_res_1661_; 
v_res_1661_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__10_spec__16(v_00_u03b2_1658_, v_a_1659_, v_x_1660_);
lean_dec(v_x_1660_);
lean_dec_ref(v_a_1659_);
return v_res_1661_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__11_spec__18(lean_object* v_00_u03b2_1662_, lean_object* v_a_1663_, lean_object* v_x_1664_){
_start:
{
uint8_t v___x_1665_; 
v___x_1665_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__11_spec__18___redArg(v_a_1663_, v_x_1664_);
return v___x_1665_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__11_spec__18___boxed(lean_object* v_00_u03b2_1666_, lean_object* v_a_1667_, lean_object* v_x_1668_){
_start:
{
uint8_t v_res_1669_; lean_object* v_r_1670_; 
v_res_1669_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__11_spec__18(v_00_u03b2_1666_, v_a_1667_, v_x_1668_);
lean_dec(v_x_1668_);
lean_dec_ref(v_a_1667_);
v_r_1670_ = lean_box(v_res_1669_);
return v_r_1670_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__11_spec__19(lean_object* v_00_u03b2_1671_, lean_object* v_data_1672_){
_start:
{
lean_object* v___x_1673_; 
v___x_1673_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__11_spec__19___redArg(v_data_1672_);
return v___x_1673_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__11_spec__20(lean_object* v_00_u03b2_1674_, lean_object* v_a_1675_, lean_object* v_b_1676_, lean_object* v_x_1677_){
_start:
{
lean_object* v___x_1678_; 
v___x_1678_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__11_spec__20___redArg(v_a_1675_, v_b_1676_, v_x_1677_);
return v___x_1678_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__12_spec__22_spec__24(lean_object* v_00_u03b1_1679_, lean_object* v_name_1680_, uint8_t v_bi_1681_, lean_object* v_type_1682_, lean_object* v_k_1683_, uint8_t v_kind_1684_, lean_object* v___y_1685_, lean_object* v___y_1686_, lean_object* v___y_1687_, lean_object* v___y_1688_, lean_object* v___y_1689_, lean_object* v___y_1690_){
_start:
{
lean_object* v___x_1692_; 
v___x_1692_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__12_spec__22_spec__24___redArg(v_name_1680_, v_bi_1681_, v_type_1682_, v_k_1683_, v_kind_1684_, v___y_1685_, v___y_1686_, v___y_1687_, v___y_1688_, v___y_1689_, v___y_1690_);
return v___x_1692_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__12_spec__22_spec__24___boxed(lean_object* v_00_u03b1_1693_, lean_object* v_name_1694_, lean_object* v_bi_1695_, lean_object* v_type_1696_, lean_object* v_k_1697_, lean_object* v_kind_1698_, lean_object* v___y_1699_, lean_object* v___y_1700_, lean_object* v___y_1701_, lean_object* v___y_1702_, lean_object* v___y_1703_, lean_object* v___y_1704_, lean_object* v___y_1705_){
_start:
{
uint8_t v_bi_boxed_1706_; uint8_t v_kind_boxed_1707_; lean_object* v_res_1708_; 
v_bi_boxed_1706_ = lean_unbox(v_bi_1695_);
v_kind_boxed_1707_ = lean_unbox(v_kind_1698_);
v_res_1708_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitForall_visit___at___00Lean_Meta_visitForall___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__12_spec__22_spec__24(v_00_u03b1_1693_, v_name_1694_, v_bi_boxed_1706_, v_type_1696_, v_k_1697_, v_kind_boxed_1707_, v___y_1699_, v___y_1700_, v___y_1701_, v___y_1702_, v___y_1703_, v___y_1704_);
lean_dec(v___y_1704_);
lean_dec_ref(v___y_1703_);
lean_dec(v___y_1702_);
lean_dec_ref(v___y_1701_);
lean_dec(v___y_1700_);
lean_dec(v___y_1699_);
return v_res_1708_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__14_spec__26_spec__29(lean_object* v_00_u03b1_1709_, lean_object* v_name_1710_, lean_object* v_type_1711_, lean_object* v_val_1712_, lean_object* v_k_1713_, uint8_t v_nondep_1714_, uint8_t v_kind_1715_, lean_object* v___y_1716_, lean_object* v___y_1717_, lean_object* v___y_1718_, lean_object* v___y_1719_, lean_object* v___y_1720_, lean_object* v___y_1721_){
_start:
{
lean_object* v___x_1723_; 
v___x_1723_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__14_spec__26_spec__29___redArg(v_name_1710_, v_type_1711_, v_val_1712_, v_k_1713_, v_nondep_1714_, v_kind_1715_, v___y_1716_, v___y_1717_, v___y_1718_, v___y_1719_, v___y_1720_, v___y_1721_);
return v___x_1723_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__14_spec__26_spec__29___boxed(lean_object* v_00_u03b1_1724_, lean_object* v_name_1725_, lean_object* v_type_1726_, lean_object* v_val_1727_, lean_object* v_k_1728_, lean_object* v_nondep_1729_, lean_object* v_kind_1730_, lean_object* v___y_1731_, lean_object* v___y_1732_, lean_object* v___y_1733_, lean_object* v___y_1734_, lean_object* v___y_1735_, lean_object* v___y_1736_, lean_object* v___y_1737_){
_start:
{
uint8_t v_nondep_boxed_1738_; uint8_t v_kind_boxed_1739_; lean_object* v_res_1740_; 
v_nondep_boxed_1738_ = lean_unbox(v_nondep_1729_);
v_kind_boxed_1739_ = lean_unbox(v_kind_1730_);
v_res_1740_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_visitLet_visit___at___00Lean_Meta_visitLet___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__14_spec__26_spec__29(v_00_u03b1_1724_, v_name_1725_, v_type_1726_, v_val_1727_, v_k_1728_, v_nondep_boxed_1738_, v_kind_boxed_1739_, v___y_1731_, v___y_1732_, v___y_1733_, v___y_1734_, v___y_1735_, v___y_1736_);
lean_dec(v___y_1736_);
lean_dec_ref(v___y_1735_);
lean_dec(v___y_1734_);
lean_dec_ref(v___y_1733_);
lean_dec(v___y_1732_);
lean_dec(v___y_1731_);
return v_res_1740_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__11_spec__19_spec__20(lean_object* v_00_u03b2_1741_, lean_object* v_i_1742_, lean_object* v_source_1743_, lean_object* v_target_1744_){
_start:
{
lean_object* v___x_1745_; 
v___x_1745_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__11_spec__19_spec__20___redArg(v_i_1742_, v_source_1743_, v_target_1744_);
return v___x_1745_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__11_spec__19_spec__20_spec__24(lean_object* v_00_u03b2_1746_, lean_object* v_x_1747_, lean_object* v_x_1748_){
_start:
{
lean_object* v___x_1749_; 
v___x_1749_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ForEachExpr_0__Lean_Meta_forEachExpr_x27_visit___at___00Lean_Meta_forEachExpr_x27___at___00Lean_Meta_forEachSorryM___at___00Lean_Declaration_forEachSorryM___at___00Lean_warnIfUsesSorry_spec__2_spec__3_spec__4_spec__7_spec__11_spec__19_spec__20_spec__24___redArg(v_x_1747_, v_x_1748_);
return v___x_1749_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_2905870216____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_1763_; lean_object* v___x_1764_; lean_object* v___x_1765_; lean_object* v___x_1766_; 
v___x_1763_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_initFn___closed__1_00___x40_Lean_AddDecl_2905870216____hygCtx___hyg_4_));
v___x_1764_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_initFn___closed__3_00___x40_Lean_AddDecl_2905870216____hygCtx___hyg_4_));
v___x_1765_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_initFn___closed__4_00___x40_Lean_AddDecl_2905870216____hygCtx___hyg_4_));
v___x_1766_ = l_Lean_Option_register___at___00__private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_1069955831____hygCtx___hyg_4__spec__0(v___x_1763_, v___x_1764_, v___x_1765_);
return v___x_1766_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_2905870216____hygCtx___hyg_4____boxed(lean_object* v_a_1767_){
_start:
{
lean_object* v_res_1768_; 
v_res_1768_ = l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_2905870216____hygCtx___hyg_4_();
return v_res_1768_;
}
}
LEAN_EXPORT lean_object* l_Lean_nativeComputationAxiomPrefix_x3f(lean_object* v_n_1771_){
_start:
{
lean_object* v___x_1772_; 
v___x_1772_ = l_Lean_Name_eraseMacroScopes(v_n_1771_);
if (lean_obj_tag(v___x_1772_) == 1)
{
lean_object* v_pre_1773_; 
v_pre_1773_ = lean_ctor_get(v___x_1772_, 0);
if (lean_obj_tag(v_pre_1773_) == 1)
{
lean_object* v_pre_1774_; 
v_pre_1774_ = lean_ctor_get(v_pre_1773_, 0);
lean_inc(v_pre_1774_);
if (lean_obj_tag(v_pre_1774_) == 1)
{
lean_object* v_str_1775_; lean_object* v_pre_1776_; lean_object* v_str_1777_; lean_object* v___x_1778_; uint8_t v___x_1779_; 
v_str_1775_ = lean_ctor_get(v___x_1772_, 1);
lean_inc_ref(v_str_1775_);
lean_dec_ref_known(v___x_1772_, 2);
v_pre_1776_ = lean_ctor_get(v_pre_1774_, 0);
lean_inc(v_pre_1776_);
v_str_1777_ = lean_ctor_get(v_pre_1774_, 1);
lean_inc_ref(v_str_1777_);
lean_dec_ref_known(v_pre_1774_, 2);
v___x_1778_ = ((lean_object*)(l_Lean_nativeComputationAxiomPrefix_x3f___closed__0));
v___x_1779_ = lean_string_dec_eq(v_str_1777_, v___x_1778_);
lean_dec_ref(v_str_1777_);
if (v___x_1779_ == 0)
{
lean_object* v___x_1780_; 
lean_dec(v_pre_1776_);
lean_dec_ref(v_str_1775_);
v___x_1780_ = lean_box(0);
return v___x_1780_;
}
else
{
lean_object* v___x_1781_; lean_object* v___x_1782_; uint8_t v___x_1783_; 
v___x_1781_ = lean_string_utf8_byte_size(v_str_1775_);
v___x_1782_ = lean_unsigned_to_nat(2u);
v___x_1783_ = lean_nat_dec_le(v___x_1782_, v___x_1781_);
if (v___x_1783_ == 0)
{
lean_object* v___x_1784_; 
lean_dec(v_pre_1776_);
lean_dec_ref(v_str_1775_);
v___x_1784_ = lean_box(0);
return v___x_1784_;
}
else
{
lean_object* v___x_1785_; lean_object* v___x_1786_; uint8_t v___x_1787_; 
v___x_1785_ = ((lean_object*)(l_Lean_nativeComputationAxiomPrefix_x3f___closed__1));
v___x_1786_ = lean_unsigned_to_nat(0u);
v___x_1787_ = lean_string_memcmp(v_str_1775_, v___x_1785_, v___x_1786_, v___x_1786_, v___x_1782_);
lean_dec_ref(v_str_1775_);
if (v___x_1787_ == 0)
{
lean_object* v___x_1788_; 
lean_dec(v_pre_1776_);
v___x_1788_ = lean_box(0);
return v___x_1788_;
}
else
{
lean_object* v___x_1789_; 
v___x_1789_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1789_, 0, v_pre_1776_);
return v___x_1789_;
}
}
}
}
else
{
lean_object* v___x_1790_; 
lean_dec(v_pre_1774_);
lean_dec_ref_known(v___x_1772_, 2);
v___x_1790_ = lean_box(0);
return v___x_1790_;
}
}
else
{
lean_object* v___x_1791_; 
lean_dec_ref_known(v___x_1772_, 2);
v___x_1791_ = lean_box(0);
return v___x_1791_;
}
}
else
{
lean_object* v___x_1792_; 
lean_dec(v___x_1772_);
v___x_1792_ = lean_box(0);
return v___x_1792_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_nativeComputationAxiomPrefix_x3f___boxed(lean_object* v_n_1793_){
_start:
{
lean_object* v_res_1794_; 
v_res_1794_ = l_Lean_nativeComputationAxiomPrefix_x3f(v_n_1793_);
lean_dec(v_n_1793_);
return v_res_1794_;
}
}
LEAN_EXPORT uint8_t l_Lean_isNativeComputationAxiomName(lean_object* v_n_1795_){
_start:
{
lean_object* v___x_1796_; 
v___x_1796_ = l_Lean_nativeComputationAxiomPrefix_x3f(v_n_1795_);
if (lean_obj_tag(v___x_1796_) == 0)
{
uint8_t v___x_1797_; 
v___x_1797_ = 0;
return v___x_1797_;
}
else
{
uint8_t v___x_1798_; 
lean_dec_ref_known(v___x_1796_, 1);
v___x_1798_ = 1;
return v___x_1798_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isNativeComputationAxiomName___boxed(lean_object* v_n_1799_){
_start:
{
uint8_t v_res_1800_; lean_object* v_r_1801_; 
v_res_1800_ = l_Lean_isNativeComputationAxiomName(v_n_1799_);
lean_dec(v_n_1799_);
v_r_1801_ = lean_box(v_res_1800_);
return v_r_1801_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_initFn___lam__0_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2_(lean_object* v___x_1802_){
_start:
{
lean_object* v___x_1804_; 
v___x_1804_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1804_, 0, v___x_1802_);
return v___x_1804_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_initFn___lam__0_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2____boxed(lean_object* v___x_1805_, lean_object* v___y_1806_){
_start:
{
lean_object* v_res_1807_; 
v_res_1807_ = l___private_Lean_AddDecl_0__Lean_initFn___lam__0_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2_(v___x_1805_);
return v_res_1807_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_1815_; lean_object* v___x_1816_; lean_object* v___x_1817_; lean_object* v___x_1818_; uint8_t v___x_1819_; uint8_t v___x_1820_; lean_object* v___x_1821_; 
v___f_1815_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_initFn___closed__0_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2_));
v___x_1816_ = lean_box(0);
v___x_1817_ = lean_box(1);
v___x_1818_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_initFn___closed__2_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2_));
v___x_1819_ = 0;
v___x_1820_ = 1;
v___x_1821_ = l_Lean_registerEnvExtension___redArg(v___f_1815_, v___x_1816_, v___x_1817_, v___x_1818_, v___x_1819_, v___x_1820_);
return v___x_1821_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2____boxed(lean_object* v_a_1822_){
_start:
{
lean_object* v_res_1823_; 
v_res_1823_ = l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_1501391122____hygCtx___hyg_2_();
return v_res_1823_;
}
}
LEAN_EXPORT lean_object* l_Lean_addNativeComputationRef___lam__0(lean_object* v_axName_1824_, lean_object* v_ref_1825_, lean_object* v_x_1826_){
_start:
{
lean_object* v___x_1827_; 
v___x_1827_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_axName_1824_, v_ref_1825_, v_x_1826_);
return v___x_1827_;
}
}
LEAN_EXPORT lean_object* l_Lean_addNativeComputationRef(lean_object* v_env_1828_, lean_object* v_axName_1829_, lean_object* v_ref_1830_){
_start:
{
lean_object* v___x_1831_; lean_object* v_asyncMode_1832_; uint8_t v_logWrites_1833_; lean_object* v___f_1834_; lean_object* v___x_1835_; uint8_t v___x_1836_; 
v___x_1831_ = l_Lean_nativeComputationRefExt;
v_asyncMode_1832_ = lean_ctor_get(v___x_1831_, 2);
v_logWrites_1833_ = lean_ctor_get_uint8(v___x_1831_, sizeof(void*)*6);
lean_inc(v_axName_1829_);
v___f_1834_ = lean_alloc_closure((void*)(l_Lean_addNativeComputationRef___lam__0), 3, 2);
lean_closure_set(v___f_1834_, 0, v_axName_1829_);
lean_closure_set(v___f_1834_, 1, v_ref_1830_);
v___x_1835_ = lean_box(0);
v___x_1836_ = 1;
if (v_logWrites_1833_ == 0)
{
lean_object* v___x_1837_; 
lean_dec(v_axName_1829_);
v___x_1837_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v___x_1831_, v_env_1828_, v___f_1834_, v_asyncMode_1832_, v___x_1835_, v___x_1836_);
return v___x_1837_;
}
else
{
lean_object* v___x_1838_; lean_object* v___x_1839_; 
v___x_1838_ = l_Lean_Environment_logDeclChange(v_env_1828_, v_axName_1829_);
v___x_1839_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v___x_1831_, v___x_1838_, v___f_1834_, v_asyncMode_1832_, v___x_1835_, v___x_1836_);
return v___x_1839_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_hasNativeComputationAxiom___lam__0(lean_object* v_x_1840_){
_start:
{
if (lean_obj_tag(v_x_1840_) == 4)
{
lean_object* v_declName_1841_; uint8_t v___x_1842_; 
v_declName_1841_ = lean_ctor_get(v_x_1840_, 0);
v___x_1842_ = l_Lean_isNativeComputationAxiomName(v_declName_1841_);
return v___x_1842_;
}
else
{
uint8_t v___x_1843_; 
v___x_1843_ = 0;
return v___x_1843_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasNativeComputationAxiom___lam__0___boxed(lean_object* v_x_1844_){
_start:
{
uint8_t v_res_1845_; lean_object* v_r_1846_; 
v_res_1845_ = l_Lean_Expr_hasNativeComputationAxiom___lam__0(v_x_1844_);
lean_dec_ref(v_x_1844_);
v_r_1846_ = lean_box(v_res_1845_);
return v_r_1846_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_hasNativeComputationAxiom(lean_object* v_e_1848_){
_start:
{
lean_object* v___f_1849_; lean_object* v___x_1850_; 
v___f_1849_ = ((lean_object*)(l_Lean_Expr_hasNativeComputationAxiom___closed__0));
v___x_1850_ = lean_find_expr(v___f_1849_, v_e_1848_);
if (lean_obj_tag(v___x_1850_) == 0)
{
uint8_t v___x_1851_; 
v___x_1851_ = 0;
return v___x_1851_;
}
else
{
uint8_t v___x_1852_; 
lean_dec_ref_known(v___x_1850_, 1);
v___x_1852_ = 1;
return v___x_1852_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasNativeComputationAxiom___boxed(lean_object* v_e_1853_){
_start:
{
uint8_t v_res_1854_; lean_object* v_r_1855_; 
v_res_1854_ = l_Lean_Expr_hasNativeComputationAxiom(v_e_1853_);
lean_dec_ref(v_e_1853_);
v_r_1855_ = lean_box(v_res_1854_);
return v_r_1855_;
}
}
static lean_object* _init_l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__0(void){
_start:
{
lean_object* v___x_1856_; lean_object* v___x_1857_; 
v___x_1856_ = lean_unsigned_to_nat(64u);
v___x_1857_ = l_Lean_mkPtrSet___redArg(v___x_1856_);
return v___x_1857_;
}
}
static lean_object* _init_l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__1(void){
_start:
{
lean_object* v___x_1858_; lean_object* v___x_1859_; lean_object* v___x_1860_; 
v___x_1858_ = lean_box(0);
v___x_1859_ = lean_unsigned_to_nat(16u);
v___x_1860_ = lean_mk_array(v___x_1859_, v___x_1858_);
return v___x_1860_;
}
}
static lean_object* _init_l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__2(void){
_start:
{
lean_object* v___x_1861_; lean_object* v___x_1862_; lean_object* v___x_1863_; 
v___x_1861_ = lean_obj_once(&l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__1, &l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__1_once, _init_l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__1);
v___x_1862_ = lean_unsigned_to_nat(0u);
v___x_1863_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1863_, 0, v___x_1862_);
lean_ctor_set(v___x_1863_, 1, v___x_1861_);
return v___x_1863_;
}
}
static lean_object* _init_l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3(void){
_start:
{
lean_object* v___x_1864_; lean_object* v___x_1865_; lean_object* v___x_1866_; 
v___x_1864_ = lean_obj_once(&l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__2, &l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__2_once, _init_l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__2);
v___x_1865_ = lean_obj_once(&l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__0, &l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__0_once, _init_l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__0);
v___x_1866_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1866_, 0, v___x_1865_);
lean_ctor_set(v___x_1866_, 1, v___x_1864_);
return v___x_1866_;
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1(lean_object* v___f_1867_, lean_object* v_axs_1868_, lean_object* v_e_1869_){
_start:
{
lean_object* v___x_1870_; lean_object* v___x_1871_; lean_object* v_fst_1872_; 
v___x_1870_ = lean_obj_once(&l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3, &l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3_once, _init_l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3);
v___x_1871_ = l_Lean_Expr_FoldConstsImpl_fold___redArg(v___f_1867_, v_e_1869_, v_axs_1868_, v___x_1870_);
v_fst_1872_ = lean_ctor_get(v___x_1871_, 0);
lean_inc(v_fst_1872_);
lean_dec_ref(v___x_1871_);
return v_fst_1872_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Declaration_getNativeComputationAxioms_spec__0_spec__0(lean_object* v_a_1873_, lean_object* v_as_1874_, size_t v_i_1875_, size_t v_stop_1876_){
_start:
{
uint8_t v___x_1877_; 
v___x_1877_ = lean_usize_dec_eq(v_i_1875_, v_stop_1876_);
if (v___x_1877_ == 0)
{
lean_object* v___x_1878_; uint8_t v___x_1879_; 
v___x_1878_ = lean_array_uget_borrowed(v_as_1874_, v_i_1875_);
v___x_1879_ = lean_name_eq(v_a_1873_, v___x_1878_);
if (v___x_1879_ == 0)
{
size_t v___x_1880_; size_t v___x_1881_; 
v___x_1880_ = ((size_t)1ULL);
v___x_1881_ = lean_usize_add(v_i_1875_, v___x_1880_);
v_i_1875_ = v___x_1881_;
goto _start;
}
else
{
return v___x_1879_;
}
}
else
{
uint8_t v___x_1883_; 
v___x_1883_ = 0;
return v___x_1883_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Declaration_getNativeComputationAxioms_spec__0_spec__0___boxed(lean_object* v_a_1884_, lean_object* v_as_1885_, lean_object* v_i_1886_, lean_object* v_stop_1887_){
_start:
{
size_t v_i_boxed_1888_; size_t v_stop_boxed_1889_; uint8_t v_res_1890_; lean_object* v_r_1891_; 
v_i_boxed_1888_ = lean_unbox_usize(v_i_1886_);
lean_dec(v_i_1886_);
v_stop_boxed_1889_ = lean_unbox_usize(v_stop_1887_);
lean_dec(v_stop_1887_);
v_res_1890_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Declaration_getNativeComputationAxioms_spec__0_spec__0(v_a_1884_, v_as_1885_, v_i_boxed_1888_, v_stop_boxed_1889_);
lean_dec_ref(v_as_1885_);
lean_dec(v_a_1884_);
v_r_1891_ = lean_box(v_res_1890_);
return v_r_1891_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___at___00Lean_Declaration_getNativeComputationAxioms_spec__0(lean_object* v_as_1892_, lean_object* v_a_1893_){
_start:
{
lean_object* v___x_1894_; lean_object* v___x_1895_; uint8_t v___x_1896_; 
v___x_1894_ = lean_unsigned_to_nat(0u);
v___x_1895_ = lean_array_get_size(v_as_1892_);
v___x_1896_ = lean_nat_dec_lt(v___x_1894_, v___x_1895_);
if (v___x_1896_ == 0)
{
return v___x_1896_;
}
else
{
size_t v___x_1897_; size_t v___x_1898_; uint8_t v___x_1899_; 
v___x_1897_ = ((size_t)0ULL);
v___x_1898_ = lean_usize_of_nat(v___x_1895_);
v___x_1899_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Declaration_getNativeComputationAxioms_spec__0_spec__0(v_a_1893_, v_as_1892_, v___x_1897_, v___x_1898_);
return v___x_1899_;
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___at___00Lean_Declaration_getNativeComputationAxioms_spec__0___boxed(lean_object* v_as_1900_, lean_object* v_a_1901_){
_start:
{
uint8_t v_res_1902_; lean_object* v_r_1903_; 
v_res_1902_ = l_Array_contains___at___00Lean_Declaration_getNativeComputationAxioms_spec__0(v_as_1900_, v_a_1901_);
lean_dec(v_a_1901_);
lean_dec_ref(v_as_1900_);
v_r_1903_ = lean_box(v_res_1902_);
return v_r_1903_;
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__0(lean_object* v_c_1904_, lean_object* v_axs_1905_){
_start:
{
uint8_t v___x_1906_; 
v___x_1906_ = l_Lean_isNativeComputationAxiomName(v_c_1904_);
if (v___x_1906_ == 0)
{
lean_dec(v_c_1904_);
return v_axs_1905_;
}
else
{
uint8_t v___x_1907_; 
v___x_1907_ = l_Array_contains___at___00Lean_Declaration_getNativeComputationAxioms_spec__0(v_axs_1905_, v_c_1904_);
if (v___x_1907_ == 0)
{
lean_object* v___x_1908_; 
v___x_1908_ = lean_array_push(v_axs_1905_, v_c_1904_);
return v___x_1908_;
}
else
{
lean_dec(v_c_1904_);
return v_axs_1905_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__7(lean_object* v_x_1910_, lean_object* v_x_1911_){
_start:
{
if (lean_obj_tag(v_x_1911_) == 0)
{
return v_x_1910_;
}
else
{
lean_object* v_head_1912_; lean_object* v_toConstantVal_1913_; lean_object* v_tail_1914_; lean_object* v_value_1915_; lean_object* v_type_1916_; lean_object* v___f_1917_; lean_object* v___x_1918_; lean_object* v___x_1919_; 
v_head_1912_ = lean_ctor_get(v_x_1911_, 0);
lean_inc(v_head_1912_);
v_toConstantVal_1913_ = lean_ctor_get(v_head_1912_, 0);
lean_inc_ref(v_toConstantVal_1913_);
v_tail_1914_ = lean_ctor_get(v_x_1911_, 1);
lean_inc(v_tail_1914_);
lean_dec_ref_known(v_x_1911_, 2);
v_value_1915_ = lean_ctor_get(v_head_1912_, 1);
lean_inc_ref(v_value_1915_);
lean_dec(v_head_1912_);
v_type_1916_ = lean_ctor_get(v_toConstantVal_1913_, 2);
lean_inc_ref(v_type_1916_);
lean_dec_ref(v_toConstantVal_1913_);
v___f_1917_ = ((lean_object*)(l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__7___closed__0));
v___x_1918_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1(v___f_1917_, v_x_1910_, v_type_1916_);
v___x_1919_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1(v___f_1917_, v___x_1918_, v_value_1915_);
v_x_1910_ = v___x_1919_;
v_x_1911_ = v_tail_1914_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__6_spec__9(lean_object* v_x_1921_, lean_object* v_x_1922_){
_start:
{
if (lean_obj_tag(v_x_1922_) == 0)
{
return v_x_1921_;
}
else
{
lean_object* v_head_1923_; lean_object* v_tail_1924_; lean_object* v_type_1925_; lean_object* v___f_1926_; lean_object* v___x_1927_; lean_object* v___x_1928_; lean_object* v_fst_1929_; 
v_head_1923_ = lean_ctor_get(v_x_1922_, 0);
lean_inc(v_head_1923_);
v_tail_1924_ = lean_ctor_get(v_x_1922_, 1);
lean_inc(v_tail_1924_);
lean_dec_ref_known(v_x_1922_, 2);
v_type_1925_ = lean_ctor_get(v_head_1923_, 1);
lean_inc_ref(v_type_1925_);
lean_dec(v_head_1923_);
v___f_1926_ = ((lean_object*)(l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__7___closed__0));
v___x_1927_ = lean_obj_once(&l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3, &l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3_once, _init_l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3);
v___x_1928_ = l_Lean_Expr_FoldConstsImpl_fold___redArg(v___f_1926_, v_type_1925_, v_x_1921_, v___x_1927_);
v_fst_1929_ = lean_ctor_get(v___x_1928_, 0);
lean_inc(v_fst_1929_);
lean_dec_ref(v___x_1928_);
v_x_1921_ = v_fst_1929_;
v_x_1922_ = v_tail_1924_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__6(lean_object* v_x_1931_, lean_object* v_x_1932_){
_start:
{
if (lean_obj_tag(v_x_1932_) == 0)
{
return v_x_1931_;
}
else
{
lean_object* v_head_1933_; lean_object* v_tail_1934_; lean_object* v_type_1935_; lean_object* v___f_1936_; lean_object* v___x_1937_; lean_object* v___x_1938_; lean_object* v_fst_1939_; lean_object* v___x_1940_; 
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
v___x_1940_ = l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__6_spec__9(v_fst_1939_, v_tail_1934_);
return v___x_1940_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__8_spec__12(lean_object* v_x_1941_, lean_object* v_x_1942_){
_start:
{
if (lean_obj_tag(v_x_1942_) == 0)
{
return v_x_1941_;
}
else
{
lean_object* v_head_1943_; lean_object* v_tail_1944_; lean_object* v_type_1945_; lean_object* v_ctors_1946_; lean_object* v___f_1947_; lean_object* v___x_1948_; lean_object* v___x_1949_; lean_object* v_fst_1950_; lean_object* v___x_1951_; 
v_head_1943_ = lean_ctor_get(v_x_1942_, 0);
lean_inc(v_head_1943_);
v_tail_1944_ = lean_ctor_get(v_x_1942_, 1);
lean_inc(v_tail_1944_);
lean_dec_ref_known(v_x_1942_, 2);
v_type_1945_ = lean_ctor_get(v_head_1943_, 1);
lean_inc_ref(v_type_1945_);
v_ctors_1946_ = lean_ctor_get(v_head_1943_, 2);
lean_inc(v_ctors_1946_);
lean_dec(v_head_1943_);
v___f_1947_ = ((lean_object*)(l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__7___closed__0));
v___x_1948_ = lean_obj_once(&l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3, &l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3_once, _init_l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1___closed__3);
v___x_1949_ = l_Lean_Expr_FoldConstsImpl_fold___redArg(v___f_1947_, v_type_1945_, v_x_1941_, v___x_1948_);
v_fst_1950_ = lean_ctor_get(v___x_1949_, 0);
lean_inc(v_fst_1950_);
lean_dec_ref(v___x_1949_);
v___x_1951_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__6(v_fst_1950_, v_ctors_1946_);
v_x_1941_ = v___x_1951_;
v_x_1942_ = v_tail_1944_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__8(lean_object* v_x_1953_, lean_object* v_x_1954_){
_start:
{
if (lean_obj_tag(v_x_1954_) == 0)
{
return v_x_1953_;
}
else
{
lean_object* v_head_1955_; lean_object* v_tail_1956_; lean_object* v_type_1957_; lean_object* v_ctors_1958_; lean_object* v___f_1959_; lean_object* v___x_1960_; lean_object* v___x_1961_; lean_object* v_fst_1962_; lean_object* v___x_1963_; lean_object* v___x_1964_; 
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
v___x_1964_ = l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__8_spec__12(v___x_1963_, v_tail_1956_);
return v___x_1964_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2(lean_object* v_d_1965_, lean_object* v_a_1966_){
_start:
{
lean_object* v___f_1967_; 
v___f_1967_ = ((lean_object*)(l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__7___closed__0));
switch(lean_obj_tag(v_d_1965_))
{
case 0:
{
lean_object* v_val_1968_; lean_object* v_toConstantVal_1969_; lean_object* v_type_1970_; lean_object* v___x_1971_; 
v_val_1968_ = lean_ctor_get(v_d_1965_, 0);
lean_inc_ref(v_val_1968_);
lean_dec_ref_known(v_d_1965_, 1);
v_toConstantVal_1969_ = lean_ctor_get(v_val_1968_, 0);
lean_inc_ref(v_toConstantVal_1969_);
lean_dec_ref(v_val_1968_);
v_type_1970_ = lean_ctor_get(v_toConstantVal_1969_, 2);
lean_inc_ref(v_type_1970_);
lean_dec_ref(v_toConstantVal_1969_);
v___x_1971_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1(v___f_1967_, v_a_1966_, v_type_1970_);
return v___x_1971_;
}
case 4:
{
return v_a_1966_;
}
case 5:
{
lean_object* v_defns_1972_; lean_object* v___x_1973_; 
v_defns_1972_ = lean_ctor_get(v_d_1965_, 0);
lean_inc(v_defns_1972_);
lean_dec_ref_known(v_d_1965_, 1);
v___x_1973_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__7(v_a_1966_, v_defns_1972_);
return v___x_1973_;
}
case 6:
{
lean_object* v_types_1974_; lean_object* v___x_1975_; 
v_types_1974_ = lean_ctor_get(v_d_1965_, 2);
lean_inc(v_types_1974_);
lean_dec_ref_known(v_d_1965_, 3);
v___x_1975_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2_spec__8(v_a_1966_, v_types_1974_);
return v___x_1975_;
}
default: 
{
lean_object* v_val_1976_; lean_object* v_toConstantVal_1977_; lean_object* v_value_1978_; lean_object* v_type_1979_; lean_object* v___x_1980_; lean_object* v___x_1981_; 
v_val_1976_ = lean_ctor_get(v_d_1965_, 0);
lean_inc_ref(v_val_1976_);
lean_dec(v_d_1965_);
v_toConstantVal_1977_ = lean_ctor_get(v_val_1976_, 0);
lean_inc_ref(v_toConstantVal_1977_);
v_value_1978_ = lean_ctor_get(v_val_1976_, 1);
lean_inc_ref(v_value_1978_);
lean_dec_ref(v_val_1976_);
v_type_1979_ = lean_ctor_get(v_toConstantVal_1977_, 2);
lean_inc_ref(v_type_1979_);
lean_dec_ref(v_toConstantVal_1977_);
v___x_1980_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1(v___f_1967_, v_a_1966_, v_type_1979_);
v___x_1981_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2___lam__1(v___f_1967_, v___x_1980_, v_value_1978_);
return v___x_1981_;
}
}
}
}
LEAN_EXPORT uint8_t l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1___lam__0(uint8_t v_r_1982_, lean_object* v_e_1983_){
_start:
{
if (v_r_1982_ == 0)
{
uint8_t v___x_1984_; 
v___x_1984_ = l_Lean_Expr_hasNativeComputationAxiom(v_e_1983_);
return v___x_1984_;
}
else
{
return v_r_1982_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1___lam__0___boxed(lean_object* v_r_1985_, lean_object* v_e_1986_){
_start:
{
uint8_t v_r_boxed_1987_; uint8_t v_res_1988_; lean_object* v_r_1989_; 
v_r_boxed_1987_ = lean_unbox(v_r_1985_);
v_res_1988_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1___lam__0(v_r_boxed_1987_, v_e_1986_);
lean_dec_ref(v_e_1986_);
v_r_1989_ = lean_box(v_res_1988_);
return v_r_1989_;
}
}
LEAN_EXPORT uint8_t l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__2_spec__3(uint8_t v_x_1990_, lean_object* v_x_1991_){
_start:
{
if (lean_obj_tag(v_x_1991_) == 0)
{
return v_x_1990_;
}
else
{
if (v_x_1990_ == 0)
{
lean_object* v_head_1992_; lean_object* v_tail_1993_; lean_object* v_type_1994_; uint8_t v___x_1995_; 
v_head_1992_ = lean_ctor_get(v_x_1991_, 0);
v_tail_1993_ = lean_ctor_get(v_x_1991_, 1);
v_type_1994_ = lean_ctor_get(v_head_1992_, 1);
v___x_1995_ = l_Lean_Expr_hasNativeComputationAxiom(v_type_1994_);
v_x_1990_ = v___x_1995_;
v_x_1991_ = v_tail_1993_;
goto _start;
}
else
{
lean_object* v_tail_1997_; 
v_tail_1997_ = lean_ctor_get(v_x_1991_, 1);
v_x_1991_ = v_tail_1997_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__2_spec__3___boxed(lean_object* v_x_1999_, lean_object* v_x_2000_){
_start:
{
uint8_t v_x_2882__boxed_2001_; uint8_t v_res_2002_; lean_object* v_r_2003_; 
v_x_2882__boxed_2001_ = lean_unbox(v_x_1999_);
v_res_2002_ = l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__2_spec__3(v_x_2882__boxed_2001_, v_x_2000_);
lean_dec(v_x_2000_);
v_r_2003_ = lean_box(v_res_2002_);
return v_r_2003_;
}
}
LEAN_EXPORT uint8_t l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__2(uint8_t v_x_2004_, lean_object* v_x_2005_){
_start:
{
if (lean_obj_tag(v_x_2005_) == 0)
{
return v_x_2004_;
}
else
{
if (v_x_2004_ == 0)
{
lean_object* v_head_2006_; lean_object* v_tail_2007_; lean_object* v_type_2008_; uint8_t v___x_2009_; uint8_t v___x_2010_; 
v_head_2006_ = lean_ctor_get(v_x_2005_, 0);
v_tail_2007_ = lean_ctor_get(v_x_2005_, 1);
v_type_2008_ = lean_ctor_get(v_head_2006_, 1);
v___x_2009_ = l_Lean_Expr_hasNativeComputationAxiom(v_type_2008_);
v___x_2010_ = l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__2_spec__3(v___x_2009_, v_tail_2007_);
return v___x_2010_;
}
else
{
lean_object* v_tail_2011_; uint8_t v___x_2012_; 
v_tail_2011_ = lean_ctor_get(v_x_2005_, 1);
v___x_2012_ = l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__2_spec__3(v_x_2004_, v_tail_2011_);
return v___x_2012_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__2___boxed(lean_object* v_x_2013_, lean_object* v_x_2014_){
_start:
{
uint8_t v_x_2900__boxed_2015_; uint8_t v_res_2016_; lean_object* v_r_2017_; 
v_x_2900__boxed_2015_ = lean_unbox(v_x_2013_);
v_res_2016_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__2(v_x_2900__boxed_2015_, v_x_2014_);
lean_dec(v_x_2014_);
v_r_2017_ = lean_box(v_res_2016_);
return v_r_2017_;
}
}
LEAN_EXPORT uint8_t l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__4_spec__6(uint8_t v_x_2018_, lean_object* v_x_2019_){
_start:
{
if (lean_obj_tag(v_x_2019_) == 0)
{
return v_x_2018_;
}
else
{
lean_object* v_head_2020_; lean_object* v_tail_2021_; lean_object* v_type_2022_; lean_object* v_ctors_2023_; uint8_t v___y_2025_; 
v_head_2020_ = lean_ctor_get(v_x_2019_, 0);
v_tail_2021_ = lean_ctor_get(v_x_2019_, 1);
v_type_2022_ = lean_ctor_get(v_head_2020_, 1);
v_ctors_2023_ = lean_ctor_get(v_head_2020_, 2);
if (v_x_2018_ == 0)
{
uint8_t v___x_2028_; 
v___x_2028_ = l_Lean_Expr_hasNativeComputationAxiom(v_type_2022_);
v___y_2025_ = v___x_2028_;
goto v___jp_2024_;
}
else
{
v___y_2025_ = v_x_2018_;
goto v___jp_2024_;
}
v___jp_2024_:
{
uint8_t v___x_2026_; 
v___x_2026_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__2(v___y_2025_, v_ctors_2023_);
v_x_2018_ = v___x_2026_;
v_x_2019_ = v_tail_2021_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__4_spec__6___boxed(lean_object* v_x_2029_, lean_object* v_x_2030_){
_start:
{
uint8_t v_x_2918__boxed_2031_; uint8_t v_res_2032_; lean_object* v_r_2033_; 
v_x_2918__boxed_2031_ = lean_unbox(v_x_2029_);
v_res_2032_ = l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__4_spec__6(v_x_2918__boxed_2031_, v_x_2030_);
lean_dec(v_x_2030_);
v_r_2033_ = lean_box(v_res_2032_);
return v_r_2033_;
}
}
LEAN_EXPORT uint8_t l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__4(uint8_t v_x_2034_, lean_object* v_x_2035_){
_start:
{
if (lean_obj_tag(v_x_2035_) == 0)
{
return v_x_2034_;
}
else
{
lean_object* v_head_2036_; lean_object* v_tail_2037_; lean_object* v_type_2038_; lean_object* v_ctors_2039_; uint8_t v___y_2041_; 
v_head_2036_ = lean_ctor_get(v_x_2035_, 0);
v_tail_2037_ = lean_ctor_get(v_x_2035_, 1);
v_type_2038_ = lean_ctor_get(v_head_2036_, 1);
v_ctors_2039_ = lean_ctor_get(v_head_2036_, 2);
if (v_x_2034_ == 0)
{
uint8_t v___x_2044_; 
v___x_2044_ = l_Lean_Expr_hasNativeComputationAxiom(v_type_2038_);
v___y_2041_ = v___x_2044_;
goto v___jp_2040_;
}
else
{
v___y_2041_ = v_x_2034_;
goto v___jp_2040_;
}
v___jp_2040_:
{
uint8_t v___x_2042_; uint8_t v___x_2043_; 
v___x_2042_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__2(v___y_2041_, v_ctors_2039_);
v___x_2043_ = l_List_foldlM___at___00List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__4_spec__6(v___x_2042_, v_tail_2037_);
return v___x_2043_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__4___boxed(lean_object* v_x_2045_, lean_object* v_x_2046_){
_start:
{
uint8_t v_x_2938__boxed_2047_; uint8_t v_res_2048_; lean_object* v_r_2049_; 
v_x_2938__boxed_2047_ = lean_unbox(v_x_2045_);
v_res_2048_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__4(v_x_2938__boxed_2047_, v_x_2046_);
lean_dec(v_x_2046_);
v_r_2049_ = lean_box(v_res_2048_);
return v_r_2049_;
}
}
LEAN_EXPORT uint8_t l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__3(uint8_t v_x_2050_, lean_object* v_x_2051_){
_start:
{
if (lean_obj_tag(v_x_2051_) == 0)
{
return v_x_2050_;
}
else
{
lean_object* v_head_2052_; lean_object* v_toConstantVal_2053_; lean_object* v_tail_2054_; lean_object* v_value_2055_; lean_object* v_type_2056_; uint8_t v___x_2057_; uint8_t v___x_2058_; 
v_head_2052_ = lean_ctor_get(v_x_2051_, 0);
v_toConstantVal_2053_ = lean_ctor_get(v_head_2052_, 0);
v_tail_2054_ = lean_ctor_get(v_x_2051_, 1);
v_value_2055_ = lean_ctor_get(v_head_2052_, 1);
v_type_2056_ = lean_ctor_get(v_toConstantVal_2053_, 2);
v___x_2057_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1___lam__0(v_x_2050_, v_type_2056_);
v___x_2058_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1___lam__0(v___x_2057_, v_value_2055_);
v_x_2050_ = v___x_2058_;
v_x_2051_ = v_tail_2054_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__3___boxed(lean_object* v_x_2060_, lean_object* v_x_2061_){
_start:
{
uint8_t v_x_2958__boxed_2062_; uint8_t v_res_2063_; lean_object* v_r_2064_; 
v_x_2958__boxed_2062_ = lean_unbox(v_x_2060_);
v_res_2063_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__3(v_x_2958__boxed_2062_, v_x_2061_);
lean_dec(v_x_2061_);
v_r_2064_ = lean_box(v_res_2063_);
return v_r_2064_;
}
}
LEAN_EXPORT uint8_t l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1(lean_object* v_d_2065_, uint8_t v_a_2066_){
_start:
{
switch(lean_obj_tag(v_d_2065_))
{
case 0:
{
lean_object* v_val_2067_; lean_object* v_toConstantVal_2068_; lean_object* v_type_2069_; uint8_t v___x_2070_; 
v_val_2067_ = lean_ctor_get(v_d_2065_, 0);
v_toConstantVal_2068_ = lean_ctor_get(v_val_2067_, 0);
v_type_2069_ = lean_ctor_get(v_toConstantVal_2068_, 2);
v___x_2070_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1___lam__0(v_a_2066_, v_type_2069_);
return v___x_2070_;
}
case 4:
{
return v_a_2066_;
}
case 5:
{
lean_object* v_defns_2071_; uint8_t v___x_2072_; 
v_defns_2071_ = lean_ctor_get(v_d_2065_, 0);
v___x_2072_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__3(v_a_2066_, v_defns_2071_);
return v___x_2072_;
}
case 6:
{
lean_object* v_types_2073_; uint8_t v___x_2074_; 
v_types_2073_ = lean_ctor_get(v_d_2065_, 2);
v___x_2074_ = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1_spec__4(v_a_2066_, v_types_2073_);
return v___x_2074_;
}
default: 
{
lean_object* v_val_2075_; lean_object* v_toConstantVal_2076_; lean_object* v_value_2077_; lean_object* v_type_2078_; uint8_t v___x_2079_; uint8_t v___x_2080_; 
v_val_2075_ = lean_ctor_get(v_d_2065_, 0);
v_toConstantVal_2076_ = lean_ctor_get(v_val_2075_, 0);
v_value_2077_ = lean_ctor_get(v_val_2075_, 1);
v_type_2078_ = lean_ctor_get(v_toConstantVal_2076_, 2);
v___x_2079_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1___lam__0(v_a_2066_, v_type_2078_);
v___x_2080_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1___lam__0(v___x_2079_, v_value_2077_);
return v___x_2080_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1___boxed(lean_object* v_d_2081_, lean_object* v_a_2082_){
_start:
{
uint8_t v_a_boxed_2083_; uint8_t v_res_2084_; lean_object* v_r_2085_; 
v_a_boxed_2083_ = lean_unbox(v_a_2082_);
v_res_2084_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1(v_d_2081_, v_a_boxed_2083_);
lean_dec(v_d_2081_);
v_r_2085_ = lean_box(v_res_2084_);
return v_r_2085_;
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_getNativeComputationAxioms(lean_object* v_d_2088_){
_start:
{
uint8_t v___x_2089_; uint8_t v___x_2090_; 
v___x_2089_ = 0;
v___x_2090_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__1(v_d_2088_, v___x_2089_);
if (v___x_2090_ == 0)
{
lean_object* v___x_2091_; 
lean_dec(v_d_2088_);
v___x_2091_ = ((lean_object*)(l_Lean_Declaration_getNativeComputationAxioms___closed__0));
return v___x_2091_;
}
else
{
lean_object* v___x_2092_; lean_object* v___x_2093_; 
v___x_2092_ = ((lean_object*)(l_Lean_Declaration_getNativeComputationAxioms___closed__0));
v___x_2093_ = l_Lean_Declaration_foldExprM___at___00Lean_Declaration_getNativeComputationAxioms_spec__2(v_d_2088_, v___x_2092_);
return v___x_2093_;
}
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_checkTrustEvalAsAxioms_spec__2(lean_object* v_x_2094_, lean_object* v_x_2095_){
_start:
{
if (lean_obj_tag(v_x_2094_) == 0)
{
if (lean_obj_tag(v_x_2095_) == 0)
{
uint8_t v___x_2096_; 
v___x_2096_ = 1;
return v___x_2096_;
}
else
{
uint8_t v___x_2097_; 
v___x_2097_ = 0;
return v___x_2097_;
}
}
else
{
if (lean_obj_tag(v_x_2095_) == 0)
{
uint8_t v___x_2098_; 
v___x_2098_ = 0;
return v___x_2098_;
}
else
{
lean_object* v_val_2099_; lean_object* v_val_2100_; uint8_t v_decide_2101_; 
v_val_2099_ = lean_ctor_get(v_x_2094_, 0);
v_val_2100_ = lean_ctor_get(v_x_2095_, 0);
v_decide_2101_ = lean_nat_dec_eq(v_val_2099_, v_val_2100_);
return v_decide_2101_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_checkTrustEvalAsAxioms_spec__2___boxed(lean_object* v_x_2102_, lean_object* v_x_2103_){
_start:
{
uint8_t v_res_2104_; lean_object* v_r_2105_; 
v_res_2104_ = l_instBEqOption_beq___at___00Lean_checkTrustEvalAsAxioms_spec__2(v_x_2102_, v_x_2103_);
lean_dec(v_x_2103_);
lean_dec(v_x_2102_);
v_r_2105_ = lean_box(v_res_2104_);
return v_r_2105_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_checkTrustEvalAsAxioms_spec__6(lean_object* v___x_2106_, lean_object* v_a_2107_, lean_object* v_a_2108_){
_start:
{
if (lean_obj_tag(v_a_2107_) == 0)
{
lean_object* v___x_2109_; 
v___x_2109_ = l_List_reverse___redArg(v_a_2108_);
return v___x_2109_;
}
else
{
lean_object* v_head_2110_; lean_object* v_tail_2111_; lean_object* v___x_2113_; uint8_t v_isShared_2114_; uint8_t v_isSharedCheck_2125_; 
v_head_2110_ = lean_ctor_get(v_a_2107_, 0);
v_tail_2111_ = lean_ctor_get(v_a_2107_, 1);
v_isSharedCheck_2125_ = !lean_is_exclusive(v_a_2107_);
if (v_isSharedCheck_2125_ == 0)
{
v___x_2113_ = v_a_2107_;
v_isShared_2114_ = v_isSharedCheck_2125_;
goto v_resetjp_2112_;
}
else
{
lean_inc(v_tail_2111_);
lean_inc(v_head_2110_);
lean_dec(v_a_2107_);
v___x_2113_ = lean_box(0);
v_isShared_2114_ = v_isSharedCheck_2125_;
goto v_resetjp_2112_;
}
v_resetjp_2112_:
{
lean_object* v___x_2115_; uint8_t v___x_2116_; lean_object* v___x_2117_; lean_object* v___x_2118_; lean_object* v___x_2119_; lean_object* v___x_2120_; lean_object* v___x_2122_; 
v___x_2115_ = lean_unsigned_to_nat(0u);
v___x_2116_ = lean_nat_dec_eq(v___x_2106_, v___x_2115_);
v___x_2117_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__16, &l_Lean_warnIfUsesSorry___closed__16_once, _init_l_Lean_warnIfUsesSorry___closed__16);
v___x_2118_ = l_Lean_MessageData_ofConstName(v_head_2110_, v___x_2116_);
v___x_2119_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2119_, 0, v___x_2117_);
lean_ctor_set(v___x_2119_, 1, v___x_2118_);
v___x_2120_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2120_, 0, v___x_2119_);
lean_ctor_set(v___x_2120_, 1, v___x_2117_);
if (v_isShared_2114_ == 0)
{
lean_ctor_set(v___x_2113_, 1, v_a_2108_);
lean_ctor_set(v___x_2113_, 0, v___x_2120_);
v___x_2122_ = v___x_2113_;
goto v_reusejp_2121_;
}
else
{
lean_object* v_reuseFailAlloc_2124_; 
v_reuseFailAlloc_2124_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2124_, 0, v___x_2120_);
lean_ctor_set(v_reuseFailAlloc_2124_, 1, v_a_2108_);
v___x_2122_ = v_reuseFailAlloc_2124_;
goto v_reusejp_2121_;
}
v_reusejp_2121_:
{
v_a_2107_ = v_tail_2111_;
v_a_2108_ = v___x_2122_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_checkTrustEvalAsAxioms_spec__6___boxed(lean_object* v___x_2126_, lean_object* v_a_2127_, lean_object* v_a_2128_){
_start:
{
lean_object* v_res_2129_; 
v_res_2129_ = l_List_mapTR_loop___at___00Lean_checkTrustEvalAsAxioms_spec__6(v___x_2126_, v_a_2127_, v_a_2128_);
lean_dec(v___x_2126_);
return v_res_2129_;
}
}
LEAN_EXPORT lean_object* l_Lean_logErrorAt___at___00Lean_checkTrustEvalAsAxioms_spec__5(lean_object* v_ref_2130_, lean_object* v_msgData_2131_, lean_object* v___y_2132_, lean_object* v___y_2133_){
_start:
{
uint8_t v___x_2135_; uint8_t v___x_2136_; lean_object* v___x_2137_; 
v___x_2135_ = 2;
v___x_2136_ = 0;
v___x_2137_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11(v_ref_2130_, v_msgData_2131_, v___x_2135_, v___x_2136_, v___y_2132_, v___y_2133_);
return v___x_2137_;
}
}
LEAN_EXPORT lean_object* l_Lean_logErrorAt___at___00Lean_checkTrustEvalAsAxioms_spec__5___boxed(lean_object* v_ref_2138_, lean_object* v_msgData_2139_, lean_object* v___y_2140_, lean_object* v___y_2141_, lean_object* v___y_2142_){
_start:
{
lean_object* v_res_2143_; 
v_res_2143_ = l_Lean_logErrorAt___at___00Lean_checkTrustEvalAsAxioms_spec__5(v_ref_2138_, v_msgData_2139_, v___y_2140_, v___y_2141_);
lean_dec(v___y_2141_);
lean_dec_ref(v___y_2140_);
lean_dec(v_ref_2138_);
return v_res_2143_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__1(void){
_start:
{
lean_object* v___x_2145_; lean_object* v___x_2146_; 
v___x_2145_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__0));
v___x_2146_ = l_Lean_stringToMessageData(v___x_2145_);
return v___x_2146_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__3(void){
_start:
{
lean_object* v___x_2148_; lean_object* v___x_2149_; 
v___x_2148_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__2));
v___x_2149_ = l_Lean_stringToMessageData(v___x_2148_);
return v___x_2149_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__6(void){
_start:
{
lean_object* v___x_2153_; lean_object* v___x_2154_; 
v___x_2153_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__5));
v___x_2154_ = l_Lean_MessageData_ofFormat(v___x_2153_);
return v___x_2154_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__8(void){
_start:
{
lean_object* v___x_2156_; lean_object* v___x_2157_; 
v___x_2156_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__7));
v___x_2157_ = l_Lean_stringToMessageData(v___x_2156_);
return v___x_2157_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__10(void){
_start:
{
lean_object* v___x_2159_; lean_object* v___x_2160_; 
v___x_2159_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__9));
v___x_2160_ = l_Lean_stringToMessageData(v___x_2159_);
return v___x_2160_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7(lean_object* v___x_2161_, lean_object* v_as_2162_, size_t v_sz_2163_, size_t v_i_2164_, lean_object* v_b_2165_, lean_object* v___y_2166_, lean_object* v___y_2167_){
_start:
{
uint8_t v___x_2169_; 
v___x_2169_ = lean_usize_dec_lt(v_i_2164_, v_sz_2163_);
if (v___x_2169_ == 0)
{
lean_object* v___x_2170_; 
v___x_2170_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2170_, 0, v_b_2165_);
return v___x_2170_;
}
else
{
lean_object* v_a_2171_; lean_object* v_fst_2172_; lean_object* v_snd_2173_; lean_object* v___x_2175_; uint8_t v_isShared_2176_; uint8_t v_isSharedCheck_2206_; 
v_a_2171_ = lean_array_uget(v_as_2162_, v_i_2164_);
v_fst_2172_ = lean_ctor_get(v_a_2171_, 0);
v_snd_2173_ = lean_ctor_get(v_a_2171_, 1);
v_isSharedCheck_2206_ = !lean_is_exclusive(v_a_2171_);
if (v_isSharedCheck_2206_ == 0)
{
v___x_2175_ = v_a_2171_;
v_isShared_2176_ = v_isSharedCheck_2206_;
goto v_resetjp_2174_;
}
else
{
lean_inc(v_snd_2173_);
lean_inc(v_fst_2172_);
lean_dec(v_a_2171_);
v___x_2175_ = lean_box(0);
v_isShared_2176_ = v_isSharedCheck_2206_;
goto v_resetjp_2174_;
}
v_resetjp_2174_:
{
lean_object* v___x_2177_; lean_object* v___y_2179_; lean_object* v___x_2194_; lean_object* v___x_2195_; lean_object* v___x_2196_; lean_object* v___x_2197_; lean_object* v___x_2198_; lean_object* v___x_2199_; lean_object* v___x_2200_; uint8_t v___x_2201_; 
v___x_2177_ = lean_box(0);
lean_inc(v_snd_2173_);
v___x_2194_ = lean_array_to_list(v_snd_2173_);
v___x_2195_ = lean_box(0);
v___x_2196_ = l_List_mapTR_loop___at___00Lean_checkTrustEvalAsAxioms_spec__6(v___x_2161_, v___x_2194_, v___x_2195_);
v___x_2197_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__6, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__6_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__6);
v___x_2198_ = l_Lean_MessageData_joinSep(v___x_2196_, v___x_2197_);
v___x_2199_ = lean_array_get_size(v_snd_2173_);
lean_dec(v_snd_2173_);
v___x_2200_ = lean_unsigned_to_nat(1u);
v___x_2201_ = lean_nat_dec_eq(v___x_2199_, v___x_2200_);
if (v___x_2201_ == 0)
{
lean_object* v___x_2202_; lean_object* v___x_2203_; 
v___x_2202_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__8, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__8_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__8);
v___x_2203_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2203_, 0, v___x_2202_);
lean_ctor_set(v___x_2203_, 1, v___x_2198_);
v___y_2179_ = v___x_2203_;
goto v___jp_2178_;
}
else
{
lean_object* v___x_2204_; lean_object* v___x_2205_; 
v___x_2204_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__10, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__10_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__10);
v___x_2205_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2205_, 0, v___x_2204_);
lean_ctor_set(v___x_2205_, 1, v___x_2198_);
v___y_2179_ = v___x_2205_;
goto v___jp_2178_;
}
v___jp_2178_:
{
lean_object* v___x_2180_; lean_object* v___x_2181_; lean_object* v___x_2183_; 
v___x_2180_ = lean_obj_once(&l_Lean_warnIfUsesSorry___closed__16, &l_Lean_warnIfUsesSorry___closed__16_once, _init_l_Lean_warnIfUsesSorry___closed__16);
lean_inc(v_fst_2172_);
v___x_2181_ = l_Lean_MessageData_ofSyntax(v_fst_2172_);
if (v_isShared_2176_ == 0)
{
lean_ctor_set_tag(v___x_2175_, 7);
lean_ctor_set(v___x_2175_, 1, v___x_2181_);
lean_ctor_set(v___x_2175_, 0, v___x_2180_);
v___x_2183_ = v___x_2175_;
goto v_reusejp_2182_;
}
else
{
lean_object* v_reuseFailAlloc_2193_; 
v_reuseFailAlloc_2193_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2193_, 0, v___x_2180_);
lean_ctor_set(v_reuseFailAlloc_2193_, 1, v___x_2181_);
v___x_2183_ = v_reuseFailAlloc_2193_;
goto v_reusejp_2182_;
}
v_reusejp_2182_:
{
lean_object* v___x_2184_; lean_object* v___x_2185_; lean_object* v___x_2186_; lean_object* v___x_2187_; lean_object* v___x_2188_; lean_object* v___x_2189_; 
v___x_2184_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__1);
v___x_2185_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2185_, 0, v___x_2183_);
lean_ctor_set(v___x_2185_, 1, v___x_2184_);
v___x_2186_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2186_, 0, v___x_2185_);
lean_ctor_set(v___x_2186_, 1, v___y_2179_);
v___x_2187_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___closed__3);
v___x_2188_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2188_, 0, v___x_2186_);
lean_ctor_set(v___x_2188_, 1, v___x_2187_);
v___x_2189_ = l_Lean_logErrorAt___at___00Lean_checkTrustEvalAsAxioms_spec__5(v_fst_2172_, v___x_2188_, v___y_2166_, v___y_2167_);
lean_dec(v_fst_2172_);
if (lean_obj_tag(v___x_2189_) == 0)
{
size_t v___x_2190_; size_t v___x_2191_; 
lean_dec_ref_known(v___x_2189_, 1);
v___x_2190_ = ((size_t)1ULL);
v___x_2191_ = lean_usize_add(v_i_2164_, v___x_2190_);
v_i_2164_ = v___x_2191_;
v_b_2165_ = v___x_2177_;
goto _start;
}
else
{
return v___x_2189_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7___boxed(lean_object* v___x_2207_, lean_object* v_as_2208_, lean_object* v_sz_2209_, lean_object* v_i_2210_, lean_object* v_b_2211_, lean_object* v___y_2212_, lean_object* v___y_2213_, lean_object* v___y_2214_){
_start:
{
size_t v_sz_boxed_2215_; size_t v_i_boxed_2216_; lean_object* v_res_2217_; 
v_sz_boxed_2215_ = lean_unbox_usize(v_sz_2209_);
lean_dec(v_sz_2209_);
v_i_boxed_2216_ = lean_unbox_usize(v_i_2210_);
lean_dec(v_i_2210_);
v_res_2217_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7(v___x_2207_, v_as_2208_, v_sz_boxed_2215_, v_i_boxed_2216_, v_b_2211_, v___y_2212_, v___y_2213_);
lean_dec(v___y_2213_);
lean_dec_ref(v___y_2212_);
lean_dec_ref(v_as_2208_);
lean_dec(v___x_2207_);
return v_res_2217_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00Lean_checkTrustEvalAsAxioms_spec__3(lean_object* v___x_2218_, lean_object* v___x_2219_, lean_object* v___x_2220_, lean_object* v_as_2221_, lean_object* v_j_2222_){
_start:
{
uint8_t v___y_2228_; lean_object* v___x_2230_; uint8_t v___x_2231_; 
v___x_2230_ = lean_array_get_size(v_as_2221_);
v___x_2231_ = lean_nat_dec_lt(v_j_2222_, v___x_2230_);
if (v___x_2231_ == 0)
{
lean_object* v___x_2232_; 
lean_dec(v_j_2222_);
v___x_2232_ = lean_box(0);
return v___x_2232_;
}
else
{
lean_object* v___x_2233_; lean_object* v_fst_2234_; lean_object* v___x_2235_; uint8_t v___x_2236_; 
v___x_2233_ = lean_array_fget_borrowed(v_as_2221_, v_j_2222_);
v_fst_2234_ = lean_ctor_get(v___x_2233_, 0);
v___x_2235_ = lean_unsigned_to_nat(0u);
v___x_2236_ = lean_nat_dec_eq(v___x_2219_, v___x_2235_);
if (lean_obj_tag(v___x_2218_) == 0)
{
v___y_2228_ = v___x_2236_;
goto v___jp_2227_;
}
else
{
lean_object* v___x_2237_; uint8_t v___x_2238_; 
v___x_2237_ = l_Lean_Syntax_getPos_x3f(v_fst_2234_, v___x_2236_);
v___x_2238_ = l_instBEqOption_beq___at___00Lean_checkTrustEvalAsAxioms_spec__2(v___x_2237_, v___x_2218_);
lean_dec(v___x_2237_);
if (v___x_2238_ == 0)
{
goto v___jp_2223_;
}
else
{
lean_object* v___x_2239_; uint8_t v___x_2240_; 
v___x_2239_ = l_Lean_Syntax_getTailPos_x3f(v_fst_2234_, v___x_2236_);
v___x_2240_ = l_instBEqOption_beq___at___00Lean_checkTrustEvalAsAxioms_spec__2(v___x_2239_, v___x_2220_);
lean_dec(v___x_2239_);
v___y_2228_ = v___x_2240_;
goto v___jp_2227_;
}
}
}
v___jp_2223_:
{
lean_object* v___x_2224_; lean_object* v___x_2225_; 
v___x_2224_ = lean_unsigned_to_nat(1u);
v___x_2225_ = lean_nat_add(v_j_2222_, v___x_2224_);
lean_dec(v_j_2222_);
v_j_2222_ = v___x_2225_;
goto _start;
}
v___jp_2227_:
{
if (v___y_2228_ == 0)
{
goto v___jp_2223_;
}
else
{
lean_object* v___x_2229_; 
v___x_2229_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2229_, 0, v_j_2222_);
return v___x_2229_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00Lean_checkTrustEvalAsAxioms_spec__3___boxed(lean_object* v___x_2241_, lean_object* v___x_2242_, lean_object* v___x_2243_, lean_object* v_as_2244_, lean_object* v_j_2245_){
_start:
{
lean_object* v_res_2246_; 
v_res_2246_ = l_Array_findIdx_x3f_loop___at___00Lean_checkTrustEvalAsAxioms_spec__3(v___x_2241_, v___x_2242_, v___x_2243_, v_as_2244_, v_j_2245_);
lean_dec_ref(v_as_2244_);
lean_dec(v___x_2243_);
lean_dec(v___x_2242_);
lean_dec(v___x_2241_);
return v_res_2246_;
}
}
LEAN_EXPORT uint8_t l_List_any___at___00Lean_checkTrustEvalAsAxioms_spec__1(lean_object* v___x_2247_, lean_object* v_x_2248_){
_start:
{
if (lean_obj_tag(v_x_2248_) == 0)
{
uint8_t v___x_2249_; 
v___x_2249_ = 0;
return v___x_2249_;
}
else
{
lean_object* v_head_2250_; lean_object* v_tail_2251_; uint8_t v___x_2252_; 
v_head_2250_ = lean_ctor_get(v_x_2248_, 0);
v_tail_2251_ = lean_ctor_get(v_x_2248_, 1);
v___x_2252_ = l_Lean_Name_isPrefixOf(v___x_2247_, v_head_2250_);
if (v___x_2252_ == 0)
{
v_x_2248_ = v_tail_2251_;
goto _start;
}
else
{
return v___x_2252_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_any___at___00Lean_checkTrustEvalAsAxioms_spec__1___boxed(lean_object* v___x_2254_, lean_object* v_x_2255_){
_start:
{
uint8_t v_res_2256_; lean_object* v_r_2257_; 
v_res_2256_ = l_List_any___at___00Lean_checkTrustEvalAsAxioms_spec__1(v___x_2254_, v_x_2255_);
lean_dec(v_x_2255_);
lean_dec(v___x_2254_);
v_r_2257_ = lean_box(v_res_2256_);
return v_r_2257_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__4___redArg(lean_object* v___x_2258_, lean_object* v___x_2259_, lean_object* v___x_2260_, lean_object* v_as_2261_, size_t v_sz_2262_, size_t v_i_2263_, lean_object* v_b_2264_){
_start:
{
lean_object* v_a_2267_; uint8_t v___x_2271_; 
v___x_2271_ = lean_usize_dec_lt(v_i_2263_, v_sz_2262_);
if (v___x_2271_ == 0)
{
lean_object* v___x_2272_; 
v___x_2272_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2272_, 0, v_b_2264_);
return v___x_2272_;
}
else
{
lean_object* v_a_2273_; lean_object* v___x_2274_; 
v_a_2273_ = lean_array_uget_borrowed(v_as_2261_, v_i_2263_);
v___x_2274_ = l_Lean_nativeComputationAxiomPrefix_x3f(v_a_2273_);
if (lean_obj_tag(v___x_2274_) == 1)
{
lean_object* v_val_2275_; lean_object* v___x_2276_; uint8_t v___x_2277_; 
v_val_2275_ = lean_ctor_get(v___x_2274_, 0);
lean_inc(v_val_2275_);
lean_dec_ref_known(v___x_2274_, 1);
v___x_2276_ = l_Lean_privateToUserName(v_val_2275_);
v___x_2277_ = l_List_any___at___00Lean_checkTrustEvalAsAxioms_spec__1(v___x_2276_, v___x_2258_);
lean_dec(v___x_2276_);
if (v___x_2277_ == 0)
{
v_a_2267_ = v_b_2264_;
goto v___jp_2266_;
}
else
{
lean_object* v___x_2278_; 
v___x_2278_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___x_2259_, v_a_2273_);
if (lean_obj_tag(v___x_2278_) == 1)
{
lean_object* v_val_2279_; lean_object* v___x_2280_; uint8_t v___x_2281_; lean_object* v___x_2282_; lean_object* v___x_2283_; lean_object* v___x_2284_; 
v_val_2279_ = lean_ctor_get(v___x_2278_, 0);
lean_inc(v_val_2279_);
lean_dec_ref_known(v___x_2278_, 1);
v___x_2280_ = lean_unsigned_to_nat(0u);
v___x_2281_ = lean_nat_dec_eq(v___x_2260_, v___x_2280_);
v___x_2282_ = l_Lean_Syntax_getPos_x3f(v_val_2279_, v___x_2281_);
v___x_2283_ = l_Lean_Syntax_getTailPos_x3f(v_val_2279_, v___x_2281_);
v___x_2284_ = l_Array_findIdx_x3f_loop___at___00Lean_checkTrustEvalAsAxioms_spec__3(v___x_2282_, v___x_2260_, v___x_2283_, v_b_2264_, v___x_2280_);
lean_dec(v___x_2283_);
lean_dec(v___x_2282_);
if (lean_obj_tag(v___x_2284_) == 1)
{
lean_object* v_val_2285_; lean_object* v___x_2286_; uint8_t v___x_2287_; 
lean_dec(v_val_2279_);
v_val_2285_ = lean_ctor_get(v___x_2284_, 0);
lean_inc(v_val_2285_);
lean_dec_ref_known(v___x_2284_, 1);
v___x_2286_ = lean_array_get_size(v_b_2264_);
v___x_2287_ = lean_nat_dec_lt(v_val_2285_, v___x_2286_);
if (v___x_2287_ == 0)
{
lean_dec(v_val_2285_);
v_a_2267_ = v_b_2264_;
goto v___jp_2266_;
}
else
{
lean_object* v_v_2288_; lean_object* v_fst_2289_; lean_object* v_snd_2290_; lean_object* v___x_2292_; uint8_t v_isShared_2293_; uint8_t v_isSharedCheck_2301_; 
v_v_2288_ = lean_array_fget(v_b_2264_, v_val_2285_);
v_fst_2289_ = lean_ctor_get(v_v_2288_, 0);
v_snd_2290_ = lean_ctor_get(v_v_2288_, 1);
v_isSharedCheck_2301_ = !lean_is_exclusive(v_v_2288_);
if (v_isSharedCheck_2301_ == 0)
{
v___x_2292_ = v_v_2288_;
v_isShared_2293_ = v_isSharedCheck_2301_;
goto v_resetjp_2291_;
}
else
{
lean_inc(v_snd_2290_);
lean_inc(v_fst_2289_);
lean_dec(v_v_2288_);
v___x_2292_ = lean_box(0);
v_isShared_2293_ = v_isSharedCheck_2301_;
goto v_resetjp_2291_;
}
v_resetjp_2291_:
{
lean_object* v___x_2294_; lean_object* v_xs_x27_2295_; lean_object* v___x_2296_; lean_object* v___x_2298_; 
v___x_2294_ = lean_box(0);
v_xs_x27_2295_ = lean_array_fset(v_b_2264_, v_val_2285_, v___x_2294_);
lean_inc(v_a_2273_);
v___x_2296_ = lean_array_push(v_snd_2290_, v_a_2273_);
if (v_isShared_2293_ == 0)
{
lean_ctor_set(v___x_2292_, 1, v___x_2296_);
v___x_2298_ = v___x_2292_;
goto v_reusejp_2297_;
}
else
{
lean_object* v_reuseFailAlloc_2300_; 
v_reuseFailAlloc_2300_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2300_, 0, v_fst_2289_);
lean_ctor_set(v_reuseFailAlloc_2300_, 1, v___x_2296_);
v___x_2298_ = v_reuseFailAlloc_2300_;
goto v_reusejp_2297_;
}
v_reusejp_2297_:
{
lean_object* v___x_2299_; 
v___x_2299_ = lean_array_fset(v_xs_x27_2295_, v_val_2285_, v___x_2298_);
lean_dec(v_val_2285_);
v_a_2267_ = v___x_2299_;
goto v___jp_2266_;
}
}
}
}
else
{
lean_object* v___x_2302_; lean_object* v___x_2303_; lean_object* v___x_2304_; lean_object* v___x_2305_; lean_object* v___x_2306_; 
lean_dec(v___x_2284_);
v___x_2302_ = lean_unsigned_to_nat(1u);
v___x_2303_ = lean_mk_empty_array_with_capacity(v___x_2302_);
lean_inc(v_a_2273_);
v___x_2304_ = lean_array_push(v___x_2303_, v_a_2273_);
v___x_2305_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2305_, 0, v_val_2279_);
lean_ctor_set(v___x_2305_, 1, v___x_2304_);
v___x_2306_ = lean_array_push(v_b_2264_, v___x_2305_);
v_a_2267_ = v___x_2306_;
goto v___jp_2266_;
}
}
else
{
lean_dec(v___x_2278_);
v_a_2267_ = v_b_2264_;
goto v___jp_2266_;
}
}
}
else
{
lean_dec(v___x_2274_);
v_a_2267_ = v_b_2264_;
goto v___jp_2266_;
}
}
v___jp_2266_:
{
size_t v___x_2268_; size_t v___x_2269_; 
v___x_2268_ = ((size_t)1ULL);
v___x_2269_ = lean_usize_add(v_i_2263_, v___x_2268_);
v_i_2263_ = v___x_2269_;
v_b_2264_ = v_a_2267_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__4___redArg___boxed(lean_object* v___x_2307_, lean_object* v___x_2308_, lean_object* v___x_2309_, lean_object* v_as_2310_, lean_object* v_sz_2311_, lean_object* v_i_2312_, lean_object* v_b_2313_, lean_object* v___y_2314_){
_start:
{
size_t v_sz_boxed_2315_; size_t v_i_boxed_2316_; lean_object* v_res_2317_; 
v_sz_boxed_2315_ = lean_unbox_usize(v_sz_2311_);
lean_dec(v_sz_2311_);
v_i_boxed_2316_ = lean_unbox_usize(v_i_2312_);
lean_dec(v_i_2312_);
v_res_2317_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__4___redArg(v___x_2307_, v___x_2308_, v___x_2309_, v_as_2310_, v_sz_boxed_2315_, v_i_boxed_2316_, v_b_2313_);
lean_dec_ref(v_as_2310_);
lean_dec(v___x_2309_);
lean_dec(v___x_2308_);
lean_dec(v___x_2307_);
return v_res_2317_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_checkTrustEvalAsAxioms_spec__0(lean_object* v_a_2318_, lean_object* v_a_2319_){
_start:
{
if (lean_obj_tag(v_a_2318_) == 0)
{
lean_object* v___x_2320_; 
v___x_2320_ = l_List_reverse___redArg(v_a_2319_);
return v___x_2320_;
}
else
{
lean_object* v_head_2321_; lean_object* v_tail_2322_; lean_object* v___x_2324_; uint8_t v_isShared_2325_; uint8_t v_isSharedCheck_2332_; 
v_head_2321_ = lean_ctor_get(v_a_2318_, 0);
v_tail_2322_ = lean_ctor_get(v_a_2318_, 1);
v_isSharedCheck_2332_ = !lean_is_exclusive(v_a_2318_);
if (v_isSharedCheck_2332_ == 0)
{
v___x_2324_ = v_a_2318_;
v_isShared_2325_ = v_isSharedCheck_2332_;
goto v_resetjp_2323_;
}
else
{
lean_inc(v_tail_2322_);
lean_inc(v_head_2321_);
lean_dec(v_a_2318_);
v___x_2324_ = lean_box(0);
v_isShared_2325_ = v_isSharedCheck_2332_;
goto v_resetjp_2323_;
}
v_resetjp_2323_:
{
lean_object* v___x_2326_; lean_object* v___x_2327_; lean_object* v___x_2329_; 
v___x_2326_ = l_Lean_Name_eraseMacroScopes(v_head_2321_);
lean_dec(v_head_2321_);
v___x_2327_ = l_Lean_privateToUserName(v___x_2326_);
if (v_isShared_2325_ == 0)
{
lean_ctor_set(v___x_2324_, 1, v_a_2319_);
lean_ctor_set(v___x_2324_, 0, v___x_2327_);
v___x_2329_ = v___x_2324_;
goto v_reusejp_2328_;
}
else
{
lean_object* v_reuseFailAlloc_2331_; 
v_reuseFailAlloc_2331_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2331_, 0, v___x_2327_);
lean_ctor_set(v_reuseFailAlloc_2331_, 1, v_a_2319_);
v___x_2329_ = v_reuseFailAlloc_2331_;
goto v_reusejp_2328_;
}
v_reusejp_2328_:
{
v_a_2318_ = v_tail_2322_;
v_a_2319_ = v___x_2329_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_checkTrustEvalAsAxioms(lean_object* v_decl_2335_, lean_object* v_a_2336_, lean_object* v_a_2337_){
_start:
{
lean_object* v___x_2339_; lean_object* v___x_2340_; uint8_t v___x_2341_; 
v___x_2339_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_2336_);
v___x_2340_ = l_Lean_trustEvalAsAxioms;
v___x_2341_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v___x_2339_, v___x_2340_);
lean_dec_ref(v___x_2339_);
if (v___x_2341_ == 0)
{
lean_object* v___x_2342_; lean_object* v___x_2343_; lean_object* v___x_2344_; uint8_t v___x_2345_; 
lean_inc(v_decl_2335_);
v___x_2342_ = l_Lean_Declaration_getNativeComputationAxioms(v_decl_2335_);
v___x_2343_ = lean_array_get_size(v___x_2342_);
v___x_2344_ = lean_unsigned_to_nat(0u);
v___x_2345_ = lean_nat_dec_eq(v___x_2343_, v___x_2344_);
if (v___x_2345_ == 0)
{
lean_object* v___x_2346_; lean_object* v___x_2347_; lean_object* v_env_2348_; lean_object* v___x_2349_; lean_object* v_asyncMode_2350_; lean_object* v___x_2351_; lean_object* v___x_2352_; lean_object* v___x_2353_; lean_object* v___x_2354_; lean_object* v___x_2355_; lean_object* v___x_2356_; size_t v_sz_2357_; size_t v___x_2358_; lean_object* v___x_2359_; 
v___x_2346_ = lean_box(1);
v___x_2347_ = lean_st_ref_get(v_a_2337_);
v_env_2348_ = lean_ctor_get(v___x_2347_, 0);
lean_inc_ref(v_env_2348_);
lean_dec(v___x_2347_);
v___x_2349_ = l_Lean_nativeComputationRefExt;
v_asyncMode_2350_ = lean_ctor_get(v___x_2349_, 2);
v___x_2351_ = lean_box(0);
v___x_2352_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_2346_, v___x_2349_, v_env_2348_, v_asyncMode_2350_, v___x_2351_, v___x_2345_);
v___x_2353_ = l_Lean_Declaration_getNames(v_decl_2335_);
v___x_2354_ = lean_box(0);
v___x_2355_ = l_List_mapTR_loop___at___00Lean_checkTrustEvalAsAxioms_spec__0(v___x_2353_, v___x_2354_);
v___x_2356_ = ((lean_object*)(l_Lean_checkTrustEvalAsAxioms___closed__0));
v_sz_2357_ = lean_array_size(v___x_2342_);
v___x_2358_ = ((size_t)0ULL);
v___x_2359_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__4___redArg(v___x_2355_, v___x_2352_, v___x_2343_, v___x_2342_, v_sz_2357_, v___x_2358_, v___x_2356_);
lean_dec_ref(v___x_2342_);
lean_dec(v___x_2352_);
lean_dec(v___x_2355_);
if (lean_obj_tag(v___x_2359_) == 0)
{
lean_object* v_a_2360_; lean_object* v___x_2361_; size_t v_sz_2362_; lean_object* v___x_2363_; 
v_a_2360_ = lean_ctor_get(v___x_2359_, 0);
lean_inc(v_a_2360_);
lean_dec_ref_known(v___x_2359_, 1);
v___x_2361_ = lean_box(0);
v_sz_2362_ = lean_array_size(v_a_2360_);
v___x_2363_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__7(v___x_2343_, v_a_2360_, v_sz_2362_, v___x_2358_, v___x_2361_, v_a_2336_, v_a_2337_);
lean_dec(v_a_2360_);
if (lean_obj_tag(v___x_2363_) == 0)
{
lean_object* v___x_2365_; uint8_t v_isShared_2366_; uint8_t v_isSharedCheck_2370_; 
v_isSharedCheck_2370_ = !lean_is_exclusive(v___x_2363_);
if (v_isSharedCheck_2370_ == 0)
{
lean_object* v_unused_2371_; 
v_unused_2371_ = lean_ctor_get(v___x_2363_, 0);
lean_dec(v_unused_2371_);
v___x_2365_ = v___x_2363_;
v_isShared_2366_ = v_isSharedCheck_2370_;
goto v_resetjp_2364_;
}
else
{
lean_dec(v___x_2363_);
v___x_2365_ = lean_box(0);
v_isShared_2366_ = v_isSharedCheck_2370_;
goto v_resetjp_2364_;
}
v_resetjp_2364_:
{
lean_object* v___x_2368_; 
if (v_isShared_2366_ == 0)
{
lean_ctor_set(v___x_2365_, 0, v___x_2361_);
v___x_2368_ = v___x_2365_;
goto v_reusejp_2367_;
}
else
{
lean_object* v_reuseFailAlloc_2369_; 
v_reuseFailAlloc_2369_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2369_, 0, v___x_2361_);
v___x_2368_ = v_reuseFailAlloc_2369_;
goto v_reusejp_2367_;
}
v_reusejp_2367_:
{
return v___x_2368_;
}
}
}
else
{
return v___x_2363_;
}
}
else
{
lean_object* v_a_2372_; lean_object* v___x_2374_; uint8_t v_isShared_2375_; uint8_t v_isSharedCheck_2379_; 
v_a_2372_ = lean_ctor_get(v___x_2359_, 0);
v_isSharedCheck_2379_ = !lean_is_exclusive(v___x_2359_);
if (v_isSharedCheck_2379_ == 0)
{
v___x_2374_ = v___x_2359_;
v_isShared_2375_ = v_isSharedCheck_2379_;
goto v_resetjp_2373_;
}
else
{
lean_inc(v_a_2372_);
lean_dec(v___x_2359_);
v___x_2374_ = lean_box(0);
v_isShared_2375_ = v_isSharedCheck_2379_;
goto v_resetjp_2373_;
}
v_resetjp_2373_:
{
lean_object* v___x_2377_; 
if (v_isShared_2375_ == 0)
{
v___x_2377_ = v___x_2374_;
goto v_reusejp_2376_;
}
else
{
lean_object* v_reuseFailAlloc_2378_; 
v_reuseFailAlloc_2378_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2378_, 0, v_a_2372_);
v___x_2377_ = v_reuseFailAlloc_2378_;
goto v_reusejp_2376_;
}
v_reusejp_2376_:
{
return v___x_2377_;
}
}
}
}
else
{
lean_object* v___x_2380_; lean_object* v___x_2381_; 
lean_dec_ref(v___x_2342_);
lean_dec(v_decl_2335_);
v___x_2380_ = lean_box(0);
v___x_2381_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2381_, 0, v___x_2380_);
return v___x_2381_;
}
}
else
{
lean_object* v___x_2382_; lean_object* v___x_2383_; 
lean_dec(v_decl_2335_);
v___x_2382_ = lean_box(0);
v___x_2383_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2383_, 0, v___x_2382_);
return v___x_2383_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_checkTrustEvalAsAxioms___boxed(lean_object* v_decl_2384_, lean_object* v_a_2385_, lean_object* v_a_2386_, lean_object* v_a_2387_){
_start:
{
lean_object* v_res_2388_; 
v_res_2388_ = l_Lean_checkTrustEvalAsAxioms(v_decl_2384_, v_a_2385_, v_a_2386_);
lean_dec(v_a_2386_);
lean_dec_ref(v_a_2385_);
return v_res_2388_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__4(lean_object* v___x_2389_, lean_object* v___x_2390_, lean_object* v___x_2391_, lean_object* v_as_2392_, size_t v_sz_2393_, size_t v_i_2394_, lean_object* v_b_2395_, lean_object* v___y_2396_, lean_object* v___y_2397_){
_start:
{
lean_object* v___x_2399_; 
v___x_2399_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__4___redArg(v___x_2389_, v___x_2390_, v___x_2391_, v_as_2392_, v_sz_2393_, v_i_2394_, v_b_2395_);
return v___x_2399_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__4___boxed(lean_object* v___x_2400_, lean_object* v___x_2401_, lean_object* v___x_2402_, lean_object* v_as_2403_, lean_object* v_sz_2404_, lean_object* v_i_2405_, lean_object* v_b_2406_, lean_object* v___y_2407_, lean_object* v___y_2408_, lean_object* v___y_2409_){
_start:
{
size_t v_sz_boxed_2410_; size_t v_i_boxed_2411_; lean_object* v_res_2412_; 
v_sz_boxed_2410_ = lean_unbox_usize(v_sz_2404_);
lean_dec(v_sz_2404_);
v_i_boxed_2411_ = lean_unbox_usize(v_i_2405_);
lean_dec(v_i_2405_);
v_res_2412_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_checkTrustEvalAsAxioms_spec__4(v___x_2400_, v___x_2401_, v___x_2402_, v_as_2403_, v_sz_boxed_2410_, v_i_boxed_2411_, v_b_2406_, v___y_2407_, v___y_2408_);
lean_dec(v___y_2408_);
lean_dec_ref(v___y_2407_);
lean_dec_ref(v_as_2403_);
lean_dec(v___x_2402_);
lean_dec(v___x_2401_);
lean_dec(v___x_2400_);
return v_res_2412_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_2462_; uint8_t v___x_2463_; lean_object* v___x_2464_; lean_object* v___x_2465_; 
v___x_2462_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_initFn___closed__1_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2_));
v___x_2463_ = 0;
v___x_2464_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_initFn___closed__20_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2_));
v___x_2465_ = l_Lean_registerTraceClass(v___x_2462_, v___x_2463_, v___x_2464_);
return v___x_2465_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2____boxed(lean_object* v_a_2466_){
_start:
{
lean_object* v_res_2467_; 
v_res_2467_ = l___private_Lean_AddDecl_0__Lean_initFn_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2_();
return v_res_2467_;
}
}
LEAN_EXPORT lean_object* l_Lean_recordOriginalConstKind(lean_object* v_env_2468_, lean_object* v_declName_2469_, uint8_t v_kind_2470_){
_start:
{
lean_object* v___x_2471_; uint8_t v___x_2472_; lean_object* v___x_2473_; lean_object* v___x_2474_; 
v___x_2471_ = l___private_Lean_OriginalConstKind_0__Lean_privateConstKindsExt;
v___x_2472_ = 0;
v___x_2473_ = lean_box(v_kind_2470_);
v___x_2474_ = l_Lean_MapDeclarationExtension_insert___redArg(v___x_2471_, v_env_2468_, v_declName_2469_, v___x_2473_, v___x_2472_);
return v___x_2474_;
}
}
LEAN_EXPORT lean_object* l_Lean_recordOriginalConstKind___boxed(lean_object* v_env_2475_, lean_object* v_declName_2476_, lean_object* v_kind_2477_){
_start:
{
uint8_t v_kind_boxed_2478_; lean_object* v_res_2479_; 
v_kind_boxed_2478_ = lean_unbox(v_kind_2477_);
v_res_2479_ = l_Lean_recordOriginalConstKind(v_env_2475_, v_declName_2476_, v_kind_boxed_2478_);
return v_res_2479_;
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(lean_object* v_env_2480_, lean_object* v___y_2481_){
_start:
{
lean_object* v___x_2483_; lean_object* v_nextMacroScope_2484_; lean_object* v_ngen_2485_; lean_object* v_auxDeclNGen_2486_; lean_object* v_traceState_2487_; lean_object* v_recordedDeps_2488_; lean_object* v_messages_2489_; lean_object* v_infoState_2490_; lean_object* v_snapshotTasks_2491_; lean_object* v___x_2493_; uint8_t v_isShared_2494_; uint8_t v_isSharedCheck_2502_; 
v___x_2483_ = lean_st_ref_take(v___y_2481_);
v_nextMacroScope_2484_ = lean_ctor_get(v___x_2483_, 1);
v_ngen_2485_ = lean_ctor_get(v___x_2483_, 2);
v_auxDeclNGen_2486_ = lean_ctor_get(v___x_2483_, 3);
v_traceState_2487_ = lean_ctor_get(v___x_2483_, 4);
v_recordedDeps_2488_ = lean_ctor_get(v___x_2483_, 6);
v_messages_2489_ = lean_ctor_get(v___x_2483_, 7);
v_infoState_2490_ = lean_ctor_get(v___x_2483_, 8);
v_snapshotTasks_2491_ = lean_ctor_get(v___x_2483_, 9);
v_isSharedCheck_2502_ = !lean_is_exclusive(v___x_2483_);
if (v_isSharedCheck_2502_ == 0)
{
lean_object* v_unused_2503_; lean_object* v_unused_2504_; 
v_unused_2503_ = lean_ctor_get(v___x_2483_, 5);
lean_dec(v_unused_2503_);
v_unused_2504_ = lean_ctor_get(v___x_2483_, 0);
lean_dec(v_unused_2504_);
v___x_2493_ = v___x_2483_;
v_isShared_2494_ = v_isSharedCheck_2502_;
goto v_resetjp_2492_;
}
else
{
lean_inc(v_snapshotTasks_2491_);
lean_inc(v_infoState_2490_);
lean_inc(v_messages_2489_);
lean_inc(v_recordedDeps_2488_);
lean_inc(v_traceState_2487_);
lean_inc(v_auxDeclNGen_2486_);
lean_inc(v_ngen_2485_);
lean_inc(v_nextMacroScope_2484_);
lean_dec(v___x_2483_);
v___x_2493_ = lean_box(0);
v_isShared_2494_ = v_isSharedCheck_2502_;
goto v_resetjp_2492_;
}
v_resetjp_2492_:
{
lean_object* v___x_2495_; lean_object* v___x_2496_; lean_object* v___x_2498_; 
v___x_2495_ = lean_box(0);
v___x_2496_ = lean_obj_once(&l_Lean_snapshotEnvLinterOptions___closed__2, &l_Lean_snapshotEnvLinterOptions___closed__2_once, _init_l_Lean_snapshotEnvLinterOptions___closed__2);
if (v_isShared_2494_ == 0)
{
lean_ctor_set(v___x_2493_, 5, v___x_2496_);
lean_ctor_set(v___x_2493_, 0, v_env_2480_);
v___x_2498_ = v___x_2493_;
goto v_reusejp_2497_;
}
else
{
lean_object* v_reuseFailAlloc_2501_; 
v_reuseFailAlloc_2501_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2501_, 0, v_env_2480_);
lean_ctor_set(v_reuseFailAlloc_2501_, 1, v_nextMacroScope_2484_);
lean_ctor_set(v_reuseFailAlloc_2501_, 2, v_ngen_2485_);
lean_ctor_set(v_reuseFailAlloc_2501_, 3, v_auxDeclNGen_2486_);
lean_ctor_set(v_reuseFailAlloc_2501_, 4, v_traceState_2487_);
lean_ctor_set(v_reuseFailAlloc_2501_, 5, v___x_2496_);
lean_ctor_set(v_reuseFailAlloc_2501_, 6, v_recordedDeps_2488_);
lean_ctor_set(v_reuseFailAlloc_2501_, 7, v_messages_2489_);
lean_ctor_set(v_reuseFailAlloc_2501_, 8, v_infoState_2490_);
lean_ctor_set(v_reuseFailAlloc_2501_, 9, v_snapshotTasks_2491_);
v___x_2498_ = v_reuseFailAlloc_2501_;
goto v_reusejp_2497_;
}
v_reusejp_2497_:
{
lean_object* v___x_2499_; lean_object* v___x_2500_; 
v___x_2499_ = lean_st_ref_put(v___y_2481_, v___x_2498_);
v___x_2500_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2500_, 0, v___x_2495_);
return v___x_2500_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg___boxed(lean_object* v_env_2505_, lean_object* v___y_2506_, lean_object* v___y_2507_){
_start:
{
lean_object* v_res_2508_; 
v_res_2508_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v_env_2505_, v___y_2506_);
lean_dec(v___y_2506_);
return v_res_2508_;
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1(lean_object* v_env_2509_, lean_object* v___y_2510_, lean_object* v___y_2511_){
_start:
{
lean_object* v___x_2513_; 
v___x_2513_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v_env_2509_, v___y_2511_);
return v___x_2513_;
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___boxed(lean_object* v_env_2514_, lean_object* v___y_2515_, lean_object* v___y_2516_, lean_object* v___y_2517_){
_start:
{
lean_object* v_res_2518_; 
v_res_2518_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1(v_env_2514_, v___y_2515_, v___y_2516_);
lean_dec(v___y_2516_);
lean_dec_ref(v___y_2515_);
return v_res_2518_;
}
}
static lean_object* _init_l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_2519_; lean_object* v___x_2520_; lean_object* v___x_2521_; 
v___x_2519_ = lean_box(0);
v___x_2520_ = l_Lean_interruptExceptionId;
v___x_2521_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2521_, 0, v___x_2520_);
lean_ctor_set(v___x_2521_, 1, v___x_2519_);
return v___x_2521_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3___redArg(){
_start:
{
lean_object* v___x_2523_; lean_object* v___x_2524_; 
v___x_2523_ = lean_obj_once(&l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3___redArg___closed__0, &l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3___redArg___closed__0_once, _init_l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3___redArg___closed__0);
v___x_2524_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2524_, 0, v___x_2523_);
return v___x_2524_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3___redArg___boxed(lean_object* v___y_2525_){
_start:
{
lean_object* v_res_2526_; 
v_res_2526_ = l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3___redArg();
return v_res_2526_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__2___redArg(lean_object* v_msg_2527_, lean_object* v___y_2528_, lean_object* v___y_2529_){
_start:
{
lean_object* v_ref_2531_; lean_object* v___x_2532_; lean_object* v_a_2533_; lean_object* v___x_2535_; uint8_t v_isShared_2536_; uint8_t v_isSharedCheck_2541_; 
v_ref_2531_ = lean_ctor_get(v___y_2528_, 2);
v___x_2532_ = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11_spec__14(v_msg_2527_, v___y_2528_, v___y_2529_);
v_a_2533_ = lean_ctor_get(v___x_2532_, 0);
v_isSharedCheck_2541_ = !lean_is_exclusive(v___x_2532_);
if (v_isSharedCheck_2541_ == 0)
{
v___x_2535_ = v___x_2532_;
v_isShared_2536_ = v_isSharedCheck_2541_;
goto v_resetjp_2534_;
}
else
{
lean_inc(v_a_2533_);
lean_dec(v___x_2532_);
v___x_2535_ = lean_box(0);
v_isShared_2536_ = v_isSharedCheck_2541_;
goto v_resetjp_2534_;
}
v_resetjp_2534_:
{
lean_object* v___x_2537_; lean_object* v___x_2539_; 
lean_inc(v_ref_2531_);
v___x_2537_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2537_, 0, v_ref_2531_);
lean_ctor_set(v___x_2537_, 1, v_a_2533_);
if (v_isShared_2536_ == 0)
{
lean_ctor_set_tag(v___x_2535_, 1);
lean_ctor_set(v___x_2535_, 0, v___x_2537_);
v___x_2539_ = v___x_2535_;
goto v_reusejp_2538_;
}
else
{
lean_object* v_reuseFailAlloc_2540_; 
v_reuseFailAlloc_2540_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2540_, 0, v___x_2537_);
v___x_2539_ = v_reuseFailAlloc_2540_;
goto v_reusejp_2538_;
}
v_reusejp_2538_:
{
return v___x_2539_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_msg_2542_, lean_object* v___y_2543_, lean_object* v___y_2544_, lean_object* v___y_2545_){
_start:
{
lean_object* v_res_2546_; 
v_res_2546_ = l_Lean_throwError___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__2___redArg(v_msg_2542_, v___y_2543_, v___y_2544_);
lean_dec(v___y_2544_);
lean_dec_ref(v___y_2543_);
return v_res_2546_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0___redArg(lean_object* v_ex_2547_, lean_object* v___y_2548_, lean_object* v___y_2549_){
_start:
{
lean_object* v___y_2552_; lean_object* v___y_2553_; 
if (lean_obj_tag(v_ex_2547_) == 16)
{
lean_object* v___x_2557_; lean_object* v_a_2558_; lean_object* v___x_2560_; uint8_t v_isShared_2561_; uint8_t v_isSharedCheck_2565_; 
v___x_2557_ = l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3___redArg();
v_a_2558_ = lean_ctor_get(v___x_2557_, 0);
v_isSharedCheck_2565_ = !lean_is_exclusive(v___x_2557_);
if (v_isSharedCheck_2565_ == 0)
{
v___x_2560_ = v___x_2557_;
v_isShared_2561_ = v_isSharedCheck_2565_;
goto v_resetjp_2559_;
}
else
{
lean_inc(v_a_2558_);
lean_dec(v___x_2557_);
v___x_2560_ = lean_box(0);
v_isShared_2561_ = v_isSharedCheck_2565_;
goto v_resetjp_2559_;
}
v_resetjp_2559_:
{
lean_object* v___x_2563_; 
if (v_isShared_2561_ == 0)
{
v___x_2563_ = v___x_2560_;
goto v_reusejp_2562_;
}
else
{
lean_object* v_reuseFailAlloc_2564_; 
v_reuseFailAlloc_2564_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2564_, 0, v_a_2558_);
v___x_2563_ = v_reuseFailAlloc_2564_;
goto v_reusejp_2562_;
}
v_reusejp_2562_:
{
return v___x_2563_;
}
}
}
else
{
v___y_2552_ = v___y_2548_;
v___y_2553_ = v___y_2549_;
goto v___jp_2551_;
}
v___jp_2551_:
{
lean_object* v___x_2554_; lean_object* v___x_2555_; lean_object* v___x_2556_; 
v___x_2554_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_2552_);
v___x_2555_ = l_Lean_Kernel_Exception_toMessageData(v_ex_2547_, v___x_2554_);
v___x_2556_ = l_Lean_throwError___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__2___redArg(v___x_2555_, v___y_2552_, v___y_2553_);
return v___x_2556_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0___redArg___boxed(lean_object* v_ex_2566_, lean_object* v___y_2567_, lean_object* v___y_2568_, lean_object* v___y_2569_){
_start:
{
lean_object* v_res_2570_; 
v_res_2570_ = l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0___redArg(v_ex_2566_, v___y_2567_, v___y_2568_);
lean_dec(v___y_2568_);
lean_dec_ref(v___y_2567_);
return v_res_2570_;
}
}
LEAN_EXPORT lean_object* l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___redArg(lean_object* v_x_2571_, lean_object* v___y_2572_, lean_object* v___y_2573_){
_start:
{
if (lean_obj_tag(v_x_2571_) == 0)
{
lean_object* v_a_2575_; lean_object* v___x_2576_; 
v_a_2575_ = lean_ctor_get(v_x_2571_, 0);
lean_inc(v_a_2575_);
lean_dec_ref_known(v_x_2571_, 1);
v___x_2576_ = l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0___redArg(v_a_2575_, v___y_2572_, v___y_2573_);
return v___x_2576_;
}
else
{
lean_object* v_a_2577_; lean_object* v___x_2579_; uint8_t v_isShared_2580_; uint8_t v_isSharedCheck_2584_; 
v_a_2577_ = lean_ctor_get(v_x_2571_, 0);
v_isSharedCheck_2584_ = !lean_is_exclusive(v_x_2571_);
if (v_isSharedCheck_2584_ == 0)
{
v___x_2579_ = v_x_2571_;
v_isShared_2580_ = v_isSharedCheck_2584_;
goto v_resetjp_2578_;
}
else
{
lean_inc(v_a_2577_);
lean_dec(v_x_2571_);
v___x_2579_ = lean_box(0);
v_isShared_2580_ = v_isSharedCheck_2584_;
goto v_resetjp_2578_;
}
v_resetjp_2578_:
{
lean_object* v___x_2582_; 
if (v_isShared_2580_ == 0)
{
lean_ctor_set_tag(v___x_2579_, 0);
v___x_2582_ = v___x_2579_;
goto v_reusejp_2581_;
}
else
{
lean_object* v_reuseFailAlloc_2583_; 
v_reuseFailAlloc_2583_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2583_, 0, v_a_2577_);
v___x_2582_ = v_reuseFailAlloc_2583_;
goto v_reusejp_2581_;
}
v_reusejp_2581_:
{
return v___x_2582_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___redArg___boxed(lean_object* v_x_2585_, lean_object* v___y_2586_, lean_object* v___y_2587_, lean_object* v___y_2588_){
_start:
{
lean_object* v_res_2589_; 
v_res_2589_ = l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___redArg(v_x_2585_, v___y_2586_, v___y_2587_);
lean_dec(v___y_2587_);
lean_dec_ref(v___y_2586_);
return v_res_2589_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__3(void){
_start:
{
lean_object* v___x_2596_; lean_object* v___x_2597_; 
v___x_2596_ = lean_unsigned_to_nat(1u);
v___x_2597_ = l_Lean_Level_ofNat(v___x_2596_);
return v___x_2597_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__4(void){
_start:
{
lean_object* v___x_2598_; lean_object* v___x_2599_; lean_object* v___x_2600_; 
v___x_2598_ = lean_box(0);
v___x_2599_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__3, &l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__3_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__3);
v___x_2600_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2600_, 0, v___x_2599_);
lean_ctor_set(v___x_2600_, 1, v___x_2598_);
return v___x_2600_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__5(void){
_start:
{
lean_object* v___x_2601_; lean_object* v___x_2602_; lean_object* v___x_2603_; 
v___x_2601_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__4, &l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__4_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__4);
v___x_2602_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__2));
v___x_2603_ = l_Lean_mkConst(v___x_2602_, v___x_2601_);
return v___x_2603_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__6(void){
_start:
{
lean_object* v___x_2604_; lean_object* v___x_2605_; 
v___x_2604_ = lean_unsigned_to_nat(0u);
v___x_2605_ = l_Lean_Level_ofNat(v___x_2604_);
return v___x_2605_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__7(void){
_start:
{
lean_object* v___x_2606_; lean_object* v___x_2607_; 
v___x_2606_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__6, &l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__6_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__6);
v___x_2607_ = l_Lean_mkSort(v___x_2606_);
return v___x_2607_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__11(void){
_start:
{
lean_object* v___x_2613_; lean_object* v___x_2614_; lean_object* v___x_2615_; 
v___x_2613_ = lean_box(0);
v___x_2614_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__10));
v___x_2615_ = l_Lean_mkConst(v___x_2614_, v___x_2613_);
return v___x_2615_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__12(void){
_start:
{
lean_object* v___x_2616_; lean_object* v___x_2617_; lean_object* v___x_2618_; lean_object* v___x_2619_; 
v___x_2616_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__11, &l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__11_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__11);
v___x_2617_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__7, &l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__7_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__7);
v___x_2618_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__5, &l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__5_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__5);
v___x_2619_ = l_Lean_mkAppB(v___x_2618_, v___x_2617_, v___x_2616_);
return v___x_2619_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg(lean_object* v_as_x27_2625_, lean_object* v_b_2626_, lean_object* v___y_2627_, lean_object* v___y_2628_){
_start:
{
if (lean_obj_tag(v_as_x27_2625_) == 0)
{
lean_object* v___x_2630_; 
v___x_2630_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2630_, 0, v_b_2626_);
return v___x_2630_;
}
else
{
lean_object* v_head_2631_; lean_object* v_tail_2632_; lean_object* v___x_2633_; lean_object* v_a_2635_; lean_object* v___x_2641_; lean_object* v___x_2642_; lean_object* v___x_2643_; uint8_t v___x_2644_; lean_object* v___x_2645_; lean_object* v___x_2646_; lean_object* v___x_2647_; lean_object* v_toCold_2648_; lean_object* v_env_2649_; lean_object* v_cancelTk_x3f_2650_; lean_object* v___x_2651_; lean_object* v___x_2652_; lean_object* v___x_2653_; 
lean_dec_ref(v_b_2626_);
v_head_2631_ = lean_ctor_get(v_as_x27_2625_, 0);
v_tail_2632_ = lean_ctor_get(v_as_x27_2625_, 1);
v___x_2633_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__0));
v___x_2641_ = lean_box(0);
v___x_2642_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__12, &l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__12_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__12);
lean_inc(v_head_2631_);
v___x_2643_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2643_, 0, v_head_2631_);
lean_ctor_set(v___x_2643_, 1, v___x_2641_);
lean_ctor_set(v___x_2643_, 2, v___x_2642_);
v___x_2644_ = 0;
v___x_2645_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2645_, 0, v___x_2643_);
lean_ctor_set_uint8(v___x_2645_, sizeof(void*)*1, v___x_2644_);
v___x_2646_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2646_, 0, v___x_2645_);
v___x_2647_ = lean_st_ref_get(v___y_2628_);
v_toCold_2648_ = lean_ctor_get(v___y_2627_, 0);
v_env_2649_ = lean_ctor_get(v___x_2647_, 0);
lean_inc_ref(v_env_2649_);
lean_dec(v___x_2647_);
v_cancelTk_x3f_2650_ = lean_ctor_get(v_toCold_2648_, 10);
v___x_2651_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_2627_);
v___x_2652_ = l___private_Lean_AddDecl_0__Lean_Environment_addDeclAux(v_env_2649_, v___x_2651_, v___x_2646_, v_cancelTk_x3f_2650_);
lean_dec_ref_known(v___x_2646_, 1);
lean_dec_ref(v___x_2651_);
v___x_2653_ = l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___redArg(v___x_2652_, v___y_2627_, v___y_2628_);
if (lean_obj_tag(v___x_2653_) == 0)
{
lean_object* v_a_2654_; lean_object* v___x_2655_; lean_object* v___x_2657_; uint8_t v_isShared_2658_; uint8_t v_isSharedCheck_2663_; 
v_a_2654_ = lean_ctor_get(v___x_2653_, 0);
lean_inc(v_a_2654_);
lean_dec_ref_known(v___x_2653_, 1);
v___x_2655_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v_a_2654_, v___y_2628_);
v_isSharedCheck_2663_ = !lean_is_exclusive(v___x_2655_);
if (v_isSharedCheck_2663_ == 0)
{
lean_object* v_unused_2664_; 
v_unused_2664_ = lean_ctor_get(v___x_2655_, 0);
lean_dec(v_unused_2664_);
v___x_2657_ = v___x_2655_;
v_isShared_2658_ = v_isSharedCheck_2663_;
goto v_resetjp_2656_;
}
else
{
lean_dec(v___x_2655_);
v___x_2657_ = lean_box(0);
v_isShared_2658_ = v_isSharedCheck_2663_;
goto v_resetjp_2656_;
}
v_resetjp_2656_:
{
lean_object* v___x_2659_; lean_object* v___x_2661_; 
v___x_2659_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__14));
if (v_isShared_2658_ == 0)
{
lean_ctor_set(v___x_2657_, 0, v___x_2659_);
v___x_2661_ = v___x_2657_;
goto v_reusejp_2660_;
}
else
{
lean_object* v_reuseFailAlloc_2662_; 
v_reuseFailAlloc_2662_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2662_, 0, v___x_2659_);
v___x_2661_ = v_reuseFailAlloc_2662_;
goto v_reusejp_2660_;
}
v_reusejp_2660_:
{
return v___x_2661_;
}
}
}
else
{
lean_object* v_a_2665_; 
v_a_2665_ = lean_ctor_get(v___x_2653_, 0);
lean_inc(v_a_2665_);
lean_dec_ref_known(v___x_2653_, 1);
v_a_2635_ = v_a_2665_;
goto v___jp_2634_;
}
v___jp_2634_:
{
uint8_t v___x_2636_; 
v___x_2636_ = l_Lean_Exception_isInterrupt(v_a_2635_);
if (v___x_2636_ == 0)
{
uint8_t v___x_2637_; 
lean_inc_ref(v_a_2635_);
v___x_2637_ = l_Lean_Exception_isRuntime(v_a_2635_);
if (v___x_2637_ == 0)
{
lean_dec_ref(v_a_2635_);
v_as_x27_2625_ = v_tail_2632_;
v_b_2626_ = v___x_2633_;
goto _start;
}
else
{
lean_object* v___x_2639_; 
v___x_2639_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2639_, 0, v_a_2635_);
return v___x_2639_;
}
}
else
{
lean_object* v___x_2640_; 
v___x_2640_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2640_, 0, v_a_2635_);
return v___x_2640_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___boxed(lean_object* v_as_x27_2666_, lean_object* v_b_2667_, lean_object* v___y_2668_, lean_object* v___y_2669_, lean_object* v___y_2670_){
_start:
{
lean_object* v_res_2671_; 
v_res_2671_ = l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg(v_as_x27_2666_, v_b_2667_, v___y_2668_, v___y_2669_);
lean_dec(v___y_2669_);
lean_dec_ref(v___y_2668_);
lean_dec(v_as_x27_2666_);
return v_res_2671_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom(lean_object* v_decl_2672_, lean_object* v_a_2673_, lean_object* v_a_2674_){
_start:
{
lean_object* v___y_2677_; lean_object* v___y_2678_; lean_object* v_a_2705_; lean_object* v_a_2711_; 
switch(lean_obj_tag(v_decl_2672_))
{
case 1:
{
lean_object* v_val_2716_; lean_object* v_toConstantVal_2717_; uint8_t v___x_2718_; lean_object* v___x_2719_; lean_object* v_fallbackDecl_2720_; lean_object* v___x_2721_; lean_object* v_toCold_2722_; lean_object* v_env_2723_; lean_object* v_cancelTk_x3f_2724_; lean_object* v___x_2725_; lean_object* v___x_2726_; lean_object* v___x_2727_; 
v_val_2716_ = lean_ctor_get(v_decl_2672_, 0);
v_toConstantVal_2717_ = lean_ctor_get(v_val_2716_, 0);
v___x_2718_ = 0;
lean_inc_ref(v_toConstantVal_2717_);
v___x_2719_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2719_, 0, v_toConstantVal_2717_);
lean_ctor_set_uint8(v___x_2719_, sizeof(void*)*1, v___x_2718_);
v_fallbackDecl_2720_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_fallbackDecl_2720_, 0, v___x_2719_);
v___x_2721_ = lean_st_ref_get(v_a_2674_);
v_toCold_2722_ = lean_ctor_get(v_a_2673_, 0);
v_env_2723_ = lean_ctor_get(v___x_2721_, 0);
lean_inc_ref(v_env_2723_);
lean_dec(v___x_2721_);
v_cancelTk_x3f_2724_ = lean_ctor_get(v_toCold_2722_, 10);
v___x_2725_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_2673_);
v___x_2726_ = l___private_Lean_AddDecl_0__Lean_Environment_addDeclAux(v_env_2723_, v___x_2725_, v_fallbackDecl_2720_, v_cancelTk_x3f_2724_);
lean_dec_ref_known(v_fallbackDecl_2720_, 1);
lean_dec_ref(v___x_2725_);
v___x_2727_ = l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___redArg(v___x_2726_, v_a_2673_, v_a_2674_);
if (lean_obj_tag(v___x_2727_) == 0)
{
lean_object* v_a_2728_; lean_object* v___x_2729_; lean_object* v___x_2731_; uint8_t v_isShared_2732_; uint8_t v_isSharedCheck_2737_; 
lean_dec_ref_known(v_decl_2672_, 1);
v_a_2728_ = lean_ctor_get(v___x_2727_, 0);
lean_inc(v_a_2728_);
lean_dec_ref_known(v___x_2727_, 1);
v___x_2729_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v_a_2728_, v_a_2674_);
v_isSharedCheck_2737_ = !lean_is_exclusive(v___x_2729_);
if (v_isSharedCheck_2737_ == 0)
{
lean_object* v_unused_2738_; 
v_unused_2738_ = lean_ctor_get(v___x_2729_, 0);
lean_dec(v_unused_2738_);
v___x_2731_ = v___x_2729_;
v_isShared_2732_ = v_isSharedCheck_2737_;
goto v_resetjp_2730_;
}
else
{
lean_dec(v___x_2729_);
v___x_2731_ = lean_box(0);
v_isShared_2732_ = v_isSharedCheck_2737_;
goto v_resetjp_2730_;
}
v_resetjp_2730_:
{
lean_object* v___x_2733_; lean_object* v___x_2735_; 
v___x_2733_ = lean_box(0);
if (v_isShared_2732_ == 0)
{
lean_ctor_set(v___x_2731_, 0, v___x_2733_);
v___x_2735_ = v___x_2731_;
goto v_reusejp_2734_;
}
else
{
lean_object* v_reuseFailAlloc_2736_; 
v_reuseFailAlloc_2736_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2736_, 0, v___x_2733_);
v___x_2735_ = v_reuseFailAlloc_2736_;
goto v_reusejp_2734_;
}
v_reusejp_2734_:
{
return v___x_2735_;
}
}
}
else
{
lean_object* v_a_2739_; 
v_a_2739_ = lean_ctor_get(v___x_2727_, 0);
lean_inc(v_a_2739_);
lean_dec_ref_known(v___x_2727_, 1);
v_a_2705_ = v_a_2739_;
goto v___jp_2704_;
}
}
case 2:
{
lean_object* v_val_2740_; lean_object* v_toConstantVal_2741_; uint8_t v___x_2742_; lean_object* v___x_2743_; lean_object* v_fallbackDecl_2744_; lean_object* v___x_2745_; lean_object* v_toCold_2746_; lean_object* v_env_2747_; lean_object* v_cancelTk_x3f_2748_; lean_object* v___x_2749_; lean_object* v___x_2750_; lean_object* v___x_2751_; 
v_val_2740_ = lean_ctor_get(v_decl_2672_, 0);
v_toConstantVal_2741_ = lean_ctor_get(v_val_2740_, 0);
v___x_2742_ = 0;
lean_inc_ref(v_toConstantVal_2741_);
v___x_2743_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2743_, 0, v_toConstantVal_2741_);
lean_ctor_set_uint8(v___x_2743_, sizeof(void*)*1, v___x_2742_);
v_fallbackDecl_2744_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_fallbackDecl_2744_, 0, v___x_2743_);
v___x_2745_ = lean_st_ref_get(v_a_2674_);
v_toCold_2746_ = lean_ctor_get(v_a_2673_, 0);
v_env_2747_ = lean_ctor_get(v___x_2745_, 0);
lean_inc_ref(v_env_2747_);
lean_dec(v___x_2745_);
v_cancelTk_x3f_2748_ = lean_ctor_get(v_toCold_2746_, 10);
v___x_2749_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_2673_);
v___x_2750_ = l___private_Lean_AddDecl_0__Lean_Environment_addDeclAux(v_env_2747_, v___x_2749_, v_fallbackDecl_2744_, v_cancelTk_x3f_2748_);
lean_dec_ref_known(v_fallbackDecl_2744_, 1);
lean_dec_ref(v___x_2749_);
v___x_2751_ = l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___redArg(v___x_2750_, v_a_2673_, v_a_2674_);
if (lean_obj_tag(v___x_2751_) == 0)
{
lean_object* v_a_2752_; lean_object* v___x_2753_; lean_object* v___x_2755_; uint8_t v_isShared_2756_; uint8_t v_isSharedCheck_2761_; 
lean_dec_ref_known(v_decl_2672_, 1);
v_a_2752_ = lean_ctor_get(v___x_2751_, 0);
lean_inc(v_a_2752_);
lean_dec_ref_known(v___x_2751_, 1);
v___x_2753_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v_a_2752_, v_a_2674_);
v_isSharedCheck_2761_ = !lean_is_exclusive(v___x_2753_);
if (v_isSharedCheck_2761_ == 0)
{
lean_object* v_unused_2762_; 
v_unused_2762_ = lean_ctor_get(v___x_2753_, 0);
lean_dec(v_unused_2762_);
v___x_2755_ = v___x_2753_;
v_isShared_2756_ = v_isSharedCheck_2761_;
goto v_resetjp_2754_;
}
else
{
lean_dec(v___x_2753_);
v___x_2755_ = lean_box(0);
v_isShared_2756_ = v_isSharedCheck_2761_;
goto v_resetjp_2754_;
}
v_resetjp_2754_:
{
lean_object* v___x_2757_; lean_object* v___x_2759_; 
v___x_2757_ = lean_box(0);
if (v_isShared_2756_ == 0)
{
lean_ctor_set(v___x_2755_, 0, v___x_2757_);
v___x_2759_ = v___x_2755_;
goto v_reusejp_2758_;
}
else
{
lean_object* v_reuseFailAlloc_2760_; 
v_reuseFailAlloc_2760_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2760_, 0, v___x_2757_);
v___x_2759_ = v_reuseFailAlloc_2760_;
goto v_reusejp_2758_;
}
v_reusejp_2758_:
{
return v___x_2759_;
}
}
}
else
{
lean_object* v_a_2763_; 
v_a_2763_ = lean_ctor_get(v___x_2751_, 0);
lean_inc(v_a_2763_);
lean_dec_ref_known(v___x_2751_, 1);
v_a_2711_ = v_a_2763_;
goto v___jp_2710_;
}
}
default: 
{
v___y_2677_ = v_a_2673_;
v___y_2678_ = v_a_2674_;
goto v___jp_2676_;
}
}
v___jp_2676_:
{
lean_object* v___x_2679_; lean_object* v___x_2680_; lean_object* v___x_2681_; lean_object* v___x_2682_; 
v___x_2679_ = l_Lean_Declaration_getNames(v_decl_2672_);
v___x_2680_ = lean_box(0);
v___x_2681_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg___closed__0));
v___x_2682_ = l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg(v___x_2679_, v___x_2681_, v___y_2677_, v___y_2678_);
lean_dec(v___x_2679_);
if (lean_obj_tag(v___x_2682_) == 0)
{
lean_object* v_a_2683_; lean_object* v___x_2685_; uint8_t v_isShared_2686_; uint8_t v_isSharedCheck_2695_; 
v_a_2683_ = lean_ctor_get(v___x_2682_, 0);
v_isSharedCheck_2695_ = !lean_is_exclusive(v___x_2682_);
if (v_isSharedCheck_2695_ == 0)
{
v___x_2685_ = v___x_2682_;
v_isShared_2686_ = v_isSharedCheck_2695_;
goto v_resetjp_2684_;
}
else
{
lean_inc(v_a_2683_);
lean_dec(v___x_2682_);
v___x_2685_ = lean_box(0);
v_isShared_2686_ = v_isSharedCheck_2695_;
goto v_resetjp_2684_;
}
v_resetjp_2684_:
{
lean_object* v_fst_2687_; 
v_fst_2687_ = lean_ctor_get(v_a_2683_, 0);
lean_inc(v_fst_2687_);
lean_dec(v_a_2683_);
if (lean_obj_tag(v_fst_2687_) == 0)
{
lean_object* v___x_2689_; 
if (v_isShared_2686_ == 0)
{
lean_ctor_set(v___x_2685_, 0, v___x_2680_);
v___x_2689_ = v___x_2685_;
goto v_reusejp_2688_;
}
else
{
lean_object* v_reuseFailAlloc_2690_; 
v_reuseFailAlloc_2690_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2690_, 0, v___x_2680_);
v___x_2689_ = v_reuseFailAlloc_2690_;
goto v_reusejp_2688_;
}
v_reusejp_2688_:
{
return v___x_2689_;
}
}
else
{
lean_object* v_val_2691_; lean_object* v___x_2693_; 
v_val_2691_ = lean_ctor_get(v_fst_2687_, 0);
lean_inc(v_val_2691_);
lean_dec_ref_known(v_fst_2687_, 1);
if (v_isShared_2686_ == 0)
{
lean_ctor_set(v___x_2685_, 0, v_val_2691_);
v___x_2693_ = v___x_2685_;
goto v_reusejp_2692_;
}
else
{
lean_object* v_reuseFailAlloc_2694_; 
v_reuseFailAlloc_2694_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2694_, 0, v_val_2691_);
v___x_2693_ = v_reuseFailAlloc_2694_;
goto v_reusejp_2692_;
}
v_reusejp_2692_:
{
return v___x_2693_;
}
}
}
}
else
{
lean_object* v_a_2696_; lean_object* v___x_2698_; uint8_t v_isShared_2699_; uint8_t v_isSharedCheck_2703_; 
v_a_2696_ = lean_ctor_get(v___x_2682_, 0);
v_isSharedCheck_2703_ = !lean_is_exclusive(v___x_2682_);
if (v_isSharedCheck_2703_ == 0)
{
v___x_2698_ = v___x_2682_;
v_isShared_2699_ = v_isSharedCheck_2703_;
goto v_resetjp_2697_;
}
else
{
lean_inc(v_a_2696_);
lean_dec(v___x_2682_);
v___x_2698_ = lean_box(0);
v_isShared_2699_ = v_isSharedCheck_2703_;
goto v_resetjp_2697_;
}
v_resetjp_2697_:
{
lean_object* v___x_2701_; 
if (v_isShared_2699_ == 0)
{
v___x_2701_ = v___x_2698_;
goto v_reusejp_2700_;
}
else
{
lean_object* v_reuseFailAlloc_2702_; 
v_reuseFailAlloc_2702_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2702_, 0, v_a_2696_);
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
v___jp_2704_:
{
uint8_t v___x_2706_; 
v___x_2706_ = l_Lean_Exception_isInterrupt(v_a_2705_);
if (v___x_2706_ == 0)
{
uint8_t v___x_2707_; 
lean_inc_ref(v_a_2705_);
v___x_2707_ = l_Lean_Exception_isRuntime(v_a_2705_);
if (v___x_2707_ == 0)
{
lean_dec_ref(v_a_2705_);
v___y_2677_ = v_a_2673_;
v___y_2678_ = v_a_2674_;
goto v___jp_2676_;
}
else
{
lean_object* v___x_2708_; 
lean_dec(v_decl_2672_);
v___x_2708_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2708_, 0, v_a_2705_);
return v___x_2708_;
}
}
else
{
lean_object* v___x_2709_; 
lean_dec(v_decl_2672_);
v___x_2709_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2709_, 0, v_a_2705_);
return v___x_2709_;
}
}
v___jp_2710_:
{
uint8_t v___x_2712_; 
v___x_2712_ = l_Lean_Exception_isInterrupt(v_a_2711_);
if (v___x_2712_ == 0)
{
uint8_t v___x_2713_; 
lean_inc_ref(v_a_2711_);
v___x_2713_ = l_Lean_Exception_isRuntime(v_a_2711_);
if (v___x_2713_ == 0)
{
lean_dec_ref(v_a_2711_);
v___y_2677_ = v_a_2673_;
v___y_2678_ = v_a_2674_;
goto v___jp_2676_;
}
else
{
lean_object* v___x_2714_; 
lean_dec(v_decl_2672_);
v___x_2714_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2714_, 0, v_a_2711_);
return v___x_2714_;
}
}
else
{
lean_object* v___x_2715_; 
lean_dec(v_decl_2672_);
v___x_2715_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2715_, 0, v_a_2711_);
return v___x_2715_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom___boxed(lean_object* v_decl_2764_, lean_object* v_a_2765_, lean_object* v_a_2766_, lean_object* v_a_2767_){
_start:
{
lean_object* v_res_2768_; 
v_res_2768_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom(v_decl_2764_, v_a_2765_, v_a_2766_);
lean_dec(v_a_2766_);
lean_dec_ref(v_a_2765_);
return v_res_2768_;
}
}
LEAN_EXPORT lean_object* l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0(lean_object* v_00_u03b1_2769_, lean_object* v_x_2770_, lean_object* v___y_2771_, lean_object* v___y_2772_){
_start:
{
lean_object* v___x_2774_; 
v___x_2774_ = l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___redArg(v_x_2770_, v___y_2771_, v___y_2772_);
return v___x_2774_;
}
}
LEAN_EXPORT lean_object* l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___boxed(lean_object* v_00_u03b1_2775_, lean_object* v_x_2776_, lean_object* v___y_2777_, lean_object* v___y_2778_, lean_object* v___y_2779_){
_start:
{
lean_object* v_res_2780_; 
v_res_2780_ = l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0(v_00_u03b1_2775_, v_x_2776_, v___y_2777_, v___y_2778_);
lean_dec(v___y_2778_);
lean_dec_ref(v___y_2777_);
return v_res_2780_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2(lean_object* v_as_2781_, lean_object* v_as_x27_2782_, lean_object* v_b_2783_, lean_object* v_a_2784_, lean_object* v___y_2785_, lean_object* v___y_2786_){
_start:
{
lean_object* v___x_2788_; 
v___x_2788_ = l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___redArg(v_as_x27_2782_, v_b_2783_, v___y_2785_, v___y_2786_);
return v___x_2788_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2___boxed(lean_object* v_as_2789_, lean_object* v_as_x27_2790_, lean_object* v_b_2791_, lean_object* v_a_2792_, lean_object* v___y_2793_, lean_object* v___y_2794_, lean_object* v___y_2795_){
_start:
{
lean_object* v_res_2796_; 
v_res_2796_ = l_List_forIn_x27_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__2(v_as_2789_, v_as_x27_2790_, v_b_2791_, v_a_2792_, v___y_2793_, v___y_2794_);
lean_dec(v___y_2794_);
lean_dec_ref(v___y_2793_);
lean_dec(v_as_x27_2790_);
lean_dec(v_as_2789_);
return v_res_2796_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3(lean_object* v_00_u03b1_2797_, lean_object* v___y_2798_, lean_object* v___y_2799_){
_start:
{
lean_object* v___x_2801_; 
v___x_2801_ = l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3___redArg();
return v___x_2801_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3___boxed(lean_object* v_00_u03b1_2802_, lean_object* v___y_2803_, lean_object* v___y_2804_, lean_object* v___y_2805_){
_start:
{
lean_object* v_res_2806_; 
v_res_2806_ = l_Lean_throwInterruptException___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__3(v_00_u03b1_2802_, v___y_2803_, v___y_2804_);
lean_dec(v___y_2804_);
lean_dec_ref(v___y_2803_);
return v_res_2806_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0(lean_object* v_00_u03b1_2807_, lean_object* v_ex_2808_, lean_object* v___y_2809_, lean_object* v___y_2810_){
_start:
{
lean_object* v___x_2812_; 
v___x_2812_ = l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0___redArg(v_ex_2808_, v___y_2809_, v___y_2810_);
return v___x_2812_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0___boxed(lean_object* v_00_u03b1_2813_, lean_object* v_ex_2814_, lean_object* v___y_2815_, lean_object* v___y_2816_, lean_object* v___y_2817_){
_start:
{
lean_object* v_res_2818_; 
v_res_2818_ = l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0(v_00_u03b1_2813_, v_ex_2814_, v___y_2815_, v___y_2816_);
lean_dec(v___y_2816_);
lean_dec_ref(v___y_2815_);
return v_res_2818_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__2(lean_object* v_00_u03b1_2819_, lean_object* v_msg_2820_, lean_object* v___y_2821_, lean_object* v___y_2822_){
_start:
{
lean_object* v___x_2824_; 
v___x_2824_ = l_Lean_throwError___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__2___redArg(v_msg_2820_, v___y_2821_, v___y_2822_);
return v___x_2824_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b1_2825_, lean_object* v_msg_2826_, lean_object* v___y_2827_, lean_object* v___y_2828_, lean_object* v___y_2829_){
_start:
{
lean_object* v_res_2830_; 
v_res_2830_ = l_Lean_throwError___at___00Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0_spec__2(v_00_u03b1_2825_, v_msg_2826_, v___y_2827_, v___y_2828_);
lean_dec(v___y_2828_);
lean_dec_ref(v___y_2827_);
return v_res_2830_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_2831_; lean_object* v___x_2832_; lean_object* v___x_2833_; 
v___x_2831_ = lean_unsigned_to_nat(32u);
v___x_2832_ = lean_mk_empty_array_with_capacity(v___x_2831_);
v___x_2833_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2833_, 0, v___x_2832_);
return v___x_2833_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg___closed__1(void){
_start:
{
size_t v___x_2834_; lean_object* v___x_2835_; lean_object* v___x_2836_; lean_object* v___x_2837_; lean_object* v___x_2838_; lean_object* v___x_2839_; 
v___x_2834_ = ((size_t)5ULL);
v___x_2835_ = lean_unsigned_to_nat(0u);
v___x_2836_ = lean_unsigned_to_nat(32u);
v___x_2837_ = lean_mk_empty_array_with_capacity(v___x_2836_);
v___x_2838_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg___closed__0);
v___x_2839_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2839_, 0, v___x_2838_);
lean_ctor_set(v___x_2839_, 1, v___x_2837_);
lean_ctor_set(v___x_2839_, 2, v___x_2835_);
lean_ctor_set(v___x_2839_, 3, v___x_2835_);
lean_ctor_set_usize(v___x_2839_, 4, v___x_2834_);
return v___x_2839_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg(lean_object* v___y_2840_){
_start:
{
lean_object* v___x_2842_; lean_object* v_traceState_2843_; lean_object* v_traces_2844_; lean_object* v___x_2845_; lean_object* v_traceState_2846_; lean_object* v_env_2847_; lean_object* v_nextMacroScope_2848_; lean_object* v_ngen_2849_; lean_object* v_auxDeclNGen_2850_; lean_object* v_cache_2851_; lean_object* v_recordedDeps_2852_; lean_object* v_messages_2853_; lean_object* v_infoState_2854_; lean_object* v_snapshotTasks_2855_; lean_object* v___x_2857_; uint8_t v_isShared_2858_; uint8_t v_isSharedCheck_2874_; 
v___x_2842_ = lean_st_ref_get(v___y_2840_);
v_traceState_2843_ = lean_ctor_get(v___x_2842_, 4);
lean_inc_ref(v_traceState_2843_);
lean_dec(v___x_2842_);
v_traces_2844_ = lean_ctor_get(v_traceState_2843_, 0);
lean_inc_ref(v_traces_2844_);
lean_dec_ref(v_traceState_2843_);
v___x_2845_ = lean_st_ref_take(v___y_2840_);
v_traceState_2846_ = lean_ctor_get(v___x_2845_, 4);
v_env_2847_ = lean_ctor_get(v___x_2845_, 0);
v_nextMacroScope_2848_ = lean_ctor_get(v___x_2845_, 1);
v_ngen_2849_ = lean_ctor_get(v___x_2845_, 2);
v_auxDeclNGen_2850_ = lean_ctor_get(v___x_2845_, 3);
v_cache_2851_ = lean_ctor_get(v___x_2845_, 5);
v_recordedDeps_2852_ = lean_ctor_get(v___x_2845_, 6);
v_messages_2853_ = lean_ctor_get(v___x_2845_, 7);
v_infoState_2854_ = lean_ctor_get(v___x_2845_, 8);
v_snapshotTasks_2855_ = lean_ctor_get(v___x_2845_, 9);
v_isSharedCheck_2874_ = !lean_is_exclusive(v___x_2845_);
if (v_isSharedCheck_2874_ == 0)
{
v___x_2857_ = v___x_2845_;
v_isShared_2858_ = v_isSharedCheck_2874_;
goto v_resetjp_2856_;
}
else
{
lean_inc(v_snapshotTasks_2855_);
lean_inc(v_infoState_2854_);
lean_inc(v_messages_2853_);
lean_inc(v_recordedDeps_2852_);
lean_inc(v_cache_2851_);
lean_inc(v_traceState_2846_);
lean_inc(v_auxDeclNGen_2850_);
lean_inc(v_ngen_2849_);
lean_inc(v_nextMacroScope_2848_);
lean_inc(v_env_2847_);
lean_dec(v___x_2845_);
v___x_2857_ = lean_box(0);
v_isShared_2858_ = v_isSharedCheck_2874_;
goto v_resetjp_2856_;
}
v_resetjp_2856_:
{
uint64_t v_tid_2859_; lean_object* v___x_2861_; uint8_t v_isShared_2862_; uint8_t v_isSharedCheck_2872_; 
v_tid_2859_ = lean_ctor_get_uint64(v_traceState_2846_, sizeof(void*)*1);
v_isSharedCheck_2872_ = !lean_is_exclusive(v_traceState_2846_);
if (v_isSharedCheck_2872_ == 0)
{
lean_object* v_unused_2873_; 
v_unused_2873_ = lean_ctor_get(v_traceState_2846_, 0);
lean_dec(v_unused_2873_);
v___x_2861_ = v_traceState_2846_;
v_isShared_2862_ = v_isSharedCheck_2872_;
goto v_resetjp_2860_;
}
else
{
lean_dec(v_traceState_2846_);
v___x_2861_ = lean_box(0);
v_isShared_2862_ = v_isSharedCheck_2872_;
goto v_resetjp_2860_;
}
v_resetjp_2860_:
{
lean_object* v___x_2863_; lean_object* v___x_2865_; 
v___x_2863_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg___closed__1);
if (v_isShared_2862_ == 0)
{
lean_ctor_set(v___x_2861_, 0, v___x_2863_);
v___x_2865_ = v___x_2861_;
goto v_reusejp_2864_;
}
else
{
lean_object* v_reuseFailAlloc_2871_; 
v_reuseFailAlloc_2871_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2871_, 0, v___x_2863_);
lean_ctor_set_uint64(v_reuseFailAlloc_2871_, sizeof(void*)*1, v_tid_2859_);
v___x_2865_ = v_reuseFailAlloc_2871_;
goto v_reusejp_2864_;
}
v_reusejp_2864_:
{
lean_object* v___x_2867_; 
if (v_isShared_2858_ == 0)
{
lean_ctor_set(v___x_2857_, 4, v___x_2865_);
v___x_2867_ = v___x_2857_;
goto v_reusejp_2866_;
}
else
{
lean_object* v_reuseFailAlloc_2870_; 
v_reuseFailAlloc_2870_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2870_, 0, v_env_2847_);
lean_ctor_set(v_reuseFailAlloc_2870_, 1, v_nextMacroScope_2848_);
lean_ctor_set(v_reuseFailAlloc_2870_, 2, v_ngen_2849_);
lean_ctor_set(v_reuseFailAlloc_2870_, 3, v_auxDeclNGen_2850_);
lean_ctor_set(v_reuseFailAlloc_2870_, 4, v___x_2865_);
lean_ctor_set(v_reuseFailAlloc_2870_, 5, v_cache_2851_);
lean_ctor_set(v_reuseFailAlloc_2870_, 6, v_recordedDeps_2852_);
lean_ctor_set(v_reuseFailAlloc_2870_, 7, v_messages_2853_);
lean_ctor_set(v_reuseFailAlloc_2870_, 8, v_infoState_2854_);
lean_ctor_set(v_reuseFailAlloc_2870_, 9, v_snapshotTasks_2855_);
v___x_2867_ = v_reuseFailAlloc_2870_;
goto v_reusejp_2866_;
}
v_reusejp_2866_:
{
lean_object* v___x_2868_; lean_object* v___x_2869_; 
v___x_2868_ = lean_st_ref_put(v___y_2840_, v___x_2867_);
v___x_2869_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2869_, 0, v_traces_2844_);
return v___x_2869_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg___boxed(lean_object* v___y_2875_, lean_object* v___y_2876_){
_start:
{
lean_object* v_res_2877_; 
v_res_2877_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg(v___y_2875_);
lean_dec(v___y_2875_);
return v_res_2877_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1(lean_object* v___y_2878_, lean_object* v___y_2879_){
_start:
{
lean_object* v___x_2881_; 
v___x_2881_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg(v___y_2879_);
return v___x_2881_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___boxed(lean_object* v___y_2882_, lean_object* v___y_2883_, lean_object* v___y_2884_){
_start:
{
lean_object* v_res_2885_; 
v_res_2885_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1(v___y_2882_, v___y_2883_);
lean_dec(v___y_2883_);
lean_dec_ref(v___y_2882_);
return v_res_2885_;
}
}
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__3___redArg(lean_object* v_category_2886_, lean_object* v_opts_2887_, lean_object* v_act_2888_, lean_object* v_decl_2889_, lean_object* v___y_2890_, lean_object* v___y_2891_){
_start:
{
lean_object* v___x_2893_; lean_object* v___x_2894_; 
lean_inc(v___y_2891_);
lean_inc_ref(v___y_2890_);
v___x_2893_ = lean_apply_2(v_act_2888_, v___y_2890_, v___y_2891_);
v___x_2894_ = l_Lean_profileitIOUnsafe___redArg(v_category_2886_, v_opts_2887_, v___x_2893_, v_decl_2889_);
return v___x_2894_;
}
}
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__3___redArg___boxed(lean_object* v_category_2895_, lean_object* v_opts_2896_, lean_object* v_act_2897_, lean_object* v_decl_2898_, lean_object* v___y_2899_, lean_object* v___y_2900_, lean_object* v___y_2901_){
_start:
{
lean_object* v_res_2902_; 
v_res_2902_ = l_Lean_profileitM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__3___redArg(v_category_2895_, v_opts_2896_, v_act_2897_, v_decl_2898_, v___y_2899_, v___y_2900_);
lean_dec(v___y_2900_);
lean_dec_ref(v___y_2899_);
lean_dec_ref(v_opts_2896_);
lean_dec_ref(v_category_2895_);
return v_res_2902_;
}
}
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__3(lean_object* v_00_u03b1_2903_, lean_object* v_category_2904_, lean_object* v_opts_2905_, lean_object* v_act_2906_, lean_object* v_decl_2907_, lean_object* v___y_2908_, lean_object* v___y_2909_){
_start:
{
lean_object* v___x_2911_; 
v___x_2911_ = l_Lean_profileitM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__3___redArg(v_category_2904_, v_opts_2905_, v_act_2906_, v_decl_2907_, v___y_2908_, v___y_2909_);
return v___x_2911_;
}
}
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__3___boxed(lean_object* v_00_u03b1_2912_, lean_object* v_category_2913_, lean_object* v_opts_2914_, lean_object* v_act_2915_, lean_object* v_decl_2916_, lean_object* v___y_2917_, lean_object* v___y_2918_, lean_object* v___y_2919_){
_start:
{
lean_object* v_res_2920_; 
v_res_2920_ = l_Lean_profileitM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__3(v_00_u03b1_2912_, v_category_2913_, v_opts_2914_, v_act_2915_, v_decl_2916_, v___y_2917_, v___y_2918_);
lean_dec(v___y_2918_);
lean_dec_ref(v___y_2917_);
lean_dec_ref(v_opts_2914_);
lean_dec_ref(v_category_2913_);
return v_res_2920_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__0(lean_object* v_a_2921_, lean_object* v_a_2922_){
_start:
{
if (lean_obj_tag(v_a_2921_) == 0)
{
lean_object* v___x_2923_; 
v___x_2923_ = l_List_reverse___redArg(v_a_2922_);
return v___x_2923_;
}
else
{
lean_object* v_head_2924_; lean_object* v_tail_2925_; lean_object* v___x_2927_; uint8_t v_isShared_2928_; uint8_t v_isSharedCheck_2934_; 
v_head_2924_ = lean_ctor_get(v_a_2921_, 0);
v_tail_2925_ = lean_ctor_get(v_a_2921_, 1);
v_isSharedCheck_2934_ = !lean_is_exclusive(v_a_2921_);
if (v_isSharedCheck_2934_ == 0)
{
v___x_2927_ = v_a_2921_;
v_isShared_2928_ = v_isSharedCheck_2934_;
goto v_resetjp_2926_;
}
else
{
lean_inc(v_tail_2925_);
lean_inc(v_head_2924_);
lean_dec(v_a_2921_);
v___x_2927_ = lean_box(0);
v_isShared_2928_ = v_isSharedCheck_2934_;
goto v_resetjp_2926_;
}
v_resetjp_2926_:
{
lean_object* v___x_2929_; lean_object* v___x_2931_; 
v___x_2929_ = l_Lean_MessageData_ofName(v_head_2924_);
if (v_isShared_2928_ == 0)
{
lean_ctor_set(v___x_2927_, 1, v_a_2922_);
lean_ctor_set(v___x_2927_, 0, v___x_2929_);
v___x_2931_ = v___x_2927_;
goto v_reusejp_2930_;
}
else
{
lean_object* v_reuseFailAlloc_2933_; 
v_reuseFailAlloc_2933_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2933_, 0, v___x_2929_);
lean_ctor_set(v_reuseFailAlloc_2933_, 1, v_a_2922_);
v___x_2931_ = v_reuseFailAlloc_2933_;
goto v_reusejp_2930_;
}
v_reusejp_2930_:
{
v_a_2921_ = v_tail_2925_;
v_a_2922_ = v___x_2931_;
goto _start;
}
}
}
}
}
static lean_object* _init_l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__0___closed__1(void){
_start:
{
lean_object* v___x_2936_; lean_object* v___x_2937_; 
v___x_2936_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__0___closed__0));
v___x_2937_ = l_Lean_stringToMessageData(v___x_2936_);
return v___x_2937_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__0(lean_object* v_decl_2938_, lean_object* v_x_2939_, lean_object* v___y_2940_, lean_object* v___y_2941_){
_start:
{
lean_object* v___x_2943_; lean_object* v___x_2944_; lean_object* v___x_2945_; lean_object* v___x_2946_; lean_object* v___x_2947_; lean_object* v___x_2948_; lean_object* v___x_2949_; 
v___x_2943_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__0___closed__1, &l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__0___closed__1_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__0___closed__1);
v___x_2944_ = l_Lean_Declaration_getTopLevelNames(v_decl_2938_);
v___x_2945_ = lean_box(0);
v___x_2946_ = l_List_mapTR_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__0(v___x_2944_, v___x_2945_);
v___x_2947_ = l_Lean_MessageData_ofList(v___x_2946_);
v___x_2948_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2948_, 0, v___x_2943_);
lean_ctor_set(v___x_2948_, 1, v___x_2947_);
v___x_2949_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2949_, 0, v___x_2948_);
return v___x_2949_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__0___boxed(lean_object* v_decl_2950_, lean_object* v_x_2951_, lean_object* v___y_2952_, lean_object* v___y_2953_, lean_object* v___y_2954_){
_start:
{
lean_object* v_res_2955_; 
v_res_2955_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__0(v_decl_2950_, v_x_2951_, v___y_2952_, v___y_2953_);
lean_dec(v___y_2953_);
lean_dec_ref(v___y_2952_);
lean_dec_ref(v_x_2951_);
return v_res_2955_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__2_spec__4(size_t v_sz_2956_, size_t v_i_2957_, lean_object* v_bs_2958_){
_start:
{
uint8_t v___x_2959_; 
v___x_2959_ = lean_usize_dec_lt(v_i_2957_, v_sz_2956_);
if (v___x_2959_ == 0)
{
return v_bs_2958_;
}
else
{
lean_object* v_v_2960_; lean_object* v_msg_2961_; lean_object* v___x_2962_; lean_object* v_bs_x27_2963_; size_t v___x_2964_; size_t v___x_2965_; lean_object* v___x_2966_; 
v_v_2960_ = lean_array_uget_borrowed(v_bs_2958_, v_i_2957_);
v_msg_2961_ = lean_ctor_get(v_v_2960_, 1);
lean_inc_ref(v_msg_2961_);
v___x_2962_ = lean_unsigned_to_nat(0u);
v_bs_x27_2963_ = lean_array_uset(v_bs_2958_, v_i_2957_, v___x_2962_);
v___x_2964_ = ((size_t)1ULL);
v___x_2965_ = lean_usize_add(v_i_2957_, v___x_2964_);
v___x_2966_ = lean_array_uset(v_bs_x27_2963_, v_i_2957_, v_msg_2961_);
v_i_2957_ = v___x_2965_;
v_bs_2958_ = v___x_2966_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__2_spec__4___boxed(lean_object* v_sz_2968_, lean_object* v_i_2969_, lean_object* v_bs_2970_){
_start:
{
size_t v_sz_boxed_2971_; size_t v_i_boxed_2972_; lean_object* v_res_2973_; 
v_sz_boxed_2971_ = lean_unbox_usize(v_sz_2968_);
lean_dec(v_sz_2968_);
v_i_boxed_2972_ = lean_unbox_usize(v_i_2969_);
lean_dec(v_i_2969_);
v_res_2973_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__2_spec__4(v_sz_boxed_2971_, v_i_boxed_2972_, v_bs_2970_);
return v_res_2973_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__2(lean_object* v_oldTraces_2974_, lean_object* v_data_2975_, lean_object* v_ref_2976_, lean_object* v_msg_2977_, lean_object* v___y_2978_, lean_object* v___y_2979_){
_start:
{
lean_object* v_toCold_2981_; lean_object* v_currRecDepth_2982_; lean_object* v_ref_2983_; uint16_t v_optionFlags_2984_; uint8_t v_suppressElabErrors_2985_; uint8_t v_checkDeprecated_2986_; uint8_t v_isRecordingDeps_2987_; lean_object* v_ref_2988_; lean_object* v___x_2989_; lean_object* v___x_2990_; lean_object* v_traceState_2991_; lean_object* v_traces_2992_; lean_object* v___x_2993_; size_t v_sz_2994_; size_t v___x_2995_; lean_object* v___x_2996_; lean_object* v_msg_2997_; lean_object* v___x_2998_; lean_object* v_a_2999_; lean_object* v___x_3001_; uint8_t v_isShared_3002_; uint8_t v_isSharedCheck_3037_; 
v_toCold_2981_ = lean_ctor_get(v___y_2978_, 0);
v_currRecDepth_2982_ = lean_ctor_get(v___y_2978_, 1);
v_ref_2983_ = lean_ctor_get(v___y_2978_, 2);
v_optionFlags_2984_ = lean_ctor_get_uint16(v___y_2978_, sizeof(void*)*3);
v_suppressElabErrors_2985_ = lean_ctor_get_uint8(v___y_2978_, sizeof(void*)*3 + 2);
v_checkDeprecated_2986_ = lean_ctor_get_uint8(v___y_2978_, sizeof(void*)*3 + 3);
v_isRecordingDeps_2987_ = lean_ctor_get_uint8(v___y_2978_, sizeof(void*)*3 + 4);
v_ref_2988_ = l_Lean_replaceRef(v_ref_2976_, v_ref_2983_);
lean_inc(v_currRecDepth_2982_);
lean_inc_ref(v_toCold_2981_);
v___x_2989_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_2989_, 0, v_toCold_2981_);
lean_ctor_set(v___x_2989_, 1, v_currRecDepth_2982_);
lean_ctor_set(v___x_2989_, 2, v_ref_2988_);
lean_ctor_set_uint16(v___x_2989_, sizeof(void*)*3, v_optionFlags_2984_);
lean_ctor_set_uint8(v___x_2989_, sizeof(void*)*3 + 2, v_suppressElabErrors_2985_);
lean_ctor_set_uint8(v___x_2989_, sizeof(void*)*3 + 3, v_checkDeprecated_2986_);
lean_ctor_set_uint8(v___x_2989_, sizeof(void*)*3 + 4, v_isRecordingDeps_2987_);
v___x_2990_ = lean_st_ref_get(v___y_2979_);
v_traceState_2991_ = lean_ctor_get(v___x_2990_, 4);
lean_inc_ref(v_traceState_2991_);
lean_dec(v___x_2990_);
v_traces_2992_ = lean_ctor_get(v_traceState_2991_, 0);
lean_inc_ref(v_traces_2992_);
lean_dec_ref(v_traceState_2991_);
v___x_2993_ = l_Lean_PersistentArray_toArray___redArg(v_traces_2992_);
lean_dec_ref(v_traces_2992_);
v_sz_2994_ = lean_array_size(v___x_2993_);
v___x_2995_ = ((size_t)0ULL);
v___x_2996_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__2_spec__4(v_sz_2994_, v___x_2995_, v___x_2993_);
v_msg_2997_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v_msg_2997_, 0, v_data_2975_);
lean_ctor_set(v_msg_2997_, 1, v_msg_2977_);
lean_ctor_set(v_msg_2997_, 2, v___x_2996_);
v___x_2998_ = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11_spec__14(v_msg_2997_, v___x_2989_, v___y_2979_);
lean_dec_ref_known(v___x_2989_, 3);
v_a_2999_ = lean_ctor_get(v___x_2998_, 0);
v_isSharedCheck_3037_ = !lean_is_exclusive(v___x_2998_);
if (v_isSharedCheck_3037_ == 0)
{
v___x_3001_ = v___x_2998_;
v_isShared_3002_ = v_isSharedCheck_3037_;
goto v_resetjp_3000_;
}
else
{
lean_inc(v_a_2999_);
lean_dec(v___x_2998_);
v___x_3001_ = lean_box(0);
v_isShared_3002_ = v_isSharedCheck_3037_;
goto v_resetjp_3000_;
}
v_resetjp_3000_:
{
lean_object* v___x_3003_; lean_object* v_traceState_3004_; lean_object* v_env_3005_; lean_object* v_nextMacroScope_3006_; lean_object* v_ngen_3007_; lean_object* v_auxDeclNGen_3008_; lean_object* v_cache_3009_; lean_object* v_recordedDeps_3010_; lean_object* v_messages_3011_; lean_object* v_infoState_3012_; lean_object* v_snapshotTasks_3013_; lean_object* v___x_3015_; uint8_t v_isShared_3016_; uint8_t v_isSharedCheck_3036_; 
v___x_3003_ = lean_st_ref_take(v___y_2979_);
v_traceState_3004_ = lean_ctor_get(v___x_3003_, 4);
v_env_3005_ = lean_ctor_get(v___x_3003_, 0);
v_nextMacroScope_3006_ = lean_ctor_get(v___x_3003_, 1);
v_ngen_3007_ = lean_ctor_get(v___x_3003_, 2);
v_auxDeclNGen_3008_ = lean_ctor_get(v___x_3003_, 3);
v_cache_3009_ = lean_ctor_get(v___x_3003_, 5);
v_recordedDeps_3010_ = lean_ctor_get(v___x_3003_, 6);
v_messages_3011_ = lean_ctor_get(v___x_3003_, 7);
v_infoState_3012_ = lean_ctor_get(v___x_3003_, 8);
v_snapshotTasks_3013_ = lean_ctor_get(v___x_3003_, 9);
v_isSharedCheck_3036_ = !lean_is_exclusive(v___x_3003_);
if (v_isSharedCheck_3036_ == 0)
{
v___x_3015_ = v___x_3003_;
v_isShared_3016_ = v_isSharedCheck_3036_;
goto v_resetjp_3014_;
}
else
{
lean_inc(v_snapshotTasks_3013_);
lean_inc(v_infoState_3012_);
lean_inc(v_messages_3011_);
lean_inc(v_recordedDeps_3010_);
lean_inc(v_cache_3009_);
lean_inc(v_traceState_3004_);
lean_inc(v_auxDeclNGen_3008_);
lean_inc(v_ngen_3007_);
lean_inc(v_nextMacroScope_3006_);
lean_inc(v_env_3005_);
lean_dec(v___x_3003_);
v___x_3015_ = lean_box(0);
v_isShared_3016_ = v_isSharedCheck_3036_;
goto v_resetjp_3014_;
}
v_resetjp_3014_:
{
uint64_t v_tid_3017_; lean_object* v___x_3019_; uint8_t v_isShared_3020_; uint8_t v_isSharedCheck_3034_; 
v_tid_3017_ = lean_ctor_get_uint64(v_traceState_3004_, sizeof(void*)*1);
v_isSharedCheck_3034_ = !lean_is_exclusive(v_traceState_3004_);
if (v_isSharedCheck_3034_ == 0)
{
lean_object* v_unused_3035_; 
v_unused_3035_ = lean_ctor_get(v_traceState_3004_, 0);
lean_dec(v_unused_3035_);
v___x_3019_ = v_traceState_3004_;
v_isShared_3020_ = v_isSharedCheck_3034_;
goto v_resetjp_3018_;
}
else
{
lean_dec(v_traceState_3004_);
v___x_3019_ = lean_box(0);
v_isShared_3020_ = v_isSharedCheck_3034_;
goto v_resetjp_3018_;
}
v_resetjp_3018_:
{
lean_object* v___x_3021_; lean_object* v___x_3022_; lean_object* v___x_3023_; lean_object* v___x_3025_; 
v___x_3021_ = lean_box(0);
v___x_3022_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3022_, 0, v_ref_2976_);
lean_ctor_set(v___x_3022_, 1, v_a_2999_);
v___x_3023_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_2974_, v___x_3022_);
if (v_isShared_3020_ == 0)
{
lean_ctor_set(v___x_3019_, 0, v___x_3023_);
v___x_3025_ = v___x_3019_;
goto v_reusejp_3024_;
}
else
{
lean_object* v_reuseFailAlloc_3033_; 
v_reuseFailAlloc_3033_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_3033_, 0, v___x_3023_);
lean_ctor_set_uint64(v_reuseFailAlloc_3033_, sizeof(void*)*1, v_tid_3017_);
v___x_3025_ = v_reuseFailAlloc_3033_;
goto v_reusejp_3024_;
}
v_reusejp_3024_:
{
lean_object* v___x_3027_; 
if (v_isShared_3016_ == 0)
{
lean_ctor_set(v___x_3015_, 4, v___x_3025_);
v___x_3027_ = v___x_3015_;
goto v_reusejp_3026_;
}
else
{
lean_object* v_reuseFailAlloc_3032_; 
v_reuseFailAlloc_3032_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3032_, 0, v_env_3005_);
lean_ctor_set(v_reuseFailAlloc_3032_, 1, v_nextMacroScope_3006_);
lean_ctor_set(v_reuseFailAlloc_3032_, 2, v_ngen_3007_);
lean_ctor_set(v_reuseFailAlloc_3032_, 3, v_auxDeclNGen_3008_);
lean_ctor_set(v_reuseFailAlloc_3032_, 4, v___x_3025_);
lean_ctor_set(v_reuseFailAlloc_3032_, 5, v_cache_3009_);
lean_ctor_set(v_reuseFailAlloc_3032_, 6, v_recordedDeps_3010_);
lean_ctor_set(v_reuseFailAlloc_3032_, 7, v_messages_3011_);
lean_ctor_set(v_reuseFailAlloc_3032_, 8, v_infoState_3012_);
lean_ctor_set(v_reuseFailAlloc_3032_, 9, v_snapshotTasks_3013_);
v___x_3027_ = v_reuseFailAlloc_3032_;
goto v_reusejp_3026_;
}
v_reusejp_3026_:
{
lean_object* v___x_3028_; lean_object* v___x_3030_; 
v___x_3028_ = lean_st_ref_put(v___y_2979_, v___x_3027_);
if (v_isShared_3002_ == 0)
{
lean_ctor_set(v___x_3001_, 0, v___x_3021_);
v___x_3030_ = v___x_3001_;
goto v_reusejp_3029_;
}
else
{
lean_object* v_reuseFailAlloc_3031_; 
v_reuseFailAlloc_3031_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3031_, 0, v___x_3021_);
v___x_3030_ = v_reuseFailAlloc_3031_;
goto v_reusejp_3029_;
}
v_reusejp_3029_:
{
return v___x_3030_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__2___boxed(lean_object* v_oldTraces_3038_, lean_object* v_data_3039_, lean_object* v_ref_3040_, lean_object* v_msg_3041_, lean_object* v___y_3042_, lean_object* v___y_3043_, lean_object* v___y_3044_){
_start:
{
lean_object* v_res_3045_; 
v_res_3045_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__2(v_oldTraces_3038_, v_data_3039_, v_ref_3040_, v_msg_3041_, v___y_3042_, v___y_3043_);
lean_dec(v___y_3043_);
lean_dec_ref(v___y_3042_);
return v_res_3045_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__3___redArg(lean_object* v_x_3046_){
_start:
{
if (lean_obj_tag(v_x_3046_) == 0)
{
lean_object* v_a_3048_; lean_object* v___x_3050_; uint8_t v_isShared_3051_; uint8_t v_isSharedCheck_3055_; 
v_a_3048_ = lean_ctor_get(v_x_3046_, 0);
v_isSharedCheck_3055_ = !lean_is_exclusive(v_x_3046_);
if (v_isSharedCheck_3055_ == 0)
{
v___x_3050_ = v_x_3046_;
v_isShared_3051_ = v_isSharedCheck_3055_;
goto v_resetjp_3049_;
}
else
{
lean_inc(v_a_3048_);
lean_dec(v_x_3046_);
v___x_3050_ = lean_box(0);
v_isShared_3051_ = v_isSharedCheck_3055_;
goto v_resetjp_3049_;
}
v_resetjp_3049_:
{
lean_object* v___x_3053_; 
if (v_isShared_3051_ == 0)
{
lean_ctor_set_tag(v___x_3050_, 1);
v___x_3053_ = v___x_3050_;
goto v_reusejp_3052_;
}
else
{
lean_object* v_reuseFailAlloc_3054_; 
v_reuseFailAlloc_3054_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3054_, 0, v_a_3048_);
v___x_3053_ = v_reuseFailAlloc_3054_;
goto v_reusejp_3052_;
}
v_reusejp_3052_:
{
return v___x_3053_;
}
}
}
else
{
lean_object* v_a_3056_; lean_object* v___x_3058_; uint8_t v_isShared_3059_; uint8_t v_isSharedCheck_3063_; 
v_a_3056_ = lean_ctor_get(v_x_3046_, 0);
v_isSharedCheck_3063_ = !lean_is_exclusive(v_x_3046_);
if (v_isSharedCheck_3063_ == 0)
{
v___x_3058_ = v_x_3046_;
v_isShared_3059_ = v_isSharedCheck_3063_;
goto v_resetjp_3057_;
}
else
{
lean_inc(v_a_3056_);
lean_dec(v_x_3046_);
v___x_3058_ = lean_box(0);
v_isShared_3059_ = v_isSharedCheck_3063_;
goto v_resetjp_3057_;
}
v_resetjp_3057_:
{
lean_object* v___x_3061_; 
if (v_isShared_3059_ == 0)
{
lean_ctor_set_tag(v___x_3058_, 0);
v___x_3061_ = v___x_3058_;
goto v_reusejp_3060_;
}
else
{
lean_object* v_reuseFailAlloc_3062_; 
v_reuseFailAlloc_3062_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3062_, 0, v_a_3056_);
v___x_3061_ = v_reuseFailAlloc_3062_;
goto v_reusejp_3060_;
}
v_reusejp_3060_:
{
return v___x_3061_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__3___redArg___boxed(lean_object* v_x_3064_, lean_object* v___y_3065_){
_start:
{
lean_object* v_res_3066_; 
v_res_3066_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__3___redArg(v_x_3064_);
return v_res_3066_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__4(lean_object* v_e_3067_){
_start:
{
if (lean_obj_tag(v_e_3067_) == 0)
{
uint8_t v___x_3068_; 
v___x_3068_ = 2;
return v___x_3068_;
}
else
{
uint8_t v___x_3069_; 
v___x_3069_ = 0;
return v___x_3069_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__4___boxed(lean_object* v_e_3070_){
_start:
{
uint8_t v_res_3071_; lean_object* v_r_3072_; 
v_res_3071_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__4(v_e_3070_);
lean_dec_ref(v_e_3070_);
v_r_3072_ = lean_box(v_res_3071_);
return v_r_3072_;
}
}
static double _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__0(void){
_start:
{
lean_object* v___x_3073_; double v___x_3074_; 
v___x_3073_ = lean_unsigned_to_nat(0u);
v___x_3074_ = lean_float_of_nat(v___x_3073_);
return v___x_3074_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__2(void){
_start:
{
lean_object* v___x_3076_; lean_object* v___x_3077_; 
v___x_3076_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__1));
v___x_3077_ = l_Lean_stringToMessageData(v___x_3076_);
return v___x_3077_;
}
}
static double _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__3(void){
_start:
{
lean_object* v___x_3078_; double v___x_3079_; 
v___x_3078_ = lean_unsigned_to_nat(1000u);
v___x_3079_ = lean_float_of_nat(v___x_3078_);
return v___x_3079_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2(lean_object* v_cls_3080_, uint8_t v_collapsed_3081_, lean_object* v_tag_3082_, lean_object* v_opts_3083_, uint8_t v_clsEnabled_3084_, lean_object* v_oldTraces_3085_, lean_object* v_msg_3086_, lean_object* v_resStartStop_3087_, lean_object* v___y_3088_, lean_object* v___y_3089_){
_start:
{
lean_object* v_fst_3091_; lean_object* v_snd_3092_; lean_object* v___y_3094_; lean_object* v___y_3095_; lean_object* v_data_3096_; lean_object* v_fst_3099_; lean_object* v_snd_3100_; lean_object* v___x_3101_; uint8_t v___x_3102_; lean_object* v___y_3104_; lean_object* v_a_3105_; uint8_t v___y_3120_; double v___y_3152_; 
v_fst_3091_ = lean_ctor_get(v_resStartStop_3087_, 0);
lean_inc(v_fst_3091_);
v_snd_3092_ = lean_ctor_get(v_resStartStop_3087_, 1);
lean_inc(v_snd_3092_);
lean_dec_ref(v_resStartStop_3087_);
v_fst_3099_ = lean_ctor_get(v_snd_3092_, 0);
lean_inc(v_fst_3099_);
v_snd_3100_ = lean_ctor_get(v_snd_3092_, 1);
lean_inc(v_snd_3100_);
lean_dec(v_snd_3092_);
v___x_3101_ = l_Lean_trace_profiler;
v___x_3102_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v_opts_3083_, v___x_3101_);
if (v___x_3102_ == 0)
{
v___y_3120_ = v___x_3102_;
goto v___jp_3119_;
}
else
{
lean_object* v___x_3157_; uint8_t v___x_3158_; 
v___x_3157_ = l_Lean_trace_profiler_useHeartbeats;
v___x_3158_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v_opts_3083_, v___x_3157_);
if (v___x_3158_ == 0)
{
lean_object* v___x_3159_; lean_object* v___x_3160_; double v___x_3161_; double v___x_3162_; double v___x_3163_; 
v___x_3159_ = l_Lean_trace_profiler_threshold;
v___x_3160_ = l_Lean_Option_get___at___00__private_Lean_AddDecl_0__Lean_kernelMaxRecDepth_spec__0(v_opts_3083_, v___x_3159_);
v___x_3161_ = lean_float_of_nat(v___x_3160_);
lean_dec(v___x_3160_);
v___x_3162_ = lean_float_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__3, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__3_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__3);
v___x_3163_ = lean_float_div(v___x_3161_, v___x_3162_);
v___y_3152_ = v___x_3163_;
goto v___jp_3151_;
}
else
{
lean_object* v___x_3164_; lean_object* v___x_3165_; double v___x_3166_; 
v___x_3164_ = l_Lean_trace_profiler_threshold;
v___x_3165_ = l_Lean_Option_get___at___00__private_Lean_AddDecl_0__Lean_kernelMaxRecDepth_spec__0(v_opts_3083_, v___x_3164_);
v___x_3166_ = lean_float_of_nat(v___x_3165_);
lean_dec(v___x_3165_);
v___y_3152_ = v___x_3166_;
goto v___jp_3151_;
}
}
v___jp_3093_:
{
lean_object* v___x_3097_; 
lean_inc(v___y_3095_);
v___x_3097_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__2(v_oldTraces_3085_, v_data_3096_, v___y_3095_, v___y_3094_, v___y_3088_, v___y_3089_);
if (lean_obj_tag(v___x_3097_) == 0)
{
lean_object* v___x_3098_; 
lean_dec_ref_known(v___x_3097_, 1);
v___x_3098_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__3___redArg(v_fst_3091_);
return v___x_3098_;
}
else
{
lean_dec(v_fst_3091_);
return v___x_3097_;
}
}
v___jp_3103_:
{
uint8_t v_result_3106_; lean_object* v___x_3107_; lean_object* v___x_3108_; double v___x_3109_; lean_object* v_data_3110_; 
v_result_3106_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__4(v_fst_3091_);
v___x_3107_ = lean_box(v_result_3106_);
v___x_3108_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3108_, 0, v___x_3107_);
v___x_3109_ = lean_float_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__0, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__0);
lean_inc_ref(v_tag_3082_);
lean_inc_ref(v___x_3108_);
lean_inc(v_cls_3080_);
v_data_3110_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_3110_, 0, v_cls_3080_);
lean_ctor_set(v_data_3110_, 1, v___x_3108_);
lean_ctor_set(v_data_3110_, 2, v_tag_3082_);
lean_ctor_set_float(v_data_3110_, sizeof(void*)*3, v___x_3109_);
lean_ctor_set_float(v_data_3110_, sizeof(void*)*3 + 8, v___x_3109_);
lean_ctor_set_uint8(v_data_3110_, sizeof(void*)*3 + 16, v_collapsed_3081_);
if (v___x_3102_ == 0)
{
lean_dec_ref_known(v___x_3108_, 1);
lean_dec(v_snd_3100_);
lean_dec(v_fst_3099_);
lean_dec_ref(v_tag_3082_);
lean_dec(v_cls_3080_);
v___y_3094_ = v_a_3105_;
v___y_3095_ = v___y_3104_;
v_data_3096_ = v_data_3110_;
goto v___jp_3093_;
}
else
{
lean_object* v_data_3111_; double v___x_3112_; double v___x_3113_; 
lean_dec_ref_known(v_data_3110_, 3);
v_data_3111_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_3111_, 0, v_cls_3080_);
lean_ctor_set(v_data_3111_, 1, v___x_3108_);
lean_ctor_set(v_data_3111_, 2, v_tag_3082_);
v___x_3112_ = lean_unbox_float(v_fst_3099_);
lean_dec(v_fst_3099_);
lean_ctor_set_float(v_data_3111_, sizeof(void*)*3, v___x_3112_);
v___x_3113_ = lean_unbox_float(v_snd_3100_);
lean_dec(v_snd_3100_);
lean_ctor_set_float(v_data_3111_, sizeof(void*)*3 + 8, v___x_3113_);
lean_ctor_set_uint8(v_data_3111_, sizeof(void*)*3 + 16, v_collapsed_3081_);
v___y_3094_ = v_a_3105_;
v___y_3095_ = v___y_3104_;
v_data_3096_ = v_data_3111_;
goto v___jp_3093_;
}
}
v___jp_3114_:
{
lean_object* v_ref_3115_; lean_object* v___x_3116_; 
v_ref_3115_ = lean_ctor_get(v___y_3088_, 2);
lean_inc(v___y_3089_);
lean_inc_ref(v___y_3088_);
lean_inc(v_fst_3091_);
v___x_3116_ = lean_apply_4(v_msg_3086_, v_fst_3091_, v___y_3088_, v___y_3089_, lean_box(0));
if (lean_obj_tag(v___x_3116_) == 0)
{
lean_object* v_a_3117_; 
v_a_3117_ = lean_ctor_get(v___x_3116_, 0);
lean_inc(v_a_3117_);
lean_dec_ref_known(v___x_3116_, 1);
v___y_3104_ = v_ref_3115_;
v_a_3105_ = v_a_3117_;
goto v___jp_3103_;
}
else
{
lean_object* v___x_3118_; 
lean_dec_ref_known(v___x_3116_, 1);
v___x_3118_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__2, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__2_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__2);
v___y_3104_ = v_ref_3115_;
v_a_3105_ = v___x_3118_;
goto v___jp_3103_;
}
}
v___jp_3119_:
{
if (v_clsEnabled_3084_ == 0)
{
if (v___y_3120_ == 0)
{
lean_object* v___x_3121_; lean_object* v_traceState_3122_; lean_object* v_env_3123_; lean_object* v_nextMacroScope_3124_; lean_object* v_ngen_3125_; lean_object* v_auxDeclNGen_3126_; lean_object* v_cache_3127_; lean_object* v_recordedDeps_3128_; lean_object* v_messages_3129_; lean_object* v_infoState_3130_; lean_object* v_snapshotTasks_3131_; lean_object* v___x_3133_; uint8_t v_isShared_3134_; uint8_t v_isSharedCheck_3150_; 
lean_dec(v_snd_3100_);
lean_dec(v_fst_3099_);
lean_dec_ref(v_msg_3086_);
lean_dec_ref(v_tag_3082_);
lean_dec(v_cls_3080_);
v___x_3121_ = lean_st_ref_take(v___y_3089_);
v_traceState_3122_ = lean_ctor_get(v___x_3121_, 4);
v_env_3123_ = lean_ctor_get(v___x_3121_, 0);
v_nextMacroScope_3124_ = lean_ctor_get(v___x_3121_, 1);
v_ngen_3125_ = lean_ctor_get(v___x_3121_, 2);
v_auxDeclNGen_3126_ = lean_ctor_get(v___x_3121_, 3);
v_cache_3127_ = lean_ctor_get(v___x_3121_, 5);
v_recordedDeps_3128_ = lean_ctor_get(v___x_3121_, 6);
v_messages_3129_ = lean_ctor_get(v___x_3121_, 7);
v_infoState_3130_ = lean_ctor_get(v___x_3121_, 8);
v_snapshotTasks_3131_ = lean_ctor_get(v___x_3121_, 9);
v_isSharedCheck_3150_ = !lean_is_exclusive(v___x_3121_);
if (v_isSharedCheck_3150_ == 0)
{
v___x_3133_ = v___x_3121_;
v_isShared_3134_ = v_isSharedCheck_3150_;
goto v_resetjp_3132_;
}
else
{
lean_inc(v_snapshotTasks_3131_);
lean_inc(v_infoState_3130_);
lean_inc(v_messages_3129_);
lean_inc(v_recordedDeps_3128_);
lean_inc(v_cache_3127_);
lean_inc(v_traceState_3122_);
lean_inc(v_auxDeclNGen_3126_);
lean_inc(v_ngen_3125_);
lean_inc(v_nextMacroScope_3124_);
lean_inc(v_env_3123_);
lean_dec(v___x_3121_);
v___x_3133_ = lean_box(0);
v_isShared_3134_ = v_isSharedCheck_3150_;
goto v_resetjp_3132_;
}
v_resetjp_3132_:
{
uint64_t v_tid_3135_; lean_object* v_traces_3136_; lean_object* v___x_3138_; uint8_t v_isShared_3139_; uint8_t v_isSharedCheck_3149_; 
v_tid_3135_ = lean_ctor_get_uint64(v_traceState_3122_, sizeof(void*)*1);
v_traces_3136_ = lean_ctor_get(v_traceState_3122_, 0);
v_isSharedCheck_3149_ = !lean_is_exclusive(v_traceState_3122_);
if (v_isSharedCheck_3149_ == 0)
{
v___x_3138_ = v_traceState_3122_;
v_isShared_3139_ = v_isSharedCheck_3149_;
goto v_resetjp_3137_;
}
else
{
lean_inc(v_traces_3136_);
lean_dec(v_traceState_3122_);
v___x_3138_ = lean_box(0);
v_isShared_3139_ = v_isSharedCheck_3149_;
goto v_resetjp_3137_;
}
v_resetjp_3137_:
{
lean_object* v___x_3140_; lean_object* v___x_3142_; 
v___x_3140_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_3085_, v_traces_3136_);
lean_dec_ref(v_traces_3136_);
if (v_isShared_3139_ == 0)
{
lean_ctor_set(v___x_3138_, 0, v___x_3140_);
v___x_3142_ = v___x_3138_;
goto v_reusejp_3141_;
}
else
{
lean_object* v_reuseFailAlloc_3148_; 
v_reuseFailAlloc_3148_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_3148_, 0, v___x_3140_);
lean_ctor_set_uint64(v_reuseFailAlloc_3148_, sizeof(void*)*1, v_tid_3135_);
v___x_3142_ = v_reuseFailAlloc_3148_;
goto v_reusejp_3141_;
}
v_reusejp_3141_:
{
lean_object* v___x_3144_; 
if (v_isShared_3134_ == 0)
{
lean_ctor_set(v___x_3133_, 4, v___x_3142_);
v___x_3144_ = v___x_3133_;
goto v_reusejp_3143_;
}
else
{
lean_object* v_reuseFailAlloc_3147_; 
v_reuseFailAlloc_3147_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3147_, 0, v_env_3123_);
lean_ctor_set(v_reuseFailAlloc_3147_, 1, v_nextMacroScope_3124_);
lean_ctor_set(v_reuseFailAlloc_3147_, 2, v_ngen_3125_);
lean_ctor_set(v_reuseFailAlloc_3147_, 3, v_auxDeclNGen_3126_);
lean_ctor_set(v_reuseFailAlloc_3147_, 4, v___x_3142_);
lean_ctor_set(v_reuseFailAlloc_3147_, 5, v_cache_3127_);
lean_ctor_set(v_reuseFailAlloc_3147_, 6, v_recordedDeps_3128_);
lean_ctor_set(v_reuseFailAlloc_3147_, 7, v_messages_3129_);
lean_ctor_set(v_reuseFailAlloc_3147_, 8, v_infoState_3130_);
lean_ctor_set(v_reuseFailAlloc_3147_, 9, v_snapshotTasks_3131_);
v___x_3144_ = v_reuseFailAlloc_3147_;
goto v_reusejp_3143_;
}
v_reusejp_3143_:
{
lean_object* v___x_3145_; lean_object* v___x_3146_; 
v___x_3145_ = lean_st_ref_put(v___y_3089_, v___x_3144_);
v___x_3146_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__3___redArg(v_fst_3091_);
return v___x_3146_;
}
}
}
}
}
else
{
goto v___jp_3114_;
}
}
else
{
goto v___jp_3114_;
}
}
v___jp_3151_:
{
double v___x_3153_; double v___x_3154_; double v___x_3155_; uint8_t v___x_3156_; 
v___x_3153_ = lean_unbox_float(v_snd_3100_);
v___x_3154_ = lean_unbox_float(v_fst_3099_);
v___x_3155_ = lean_float_sub(v___x_3153_, v___x_3154_);
v___x_3156_ = lean_float_decLt(v___y_3152_, v___x_3155_);
v___y_3120_ = v___x_3156_;
goto v___jp_3119_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___boxed(lean_object* v_cls_3167_, lean_object* v_collapsed_3168_, lean_object* v_tag_3169_, lean_object* v_opts_3170_, lean_object* v_clsEnabled_3171_, lean_object* v_oldTraces_3172_, lean_object* v_msg_3173_, lean_object* v_resStartStop_3174_, lean_object* v___y_3175_, lean_object* v___y_3176_, lean_object* v___y_3177_){
_start:
{
uint8_t v_collapsed_boxed_3178_; uint8_t v_clsEnabled_boxed_3179_; lean_object* v_res_3180_; 
v_collapsed_boxed_3178_ = lean_unbox(v_collapsed_3168_);
v_clsEnabled_boxed_3179_ = lean_unbox(v_clsEnabled_3171_);
v_res_3180_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2(v_cls_3167_, v_collapsed_boxed_3178_, v_tag_3169_, v_opts_3170_, v_clsEnabled_boxed_3179_, v_oldTraces_3172_, v_msg_3173_, v_resStartStop_3174_, v___y_3175_, v___y_3176_);
lean_dec(v___y_3176_);
lean_dec_ref(v___y_3175_);
lean_dec_ref(v_opts_3170_);
return v_res_3180_;
}
}
static double _init_l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__1(void){
_start:
{
lean_object* v___x_3183_; double v___x_3184_; 
v___x_3183_ = lean_unsigned_to_nat(1000000000u);
v___x_3184_ = lean_float_of_nat(v___x_3183_);
return v___x_3184_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1(lean_object* v_decl_3185_, lean_object* v___x_3186_, uint8_t v___x_3187_, lean_object* v___x_3188_, lean_object* v___f_3189_, lean_object* v___y_3190_, lean_object* v___y_3191_){
_start:
{
lean_object* v___y_3194_; lean_object* v_a_3195_; lean_object* v___y_3208_; lean_object* v_a_3209_; lean_object* v_toCold_3221_; lean_object* v_options_3222_; uint8_t v_hasTrace_3223_; 
v_toCold_3221_ = lean_ctor_get(v___y_3190_, 0);
v_options_3222_ = lean_ctor_get(v_toCold_3221_, 2);
v_hasTrace_3223_ = lean_ctor_get_uint8(v_options_3222_, sizeof(void*)*1);
if (v_hasTrace_3223_ == 0)
{
lean_object* v_cancelTk_x3f_3224_; lean_object* v___x_3225_; 
lean_dec_ref(v___f_3189_);
lean_dec_ref(v___x_3188_);
lean_dec(v___x_3186_);
v_cancelTk_x3f_3224_ = lean_ctor_get(v_toCold_3221_, 10);
lean_inc(v_decl_3185_);
v___x_3225_ = l_Lean_warnIfUsesSorry(v_decl_3185_, v___y_3190_, v___y_3191_);
if (lean_obj_tag(v___x_3225_) == 0)
{
lean_object* v___x_3226_; 
lean_dec_ref_known(v___x_3225_, 1);
lean_inc(v_decl_3185_);
v___x_3226_ = l_Lean_checkTrustEvalAsAxioms(v_decl_3185_, v___y_3190_, v___y_3191_);
if (lean_obj_tag(v___x_3226_) == 0)
{
lean_object* v___x_3227_; lean_object* v_env_3228_; lean_object* v___x_3229_; lean_object* v___x_3230_; lean_object* v___x_3231_; 
lean_dec_ref_known(v___x_3226_, 1);
v___x_3227_ = lean_st_ref_get(v___y_3191_);
v_env_3228_ = lean_ctor_get(v___x_3227_, 0);
lean_inc_ref(v_env_3228_);
lean_dec(v___x_3227_);
v___x_3229_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_3190_);
v___x_3230_ = l___private_Lean_AddDecl_0__Lean_Environment_addDeclAux(v_env_3228_, v___x_3229_, v_decl_3185_, v_cancelTk_x3f_3224_);
lean_dec_ref(v___x_3229_);
v___x_3231_ = l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___redArg(v___x_3230_, v___y_3190_, v___y_3191_);
if (lean_obj_tag(v___x_3231_) == 0)
{
lean_object* v_a_3232_; lean_object* v___x_3233_; 
lean_dec(v_decl_3185_);
v_a_3232_ = lean_ctor_get(v___x_3231_, 0);
lean_inc(v_a_3232_);
lean_dec_ref_known(v___x_3231_, 1);
v___x_3233_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v_a_3232_, v___y_3191_);
return v___x_3233_;
}
else
{
lean_object* v_a_3234_; lean_object* v___x_3236_; uint8_t v_isShared_3237_; uint8_t v_isSharedCheck_3241_; 
v_a_3234_ = lean_ctor_get(v___x_3231_, 0);
v_isSharedCheck_3241_ = !lean_is_exclusive(v___x_3231_);
if (v_isSharedCheck_3241_ == 0)
{
v___x_3236_ = v___x_3231_;
v_isShared_3237_ = v_isSharedCheck_3241_;
goto v_resetjp_3235_;
}
else
{
lean_inc(v_a_3234_);
lean_dec(v___x_3231_);
v___x_3236_ = lean_box(0);
v_isShared_3237_ = v_isSharedCheck_3241_;
goto v_resetjp_3235_;
}
v_resetjp_3235_:
{
lean_object* v___x_3239_; 
lean_inc(v_a_3234_);
if (v_isShared_3237_ == 0)
{
v___x_3239_ = v___x_3236_;
goto v_reusejp_3238_;
}
else
{
lean_object* v_reuseFailAlloc_3240_; 
v_reuseFailAlloc_3240_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3240_, 0, v_a_3234_);
v___x_3239_ = v_reuseFailAlloc_3240_;
goto v_reusejp_3238_;
}
v_reusejp_3238_:
{
v___y_3208_ = v___x_3239_;
v_a_3209_ = v_a_3234_;
goto v___jp_3207_;
}
}
}
}
else
{
lean_dec(v_decl_3185_);
return v___x_3226_;
}
}
else
{
lean_dec(v_decl_3185_);
return v___x_3225_;
}
}
else
{
lean_object* v_cancelTk_x3f_3242_; lean_object* v_inheritedTraceOptions_3243_; lean_object* v___x_3244_; lean_object* v___x_3245_; uint8_t v___x_3246_; lean_object* v___y_3248_; lean_object* v___y_3249_; lean_object* v_a_3250_; lean_object* v___y_3263_; lean_object* v___y_3264_; lean_object* v_a_3265_; lean_object* v___y_3268_; lean_object* v___y_3269_; lean_object* v_a_3270_; lean_object* v___y_3276_; lean_object* v___y_3277_; lean_object* v_a_3278_; lean_object* v___y_3288_; lean_object* v___y_3289_; lean_object* v_a_3290_; lean_object* v___y_3293_; lean_object* v___y_3294_; lean_object* v_a_3295_; 
v_cancelTk_x3f_3242_ = lean_ctor_get(v_toCold_3221_, 10);
v_inheritedTraceOptions_3243_ = lean_ctor_get(v_toCold_3221_, 11);
v___x_3244_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0));
lean_inc(v___x_3186_);
v___x_3245_ = l_Lean_Name_append(v___x_3244_, v___x_3186_);
v___x_3246_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3243_, v_options_3222_, v___x_3245_);
lean_dec(v___x_3245_);
if (v___x_3246_ == 0)
{
lean_object* v___x_3347_; uint8_t v___x_3348_; 
v___x_3347_ = l_Lean_trace_profiler;
v___x_3348_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v_options_3222_, v___x_3347_);
if (v___x_3348_ == 0)
{
lean_object* v___x_3349_; 
lean_dec_ref(v___f_3189_);
lean_dec_ref(v___x_3188_);
lean_dec(v___x_3186_);
lean_inc(v_decl_3185_);
v___x_3349_ = l_Lean_warnIfUsesSorry(v_decl_3185_, v___y_3190_, v___y_3191_);
if (lean_obj_tag(v___x_3349_) == 0)
{
lean_object* v___x_3350_; 
lean_dec_ref_known(v___x_3349_, 1);
lean_inc(v_decl_3185_);
v___x_3350_ = l_Lean_checkTrustEvalAsAxioms(v_decl_3185_, v___y_3190_, v___y_3191_);
if (lean_obj_tag(v___x_3350_) == 0)
{
lean_object* v___x_3351_; lean_object* v_env_3352_; lean_object* v___x_3353_; lean_object* v___x_3354_; lean_object* v___x_3355_; 
lean_dec_ref_known(v___x_3350_, 1);
v___x_3351_ = lean_st_ref_get(v___y_3191_);
v_env_3352_ = lean_ctor_get(v___x_3351_, 0);
lean_inc_ref(v_env_3352_);
lean_dec(v___x_3351_);
v___x_3353_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_3190_);
v___x_3354_ = l___private_Lean_AddDecl_0__Lean_Environment_addDeclAux(v_env_3352_, v___x_3353_, v_decl_3185_, v_cancelTk_x3f_3242_);
lean_dec_ref(v___x_3353_);
v___x_3355_ = l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___redArg(v___x_3354_, v___y_3190_, v___y_3191_);
if (lean_obj_tag(v___x_3355_) == 0)
{
lean_object* v_a_3356_; lean_object* v___x_3357_; 
lean_dec(v_decl_3185_);
v_a_3356_ = lean_ctor_get(v___x_3355_, 0);
lean_inc(v_a_3356_);
lean_dec_ref_known(v___x_3355_, 1);
v___x_3357_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v_a_3356_, v___y_3191_);
return v___x_3357_;
}
else
{
lean_object* v_a_3358_; lean_object* v___x_3360_; uint8_t v_isShared_3361_; uint8_t v_isSharedCheck_3365_; 
v_a_3358_ = lean_ctor_get(v___x_3355_, 0);
v_isSharedCheck_3365_ = !lean_is_exclusive(v___x_3355_);
if (v_isSharedCheck_3365_ == 0)
{
v___x_3360_ = v___x_3355_;
v_isShared_3361_ = v_isSharedCheck_3365_;
goto v_resetjp_3359_;
}
else
{
lean_inc(v_a_3358_);
lean_dec(v___x_3355_);
v___x_3360_ = lean_box(0);
v_isShared_3361_ = v_isSharedCheck_3365_;
goto v_resetjp_3359_;
}
v_resetjp_3359_:
{
lean_object* v___x_3363_; 
lean_inc(v_a_3358_);
if (v_isShared_3361_ == 0)
{
v___x_3363_ = v___x_3360_;
goto v_reusejp_3362_;
}
else
{
lean_object* v_reuseFailAlloc_3364_; 
v_reuseFailAlloc_3364_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3364_, 0, v_a_3358_);
v___x_3363_ = v_reuseFailAlloc_3364_;
goto v_reusejp_3362_;
}
v_reusejp_3362_:
{
v___y_3194_ = v___x_3363_;
v_a_3195_ = v_a_3358_;
goto v___jp_3193_;
}
}
}
}
else
{
lean_dec(v_decl_3185_);
return v___x_3350_;
}
}
else
{
lean_dec(v_decl_3185_);
return v___x_3349_;
}
}
else
{
goto v___jp_3300_;
}
}
else
{
goto v___jp_3300_;
}
v___jp_3247_:
{
lean_object* v___x_3251_; double v___x_3252_; double v___x_3253_; double v___x_3254_; double v___x_3255_; double v___x_3256_; lean_object* v___x_3257_; lean_object* v___x_3258_; lean_object* v___x_3259_; lean_object* v___x_3260_; lean_object* v___x_3261_; 
v___x_3251_ = lean_io_mono_nanos_now();
v___x_3252_ = lean_float_of_nat(v___y_3249_);
lean_dec(v___y_3249_);
v___x_3253_ = lean_float_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__1, &l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__1_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__1);
v___x_3254_ = lean_float_div(v___x_3252_, v___x_3253_);
v___x_3255_ = lean_float_of_nat(v___x_3251_);
lean_dec(v___x_3251_);
v___x_3256_ = lean_float_div(v___x_3255_, v___x_3253_);
v___x_3257_ = lean_box_float(v___x_3254_);
v___x_3258_ = lean_box_float(v___x_3256_);
v___x_3259_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3259_, 0, v___x_3257_);
lean_ctor_set(v___x_3259_, 1, v___x_3258_);
v___x_3260_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3260_, 0, v_a_3250_);
lean_ctor_set(v___x_3260_, 1, v___x_3259_);
v___x_3261_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2(v___x_3186_, v___x_3187_, v___x_3188_, v_options_3222_, v___x_3246_, v___y_3248_, v___f_3189_, v___x_3260_, v___y_3190_, v___y_3191_);
return v___x_3261_;
}
v___jp_3262_:
{
lean_object* v___x_3266_; 
v___x_3266_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3266_, 0, v_a_3265_);
v___y_3248_ = v___y_3264_;
v___y_3249_ = v___y_3263_;
v_a_3250_ = v___x_3266_;
goto v___jp_3247_;
}
v___jp_3267_:
{
uint8_t v___x_3271_; 
v___x_3271_ = l_Lean_Exception_isInterrupt(v_a_3270_);
if (v___x_3271_ == 0)
{
uint8_t v___x_3272_; 
lean_inc_ref(v_a_3270_);
v___x_3272_ = l_Lean_Exception_isRuntime(v_a_3270_);
if (v___x_3272_ == 0)
{
lean_object* v___x_3273_; 
v___x_3273_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom(v_decl_3185_, v___y_3190_, v___y_3191_);
if (lean_obj_tag(v___x_3273_) == 0)
{
lean_dec_ref_known(v___x_3273_, 1);
v___y_3263_ = v___y_3269_;
v___y_3264_ = v___y_3268_;
v_a_3265_ = v_a_3270_;
goto v___jp_3262_;
}
else
{
lean_object* v_a_3274_; 
lean_dec_ref(v_a_3270_);
v_a_3274_ = lean_ctor_get(v___x_3273_, 0);
lean_inc(v_a_3274_);
lean_dec_ref_known(v___x_3273_, 1);
v___y_3263_ = v___y_3269_;
v___y_3264_ = v___y_3268_;
v_a_3265_ = v_a_3274_;
goto v___jp_3262_;
}
}
else
{
lean_dec(v_decl_3185_);
v___y_3263_ = v___y_3269_;
v___y_3264_ = v___y_3268_;
v_a_3265_ = v_a_3270_;
goto v___jp_3262_;
}
}
else
{
lean_dec(v_decl_3185_);
v___y_3263_ = v___y_3269_;
v___y_3264_ = v___y_3268_;
v_a_3265_ = v_a_3270_;
goto v___jp_3262_;
}
}
v___jp_3275_:
{
lean_object* v___x_3279_; double v___x_3280_; double v___x_3281_; lean_object* v___x_3282_; lean_object* v___x_3283_; lean_object* v___x_3284_; lean_object* v___x_3285_; lean_object* v___x_3286_; 
v___x_3279_ = lean_io_get_num_heartbeats();
v___x_3280_ = lean_float_of_nat(v___y_3277_);
lean_dec(v___y_3277_);
v___x_3281_ = lean_float_of_nat(v___x_3279_);
lean_dec(v___x_3279_);
v___x_3282_ = lean_box_float(v___x_3280_);
v___x_3283_ = lean_box_float(v___x_3281_);
v___x_3284_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3284_, 0, v___x_3282_);
lean_ctor_set(v___x_3284_, 1, v___x_3283_);
v___x_3285_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3285_, 0, v_a_3278_);
lean_ctor_set(v___x_3285_, 1, v___x_3284_);
v___x_3286_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2(v___x_3186_, v___x_3187_, v___x_3188_, v_options_3222_, v___x_3246_, v___y_3276_, v___f_3189_, v___x_3285_, v___y_3190_, v___y_3191_);
return v___x_3286_;
}
v___jp_3287_:
{
lean_object* v___x_3291_; 
v___x_3291_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3291_, 0, v_a_3290_);
v___y_3276_ = v___y_3288_;
v___y_3277_ = v___y_3289_;
v_a_3278_ = v___x_3291_;
goto v___jp_3275_;
}
v___jp_3292_:
{
uint8_t v___x_3296_; 
v___x_3296_ = l_Lean_Exception_isInterrupt(v_a_3295_);
if (v___x_3296_ == 0)
{
uint8_t v___x_3297_; 
lean_inc_ref(v_a_3295_);
v___x_3297_ = l_Lean_Exception_isRuntime(v_a_3295_);
if (v___x_3297_ == 0)
{
lean_object* v___x_3298_; 
v___x_3298_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom(v_decl_3185_, v___y_3190_, v___y_3191_);
if (lean_obj_tag(v___x_3298_) == 0)
{
lean_dec_ref_known(v___x_3298_, 1);
v___y_3288_ = v___y_3293_;
v___y_3289_ = v___y_3294_;
v_a_3290_ = v_a_3295_;
goto v___jp_3287_;
}
else
{
lean_object* v_a_3299_; 
lean_dec_ref(v_a_3295_);
v_a_3299_ = lean_ctor_get(v___x_3298_, 0);
lean_inc(v_a_3299_);
lean_dec_ref_known(v___x_3298_, 1);
v___y_3288_ = v___y_3293_;
v___y_3289_ = v___y_3294_;
v_a_3290_ = v_a_3299_;
goto v___jp_3287_;
}
}
else
{
lean_dec(v_decl_3185_);
v___y_3288_ = v___y_3293_;
v___y_3289_ = v___y_3294_;
v_a_3290_ = v_a_3295_;
goto v___jp_3287_;
}
}
else
{
lean_dec(v_decl_3185_);
v___y_3288_ = v___y_3293_;
v___y_3289_ = v___y_3294_;
v_a_3290_ = v_a_3295_;
goto v___jp_3287_;
}
}
v___jp_3300_:
{
lean_object* v___x_3301_; lean_object* v_a_3302_; lean_object* v___x_3303_; uint8_t v___x_3304_; 
v___x_3301_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg(v___y_3191_);
v_a_3302_ = lean_ctor_get(v___x_3301_, 0);
lean_inc(v_a_3302_);
lean_dec_ref(v___x_3301_);
v___x_3303_ = l_Lean_trace_profiler_useHeartbeats;
v___x_3304_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v_options_3222_, v___x_3303_);
if (v___x_3304_ == 0)
{
lean_object* v___x_3305_; lean_object* v___x_3306_; 
v___x_3305_ = lean_io_mono_nanos_now();
lean_inc(v_decl_3185_);
v___x_3306_ = l_Lean_warnIfUsesSorry(v_decl_3185_, v___y_3190_, v___y_3191_);
if (lean_obj_tag(v___x_3306_) == 0)
{
lean_object* v___x_3307_; 
lean_dec_ref_known(v___x_3306_, 1);
lean_inc(v_decl_3185_);
v___x_3307_ = l_Lean_checkTrustEvalAsAxioms(v_decl_3185_, v___y_3190_, v___y_3191_);
if (lean_obj_tag(v___x_3307_) == 0)
{
lean_object* v___x_3308_; lean_object* v_env_3309_; lean_object* v___x_3310_; lean_object* v___x_3311_; lean_object* v___x_3312_; 
lean_dec_ref_known(v___x_3307_, 1);
v___x_3308_ = lean_st_ref_get(v___y_3191_);
v_env_3309_ = lean_ctor_get(v___x_3308_, 0);
lean_inc_ref(v_env_3309_);
lean_dec(v___x_3308_);
v___x_3310_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_3190_);
v___x_3311_ = l___private_Lean_AddDecl_0__Lean_Environment_addDeclAux(v_env_3309_, v___x_3310_, v_decl_3185_, v_cancelTk_x3f_3242_);
lean_dec_ref(v___x_3310_);
v___x_3312_ = l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___redArg(v___x_3311_, v___y_3190_, v___y_3191_);
if (lean_obj_tag(v___x_3312_) == 0)
{
lean_object* v_a_3313_; lean_object* v___x_3314_; lean_object* v_a_3315_; lean_object* v___x_3317_; uint8_t v_isShared_3318_; uint8_t v_isSharedCheck_3322_; 
lean_dec(v_decl_3185_);
v_a_3313_ = lean_ctor_get(v___x_3312_, 0);
lean_inc(v_a_3313_);
lean_dec_ref_known(v___x_3312_, 1);
v___x_3314_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v_a_3313_, v___y_3191_);
v_a_3315_ = lean_ctor_get(v___x_3314_, 0);
v_isSharedCheck_3322_ = !lean_is_exclusive(v___x_3314_);
if (v_isSharedCheck_3322_ == 0)
{
v___x_3317_ = v___x_3314_;
v_isShared_3318_ = v_isSharedCheck_3322_;
goto v_resetjp_3316_;
}
else
{
lean_inc(v_a_3315_);
lean_dec(v___x_3314_);
v___x_3317_ = lean_box(0);
v_isShared_3318_ = v_isSharedCheck_3322_;
goto v_resetjp_3316_;
}
v_resetjp_3316_:
{
lean_object* v___x_3320_; 
if (v_isShared_3318_ == 0)
{
lean_ctor_set_tag(v___x_3317_, 1);
v___x_3320_ = v___x_3317_;
goto v_reusejp_3319_;
}
else
{
lean_object* v_reuseFailAlloc_3321_; 
v_reuseFailAlloc_3321_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3321_, 0, v_a_3315_);
v___x_3320_ = v_reuseFailAlloc_3321_;
goto v_reusejp_3319_;
}
v_reusejp_3319_:
{
v___y_3248_ = v_a_3302_;
v___y_3249_ = v___x_3305_;
v_a_3250_ = v___x_3320_;
goto v___jp_3247_;
}
}
}
else
{
lean_object* v_a_3323_; 
v_a_3323_ = lean_ctor_get(v___x_3312_, 0);
lean_inc(v_a_3323_);
lean_dec_ref_known(v___x_3312_, 1);
v___y_3268_ = v_a_3302_;
v___y_3269_ = v___x_3305_;
v_a_3270_ = v_a_3323_;
goto v___jp_3267_;
}
}
else
{
lean_object* v_a_3324_; 
lean_dec(v_decl_3185_);
v_a_3324_ = lean_ctor_get(v___x_3307_, 0);
lean_inc(v_a_3324_);
lean_dec_ref_known(v___x_3307_, 1);
v___y_3263_ = v___x_3305_;
v___y_3264_ = v_a_3302_;
v_a_3265_ = v_a_3324_;
goto v___jp_3262_;
}
}
else
{
lean_object* v_a_3325_; 
lean_dec(v_decl_3185_);
v_a_3325_ = lean_ctor_get(v___x_3306_, 0);
lean_inc(v_a_3325_);
lean_dec_ref_known(v___x_3306_, 1);
v___y_3263_ = v___x_3305_;
v___y_3264_ = v_a_3302_;
v_a_3265_ = v_a_3325_;
goto v___jp_3262_;
}
}
else
{
lean_object* v___x_3326_; lean_object* v___x_3327_; 
v___x_3326_ = lean_io_get_num_heartbeats();
lean_inc(v_decl_3185_);
v___x_3327_ = l_Lean_warnIfUsesSorry(v_decl_3185_, v___y_3190_, v___y_3191_);
if (lean_obj_tag(v___x_3327_) == 0)
{
lean_object* v___x_3328_; 
lean_dec_ref_known(v___x_3327_, 1);
lean_inc(v_decl_3185_);
v___x_3328_ = l_Lean_checkTrustEvalAsAxioms(v_decl_3185_, v___y_3190_, v___y_3191_);
if (lean_obj_tag(v___x_3328_) == 0)
{
lean_object* v___x_3329_; lean_object* v_env_3330_; lean_object* v___x_3331_; lean_object* v___x_3332_; lean_object* v___x_3333_; 
lean_dec_ref_known(v___x_3328_, 1);
v___x_3329_ = lean_st_ref_get(v___y_3191_);
v_env_3330_ = lean_ctor_get(v___x_3329_, 0);
lean_inc_ref(v_env_3330_);
lean_dec(v___x_3329_);
v___x_3331_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_3190_);
v___x_3332_ = l___private_Lean_AddDecl_0__Lean_Environment_addDeclAux(v_env_3330_, v___x_3331_, v_decl_3185_, v_cancelTk_x3f_3242_);
lean_dec_ref(v___x_3331_);
v___x_3333_ = l_Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0___redArg(v___x_3332_, v___y_3190_, v___y_3191_);
if (lean_obj_tag(v___x_3333_) == 0)
{
lean_object* v_a_3334_; lean_object* v___x_3335_; lean_object* v_a_3336_; lean_object* v___x_3338_; uint8_t v_isShared_3339_; uint8_t v_isSharedCheck_3343_; 
lean_dec(v_decl_3185_);
v_a_3334_ = lean_ctor_get(v___x_3333_, 0);
lean_inc(v_a_3334_);
lean_dec_ref_known(v___x_3333_, 1);
v___x_3335_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v_a_3334_, v___y_3191_);
v_a_3336_ = lean_ctor_get(v___x_3335_, 0);
v_isSharedCheck_3343_ = !lean_is_exclusive(v___x_3335_);
if (v_isSharedCheck_3343_ == 0)
{
v___x_3338_ = v___x_3335_;
v_isShared_3339_ = v_isSharedCheck_3343_;
goto v_resetjp_3337_;
}
else
{
lean_inc(v_a_3336_);
lean_dec(v___x_3335_);
v___x_3338_ = lean_box(0);
v_isShared_3339_ = v_isSharedCheck_3343_;
goto v_resetjp_3337_;
}
v_resetjp_3337_:
{
lean_object* v___x_3341_; 
if (v_isShared_3339_ == 0)
{
lean_ctor_set_tag(v___x_3338_, 1);
v___x_3341_ = v___x_3338_;
goto v_reusejp_3340_;
}
else
{
lean_object* v_reuseFailAlloc_3342_; 
v_reuseFailAlloc_3342_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3342_, 0, v_a_3336_);
v___x_3341_ = v_reuseFailAlloc_3342_;
goto v_reusejp_3340_;
}
v_reusejp_3340_:
{
v___y_3276_ = v_a_3302_;
v___y_3277_ = v___x_3326_;
v_a_3278_ = v___x_3341_;
goto v___jp_3275_;
}
}
}
else
{
lean_object* v_a_3344_; 
v_a_3344_ = lean_ctor_get(v___x_3333_, 0);
lean_inc(v_a_3344_);
lean_dec_ref_known(v___x_3333_, 1);
v___y_3293_ = v_a_3302_;
v___y_3294_ = v___x_3326_;
v_a_3295_ = v_a_3344_;
goto v___jp_3292_;
}
}
else
{
lean_object* v_a_3345_; 
lean_dec(v_decl_3185_);
v_a_3345_ = lean_ctor_get(v___x_3328_, 0);
lean_inc(v_a_3345_);
lean_dec_ref_known(v___x_3328_, 1);
v___y_3288_ = v_a_3302_;
v___y_3289_ = v___x_3326_;
v_a_3290_ = v_a_3345_;
goto v___jp_3287_;
}
}
else
{
lean_object* v_a_3346_; 
lean_dec(v_decl_3185_);
v_a_3346_ = lean_ctor_get(v___x_3327_, 0);
lean_inc(v_a_3346_);
lean_dec_ref_known(v___x_3327_, 1);
v___y_3288_ = v_a_3302_;
v___y_3289_ = v___x_3326_;
v_a_3290_ = v_a_3346_;
goto v___jp_3287_;
}
}
}
}
v___jp_3193_:
{
uint8_t v___x_3196_; 
v___x_3196_ = l_Lean_Exception_isInterrupt(v_a_3195_);
if (v___x_3196_ == 0)
{
uint8_t v___x_3197_; 
lean_inc_ref(v_a_3195_);
v___x_3197_ = l_Lean_Exception_isRuntime(v_a_3195_);
if (v___x_3197_ == 0)
{
lean_object* v___x_3198_; 
lean_dec_ref(v___y_3194_);
v___x_3198_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom(v_decl_3185_, v___y_3190_, v___y_3191_);
if (lean_obj_tag(v___x_3198_) == 0)
{
lean_object* v___x_3200_; uint8_t v_isShared_3201_; uint8_t v_isSharedCheck_3205_; 
v_isSharedCheck_3205_ = !lean_is_exclusive(v___x_3198_);
if (v_isSharedCheck_3205_ == 0)
{
lean_object* v_unused_3206_; 
v_unused_3206_ = lean_ctor_get(v___x_3198_, 0);
lean_dec(v_unused_3206_);
v___x_3200_ = v___x_3198_;
v_isShared_3201_ = v_isSharedCheck_3205_;
goto v_resetjp_3199_;
}
else
{
lean_dec(v___x_3198_);
v___x_3200_ = lean_box(0);
v_isShared_3201_ = v_isSharedCheck_3205_;
goto v_resetjp_3199_;
}
v_resetjp_3199_:
{
lean_object* v___x_3203_; 
if (v_isShared_3201_ == 0)
{
lean_ctor_set_tag(v___x_3200_, 1);
lean_ctor_set(v___x_3200_, 0, v_a_3195_);
v___x_3203_ = v___x_3200_;
goto v_reusejp_3202_;
}
else
{
lean_object* v_reuseFailAlloc_3204_; 
v_reuseFailAlloc_3204_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3204_, 0, v_a_3195_);
v___x_3203_ = v_reuseFailAlloc_3204_;
goto v_reusejp_3202_;
}
v_reusejp_3202_:
{
return v___x_3203_;
}
}
}
else
{
lean_dec_ref(v_a_3195_);
return v___x_3198_;
}
}
else
{
lean_dec_ref(v_a_3195_);
lean_dec(v_decl_3185_);
return v___y_3194_;
}
}
else
{
lean_dec_ref(v_a_3195_);
lean_dec(v_decl_3185_);
return v___y_3194_;
}
}
v___jp_3207_:
{
uint8_t v___x_3210_; 
v___x_3210_ = l_Lean_Exception_isInterrupt(v_a_3209_);
if (v___x_3210_ == 0)
{
uint8_t v___x_3211_; 
lean_inc_ref(v_a_3209_);
v___x_3211_ = l_Lean_Exception_isRuntime(v_a_3209_);
if (v___x_3211_ == 0)
{
lean_object* v___x_3212_; 
lean_dec_ref(v___y_3208_);
v___x_3212_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom(v_decl_3185_, v___y_3190_, v___y_3191_);
if (lean_obj_tag(v___x_3212_) == 0)
{
lean_object* v___x_3214_; uint8_t v_isShared_3215_; uint8_t v_isSharedCheck_3219_; 
v_isSharedCheck_3219_ = !lean_is_exclusive(v___x_3212_);
if (v_isSharedCheck_3219_ == 0)
{
lean_object* v_unused_3220_; 
v_unused_3220_ = lean_ctor_get(v___x_3212_, 0);
lean_dec(v_unused_3220_);
v___x_3214_ = v___x_3212_;
v_isShared_3215_ = v_isSharedCheck_3219_;
goto v_resetjp_3213_;
}
else
{
lean_dec(v___x_3212_);
v___x_3214_ = lean_box(0);
v_isShared_3215_ = v_isSharedCheck_3219_;
goto v_resetjp_3213_;
}
v_resetjp_3213_:
{
lean_object* v___x_3217_; 
if (v_isShared_3215_ == 0)
{
lean_ctor_set_tag(v___x_3214_, 1);
lean_ctor_set(v___x_3214_, 0, v_a_3209_);
v___x_3217_ = v___x_3214_;
goto v_reusejp_3216_;
}
else
{
lean_object* v_reuseFailAlloc_3218_; 
v_reuseFailAlloc_3218_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3218_, 0, v_a_3209_);
v___x_3217_ = v_reuseFailAlloc_3218_;
goto v_reusejp_3216_;
}
v_reusejp_3216_:
{
return v___x_3217_;
}
}
}
else
{
lean_dec_ref(v_a_3209_);
return v___x_3212_;
}
}
else
{
lean_dec_ref(v_a_3209_);
lean_dec(v_decl_3185_);
return v___y_3208_;
}
}
else
{
lean_dec_ref(v_a_3209_);
lean_dec(v_decl_3185_);
return v___y_3208_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___boxed(lean_object* v_decl_3366_, lean_object* v___x_3367_, lean_object* v___x_3368_, lean_object* v___x_3369_, lean_object* v___f_3370_, lean_object* v___y_3371_, lean_object* v___y_3372_, lean_object* v___y_3373_){
_start:
{
uint8_t v___x_8092__boxed_3374_; lean_object* v_res_3375_; 
v___x_8092__boxed_3374_ = lean_unbox(v___x_3368_);
v_res_3375_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1(v_decl_3366_, v___x_3367_, v___x_8092__boxed_3374_, v___x_3369_, v___f_3370_, v___y_3371_, v___y_3372_);
lean_dec(v___y_3372_);
lean_dec_ref(v___y_3371_);
return v_res_3375_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(lean_object* v_decl_3380_, lean_object* v_a_3381_, lean_object* v_a_3382_){
_start:
{
lean_object* v___f_3384_; lean_object* v___x_3385_; lean_object* v___x_3386_; lean_object* v___x_3387_; uint8_t v___x_3388_; lean_object* v___x_3389_; lean_object* v___x_3390_; lean_object* v___f_3391_; lean_object* v___x_3392_; lean_object* v___x_3393_; 
lean_inc(v_decl_3380_);
v___f_3384_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__0___boxed), 5, 1);
lean_closure_set(v___f_3384_, 0, v_decl_3380_);
v___x_3385_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_3381_);
v___x_3386_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___closed__0));
v___x_3387_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___closed__2));
v___x_3388_ = 1;
v___x_3389_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11___closed__0));
v___x_3390_ = lean_box(v___x_3388_);
v___f_3391_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___boxed), 8, 5);
lean_closure_set(v___f_3391_, 0, v_decl_3380_);
lean_closure_set(v___f_3391_, 1, v___x_3387_);
lean_closure_set(v___f_3391_, 2, v___x_3390_);
lean_closure_set(v___f_3391_, 3, v___x_3389_);
lean_closure_set(v___f_3391_, 4, v___f_3384_);
v___x_3392_ = lean_box(0);
v___x_3393_ = l_Lean_profileitM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__3___redArg(v___x_3386_, v___x_3385_, v___f_3391_, v___x_3392_, v_a_3381_, v_a_3382_);
lean_dec_ref(v___x_3385_);
return v___x_3393_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___boxed(lean_object* v_decl_3394_, lean_object* v_a_3395_, lean_object* v_a_3396_, lean_object* v_a_3397_){
_start:
{
lean_object* v_res_3398_; 
v_res_3398_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_3394_, v_a_3395_, v_a_3396_);
lean_dec(v_a_3396_);
lean_dec_ref(v_a_3395_);
return v_res_3398_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__3(lean_object* v_00_u03b1_3399_, lean_object* v_x_3400_, lean_object* v___y_3401_, lean_object* v___y_3402_){
_start:
{
lean_object* v___x_3404_; 
v___x_3404_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__3___redArg(v_x_3400_);
return v___x_3404_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__3___boxed(lean_object* v_00_u03b1_3405_, lean_object* v_x_3406_, lean_object* v___y_3407_, lean_object* v___y_3408_, lean_object* v___y_3409_){
_start:
{
lean_object* v_res_3410_; 
v_res_3410_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2_spec__3(v_00_u03b1_3405_, v_x_3406_, v___y_3407_, v___y_3408_);
lean_dec(v___y_3408_);
lean_dec_ref(v___y_3407_);
return v_res_3410_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__0(lean_object* v___y_3411_, lean_object* v_a_3412_, lean_object* v_ref_3413_, lean_object* v_a_x3f_3414_){
_start:
{
lean_object* v___x_3416_; lean_object* v_env_3417_; lean_object* v___x_3418_; 
v___x_3416_ = lean_st_ref_get(v___y_3411_);
v_env_3417_ = lean_ctor_get(v___x_3416_, 0);
lean_inc_ref(v_env_3417_);
lean_dec(v___x_3416_);
v___x_3418_ = l_Lean_Environment_AddConstAsyncResult_commitCheckEnv(v_a_3412_, v_env_3417_);
if (lean_obj_tag(v___x_3418_) == 0)
{
lean_object* v_a_3419_; lean_object* v___x_3421_; uint8_t v_isShared_3422_; uint8_t v_isSharedCheck_3426_; 
lean_dec(v_ref_3413_);
v_a_3419_ = lean_ctor_get(v___x_3418_, 0);
v_isSharedCheck_3426_ = !lean_is_exclusive(v___x_3418_);
if (v_isSharedCheck_3426_ == 0)
{
v___x_3421_ = v___x_3418_;
v_isShared_3422_ = v_isSharedCheck_3426_;
goto v_resetjp_3420_;
}
else
{
lean_inc(v_a_3419_);
lean_dec(v___x_3418_);
v___x_3421_ = lean_box(0);
v_isShared_3422_ = v_isSharedCheck_3426_;
goto v_resetjp_3420_;
}
v_resetjp_3420_:
{
lean_object* v___x_3424_; 
if (v_isShared_3422_ == 0)
{
v___x_3424_ = v___x_3421_;
goto v_reusejp_3423_;
}
else
{
lean_object* v_reuseFailAlloc_3425_; 
v_reuseFailAlloc_3425_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3425_, 0, v_a_3419_);
v___x_3424_ = v_reuseFailAlloc_3425_;
goto v_reusejp_3423_;
}
v_reusejp_3423_:
{
return v___x_3424_;
}
}
}
else
{
lean_object* v_a_3427_; lean_object* v___x_3429_; uint8_t v_isShared_3430_; uint8_t v_isSharedCheck_3438_; 
v_a_3427_ = lean_ctor_get(v___x_3418_, 0);
v_isSharedCheck_3438_ = !lean_is_exclusive(v___x_3418_);
if (v_isSharedCheck_3438_ == 0)
{
v___x_3429_ = v___x_3418_;
v_isShared_3430_ = v_isSharedCheck_3438_;
goto v_resetjp_3428_;
}
else
{
lean_inc(v_a_3427_);
lean_dec(v___x_3418_);
v___x_3429_ = lean_box(0);
v_isShared_3430_ = v_isSharedCheck_3438_;
goto v_resetjp_3428_;
}
v_resetjp_3428_:
{
lean_object* v___x_3431_; lean_object* v___x_3432_; lean_object* v___x_3433_; lean_object* v___x_3434_; lean_object* v___x_3436_; 
v___x_3431_ = lean_io_error_to_string(v_a_3427_);
v___x_3432_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3432_, 0, v___x_3431_);
v___x_3433_ = l_Lean_MessageData_ofFormat(v___x_3432_);
v___x_3434_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3434_, 0, v_ref_3413_);
lean_ctor_set(v___x_3434_, 1, v___x_3433_);
if (v_isShared_3430_ == 0)
{
lean_ctor_set(v___x_3429_, 0, v___x_3434_);
v___x_3436_ = v___x_3429_;
goto v_reusejp_3435_;
}
else
{
lean_object* v_reuseFailAlloc_3437_; 
v_reuseFailAlloc_3437_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3437_, 0, v___x_3434_);
v___x_3436_ = v_reuseFailAlloc_3437_;
goto v_reusejp_3435_;
}
v_reusejp_3435_:
{
return v___x_3436_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__0___boxed(lean_object* v___y_3439_, lean_object* v_a_3440_, lean_object* v_ref_3441_, lean_object* v_a_x3f_3442_, lean_object* v___y_3443_){
_start:
{
lean_object* v_res_3444_; 
v_res_3444_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__0(v___y_3439_, v_a_3440_, v_ref_3441_, v_a_x3f_3442_);
lean_dec(v_a_x3f_3442_);
lean_dec(v___y_3439_);
return v_res_3444_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__1(lean_object* v___y_3445_, lean_object* v___y_3446_, lean_object* v_a_3447_, lean_object* v_a_x3f_3448_){
_start:
{
lean_object* v___x_3450_; lean_object* v_env_3451_; lean_object* v_ref_3452_; lean_object* v___x_3453_; 
v___x_3450_ = lean_st_ref_get(v___y_3445_);
v_env_3451_ = lean_ctor_get(v___x_3450_, 0);
lean_inc_ref(v_env_3451_);
lean_dec(v___x_3450_);
v_ref_3452_ = lean_ctor_get(v___y_3446_, 2);
v___x_3453_ = l_Lean_Environment_AddConstAsyncResult_commitCheckEnv(v_a_3447_, v_env_3451_);
if (lean_obj_tag(v___x_3453_) == 0)
{
lean_object* v_a_3454_; lean_object* v___x_3456_; uint8_t v_isShared_3457_; uint8_t v_isSharedCheck_3461_; 
v_a_3454_ = lean_ctor_get(v___x_3453_, 0);
v_isSharedCheck_3461_ = !lean_is_exclusive(v___x_3453_);
if (v_isSharedCheck_3461_ == 0)
{
v___x_3456_ = v___x_3453_;
v_isShared_3457_ = v_isSharedCheck_3461_;
goto v_resetjp_3455_;
}
else
{
lean_inc(v_a_3454_);
lean_dec(v___x_3453_);
v___x_3456_ = lean_box(0);
v_isShared_3457_ = v_isSharedCheck_3461_;
goto v_resetjp_3455_;
}
v_resetjp_3455_:
{
lean_object* v___x_3459_; 
if (v_isShared_3457_ == 0)
{
v___x_3459_ = v___x_3456_;
goto v_reusejp_3458_;
}
else
{
lean_object* v_reuseFailAlloc_3460_; 
v_reuseFailAlloc_3460_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3460_, 0, v_a_3454_);
v___x_3459_ = v_reuseFailAlloc_3460_;
goto v_reusejp_3458_;
}
v_reusejp_3458_:
{
return v___x_3459_;
}
}
}
else
{
lean_object* v_a_3462_; lean_object* v___x_3464_; uint8_t v_isShared_3465_; uint8_t v_isSharedCheck_3473_; 
v_a_3462_ = lean_ctor_get(v___x_3453_, 0);
v_isSharedCheck_3473_ = !lean_is_exclusive(v___x_3453_);
if (v_isSharedCheck_3473_ == 0)
{
v___x_3464_ = v___x_3453_;
v_isShared_3465_ = v_isSharedCheck_3473_;
goto v_resetjp_3463_;
}
else
{
lean_inc(v_a_3462_);
lean_dec(v___x_3453_);
v___x_3464_ = lean_box(0);
v_isShared_3465_ = v_isSharedCheck_3473_;
goto v_resetjp_3463_;
}
v_resetjp_3463_:
{
lean_object* v___x_3466_; lean_object* v___x_3467_; lean_object* v___x_3468_; lean_object* v___x_3469_; lean_object* v___x_3471_; 
v___x_3466_ = lean_io_error_to_string(v_a_3462_);
v___x_3467_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3467_, 0, v___x_3466_);
v___x_3468_ = l_Lean_MessageData_ofFormat(v___x_3467_);
lean_inc(v_ref_3452_);
v___x_3469_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3469_, 0, v_ref_3452_);
lean_ctor_set(v___x_3469_, 1, v___x_3468_);
if (v_isShared_3465_ == 0)
{
lean_ctor_set(v___x_3464_, 0, v___x_3469_);
v___x_3471_ = v___x_3464_;
goto v_reusejp_3470_;
}
else
{
lean_object* v_reuseFailAlloc_3472_; 
v_reuseFailAlloc_3472_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3472_, 0, v___x_3469_);
v___x_3471_ = v_reuseFailAlloc_3472_;
goto v_reusejp_3470_;
}
v_reusejp_3470_:
{
return v___x_3471_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__1___boxed(lean_object* v___y_3474_, lean_object* v___y_3475_, lean_object* v_a_3476_, lean_object* v_a_x3f_3477_, lean_object* v___y_3478_){
_start:
{
lean_object* v_res_3479_; 
v_res_3479_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__1(v___y_3474_, v___y_3475_, v_a_3476_, v_a_x3f_3477_);
lean_dec(v_a_x3f_3477_);
lean_dec_ref(v___y_3475_);
lean_dec(v___y_3474_);
return v_res_3479_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__2(lean_object* v_a_3480_, lean_object* v_asyncEnv_3481_, lean_object* v_decl_3482_, lean_object* v_x_3483_, lean_object* v___y_3484_, lean_object* v___y_3485_){
_start:
{
lean_object* v___x_3487_; lean_object* v_r_3488_; 
v___x_3487_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v_asyncEnv_3481_, v___y_3485_);
lean_dec_ref(v___x_3487_);
v_r_3488_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_3482_, v___y_3484_, v___y_3485_);
if (lean_obj_tag(v_r_3488_) == 0)
{
lean_object* v_a_3489_; lean_object* v___x_3491_; uint8_t v_isShared_3492_; uint8_t v_isSharedCheck_3505_; 
v_a_3489_ = lean_ctor_get(v_r_3488_, 0);
v_isSharedCheck_3505_ = !lean_is_exclusive(v_r_3488_);
if (v_isSharedCheck_3505_ == 0)
{
v___x_3491_ = v_r_3488_;
v_isShared_3492_ = v_isSharedCheck_3505_;
goto v_resetjp_3490_;
}
else
{
lean_inc(v_a_3489_);
lean_dec(v_r_3488_);
v___x_3491_ = lean_box(0);
v_isShared_3492_ = v_isSharedCheck_3505_;
goto v_resetjp_3490_;
}
v_resetjp_3490_:
{
lean_object* v___x_3494_; 
lean_inc(v_a_3489_);
if (v_isShared_3492_ == 0)
{
lean_ctor_set_tag(v___x_3491_, 1);
v___x_3494_ = v___x_3491_;
goto v_reusejp_3493_;
}
else
{
lean_object* v_reuseFailAlloc_3504_; 
v_reuseFailAlloc_3504_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3504_, 0, v_a_3489_);
v___x_3494_ = v_reuseFailAlloc_3504_;
goto v_reusejp_3493_;
}
v_reusejp_3493_:
{
lean_object* v___x_3495_; 
v___x_3495_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__1(v___y_3485_, v___y_3484_, v_a_3480_, v___x_3494_);
lean_dec_ref(v___x_3494_);
if (lean_obj_tag(v___x_3495_) == 0)
{
lean_object* v___x_3497_; uint8_t v_isShared_3498_; uint8_t v_isSharedCheck_3502_; 
v_isSharedCheck_3502_ = !lean_is_exclusive(v___x_3495_);
if (v_isSharedCheck_3502_ == 0)
{
lean_object* v_unused_3503_; 
v_unused_3503_ = lean_ctor_get(v___x_3495_, 0);
lean_dec(v_unused_3503_);
v___x_3497_ = v___x_3495_;
v_isShared_3498_ = v_isSharedCheck_3502_;
goto v_resetjp_3496_;
}
else
{
lean_dec(v___x_3495_);
v___x_3497_ = lean_box(0);
v_isShared_3498_ = v_isSharedCheck_3502_;
goto v_resetjp_3496_;
}
v_resetjp_3496_:
{
lean_object* v___x_3500_; 
if (v_isShared_3498_ == 0)
{
lean_ctor_set(v___x_3497_, 0, v_a_3489_);
v___x_3500_ = v___x_3497_;
goto v_reusejp_3499_;
}
else
{
lean_object* v_reuseFailAlloc_3501_; 
v_reuseFailAlloc_3501_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3501_, 0, v_a_3489_);
v___x_3500_ = v_reuseFailAlloc_3501_;
goto v_reusejp_3499_;
}
v_reusejp_3499_:
{
return v___x_3500_;
}
}
}
else
{
lean_dec(v_a_3489_);
return v___x_3495_;
}
}
}
}
else
{
lean_object* v_a_3506_; lean_object* v___x_3507_; lean_object* v___x_3508_; 
v_a_3506_ = lean_ctor_get(v_r_3488_, 0);
lean_inc(v_a_3506_);
lean_dec_ref_known(v_r_3488_, 1);
v___x_3507_ = lean_box(0);
v___x_3508_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__1(v___y_3485_, v___y_3484_, v_a_3480_, v___x_3507_);
if (lean_obj_tag(v___x_3508_) == 0)
{
lean_object* v___x_3510_; uint8_t v_isShared_3511_; uint8_t v_isSharedCheck_3515_; 
v_isSharedCheck_3515_ = !lean_is_exclusive(v___x_3508_);
if (v_isSharedCheck_3515_ == 0)
{
lean_object* v_unused_3516_; 
v_unused_3516_ = lean_ctor_get(v___x_3508_, 0);
lean_dec(v_unused_3516_);
v___x_3510_ = v___x_3508_;
v_isShared_3511_ = v_isSharedCheck_3515_;
goto v_resetjp_3509_;
}
else
{
lean_dec(v___x_3508_);
v___x_3510_ = lean_box(0);
v_isShared_3511_ = v_isSharedCheck_3515_;
goto v_resetjp_3509_;
}
v_resetjp_3509_:
{
lean_object* v___x_3513_; 
if (v_isShared_3511_ == 0)
{
lean_ctor_set_tag(v___x_3510_, 1);
lean_ctor_set(v___x_3510_, 0, v_a_3506_);
v___x_3513_ = v___x_3510_;
goto v_reusejp_3512_;
}
else
{
lean_object* v_reuseFailAlloc_3514_; 
v_reuseFailAlloc_3514_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3514_, 0, v_a_3506_);
v___x_3513_ = v_reuseFailAlloc_3514_;
goto v_reusejp_3512_;
}
v_reusejp_3512_:
{
return v___x_3513_;
}
}
}
else
{
lean_dec(v_a_3506_);
return v___x_3508_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__2___boxed(lean_object* v_a_3517_, lean_object* v_asyncEnv_3518_, lean_object* v_decl_3519_, lean_object* v_x_3520_, lean_object* v___y_3521_, lean_object* v___y_3522_, lean_object* v___y_3523_){
_start:
{
lean_object* v_res_3524_; 
v_res_3524_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__2(v_a_3517_, v_asyncEnv_3518_, v_decl_3519_, v_x_3520_, v___y_3521_, v___y_3522_);
lean_dec(v___y_3522_);
lean_dec_ref(v___y_3521_);
lean_dec_ref(v_x_3520_);
return v_res_3524_;
}
}
static lean_object* _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__3___closed__1(void){
_start:
{
lean_object* v___x_3526_; lean_object* v___x_3527_; 
v___x_3526_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__3___closed__0));
v___x_3527_ = l_Lean_stringToMessageData(v___x_3526_);
return v___x_3527_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__3(lean_object* v_decl_3528_, lean_object* v_x_3529_, lean_object* v___y_3530_, lean_object* v___y_3531_){
_start:
{
lean_object* v___x_3533_; lean_object* v___x_3534_; lean_object* v___x_3535_; lean_object* v___x_3536_; lean_object* v___x_3537_; lean_object* v___x_3538_; lean_object* v___x_3539_; 
v___x_3533_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__3___closed__1, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__3___closed__1_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__3___closed__1);
v___x_3534_ = l_Lean_Declaration_getNames(v_decl_3528_);
v___x_3535_ = lean_box(0);
v___x_3536_ = l_List_mapTR_loop___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__0(v___x_3534_, v___x_3535_);
v___x_3537_ = l_Lean_MessageData_ofList(v___x_3536_);
v___x_3538_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3538_, 0, v___x_3533_);
lean_ctor_set(v___x_3538_, 1, v___x_3537_);
v___x_3539_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3539_, 0, v___x_3538_);
return v___x_3539_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__3___boxed(lean_object* v_decl_3540_, lean_object* v_x_3541_, lean_object* v___y_3542_, lean_object* v___y_3543_, lean_object* v___y_3544_){
_start:
{
lean_object* v_res_3545_; 
v_res_3545_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__3(v_decl_3540_, v_x_3541_, v___y_3542_, v___y_3543_);
lean_dec(v___y_3543_);
lean_dec_ref(v___y_3542_);
lean_dec_ref(v_x_3541_);
return v_res_3545_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(lean_object* v_cls_3548_, lean_object* v_msg_3549_, lean_object* v___y_3550_, lean_object* v___y_3551_){
_start:
{
lean_object* v_ref_3553_; lean_object* v___x_3554_; lean_object* v_a_3555_; lean_object* v___x_3557_; uint8_t v_isShared_3558_; uint8_t v_isSharedCheck_3600_; 
v_ref_3553_ = lean_ctor_get(v___y_3550_, 2);
v___x_3554_ = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11_spec__14(v_msg_3549_, v___y_3550_, v___y_3551_);
v_a_3555_ = lean_ctor_get(v___x_3554_, 0);
v_isSharedCheck_3600_ = !lean_is_exclusive(v___x_3554_);
if (v_isSharedCheck_3600_ == 0)
{
v___x_3557_ = v___x_3554_;
v_isShared_3558_ = v_isSharedCheck_3600_;
goto v_resetjp_3556_;
}
else
{
lean_inc(v_a_3555_);
lean_dec(v___x_3554_);
v___x_3557_ = lean_box(0);
v_isShared_3558_ = v_isSharedCheck_3600_;
goto v_resetjp_3556_;
}
v_resetjp_3556_:
{
lean_object* v___x_3559_; lean_object* v_traceState_3560_; lean_object* v_env_3561_; lean_object* v_nextMacroScope_3562_; lean_object* v_ngen_3563_; lean_object* v_auxDeclNGen_3564_; lean_object* v_cache_3565_; lean_object* v_recordedDeps_3566_; lean_object* v_messages_3567_; lean_object* v_infoState_3568_; lean_object* v_snapshotTasks_3569_; lean_object* v___x_3571_; uint8_t v_isShared_3572_; uint8_t v_isSharedCheck_3599_; 
v___x_3559_ = lean_st_ref_take(v___y_3551_);
v_traceState_3560_ = lean_ctor_get(v___x_3559_, 4);
v_env_3561_ = lean_ctor_get(v___x_3559_, 0);
v_nextMacroScope_3562_ = lean_ctor_get(v___x_3559_, 1);
v_ngen_3563_ = lean_ctor_get(v___x_3559_, 2);
v_auxDeclNGen_3564_ = lean_ctor_get(v___x_3559_, 3);
v_cache_3565_ = lean_ctor_get(v___x_3559_, 5);
v_recordedDeps_3566_ = lean_ctor_get(v___x_3559_, 6);
v_messages_3567_ = lean_ctor_get(v___x_3559_, 7);
v_infoState_3568_ = lean_ctor_get(v___x_3559_, 8);
v_snapshotTasks_3569_ = lean_ctor_get(v___x_3559_, 9);
v_isSharedCheck_3599_ = !lean_is_exclusive(v___x_3559_);
if (v_isSharedCheck_3599_ == 0)
{
v___x_3571_ = v___x_3559_;
v_isShared_3572_ = v_isSharedCheck_3599_;
goto v_resetjp_3570_;
}
else
{
lean_inc(v_snapshotTasks_3569_);
lean_inc(v_infoState_3568_);
lean_inc(v_messages_3567_);
lean_inc(v_recordedDeps_3566_);
lean_inc(v_cache_3565_);
lean_inc(v_traceState_3560_);
lean_inc(v_auxDeclNGen_3564_);
lean_inc(v_ngen_3563_);
lean_inc(v_nextMacroScope_3562_);
lean_inc(v_env_3561_);
lean_dec(v___x_3559_);
v___x_3571_ = lean_box(0);
v_isShared_3572_ = v_isSharedCheck_3599_;
goto v_resetjp_3570_;
}
v_resetjp_3570_:
{
uint64_t v_tid_3573_; lean_object* v_traces_3574_; lean_object* v___x_3576_; uint8_t v_isShared_3577_; uint8_t v_isSharedCheck_3598_; 
v_tid_3573_ = lean_ctor_get_uint64(v_traceState_3560_, sizeof(void*)*1);
v_traces_3574_ = lean_ctor_get(v_traceState_3560_, 0);
v_isSharedCheck_3598_ = !lean_is_exclusive(v_traceState_3560_);
if (v_isSharedCheck_3598_ == 0)
{
v___x_3576_ = v_traceState_3560_;
v_isShared_3577_ = v_isSharedCheck_3598_;
goto v_resetjp_3575_;
}
else
{
lean_inc(v_traces_3574_);
lean_dec(v_traceState_3560_);
v___x_3576_ = lean_box(0);
v_isShared_3577_ = v_isSharedCheck_3598_;
goto v_resetjp_3575_;
}
v_resetjp_3575_:
{
lean_object* v___x_3578_; lean_object* v___x_3579_; double v___x_3580_; uint8_t v___x_3581_; lean_object* v___x_3582_; lean_object* v___x_3583_; lean_object* v___x_3584_; lean_object* v___x_3585_; lean_object* v___x_3586_; lean_object* v___x_3587_; lean_object* v___x_3589_; 
v___x_3578_ = lean_box(0);
v___x_3579_ = lean_box(0);
v___x_3580_ = lean_float_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__0, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2___closed__0);
v___x_3581_ = 0;
v___x_3582_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11___closed__0));
v___x_3583_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_3583_, 0, v_cls_3548_);
lean_ctor_set(v___x_3583_, 1, v___x_3579_);
lean_ctor_set(v___x_3583_, 2, v___x_3582_);
lean_ctor_set_float(v___x_3583_, sizeof(void*)*3, v___x_3580_);
lean_ctor_set_float(v___x_3583_, sizeof(void*)*3 + 8, v___x_3580_);
lean_ctor_set_uint8(v___x_3583_, sizeof(void*)*3 + 16, v___x_3581_);
v___x_3584_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0___closed__0));
v___x_3585_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v___x_3585_, 0, v___x_3583_);
lean_ctor_set(v___x_3585_, 1, v_a_3555_);
lean_ctor_set(v___x_3585_, 2, v___x_3584_);
lean_inc(v_ref_3553_);
v___x_3586_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3586_, 0, v_ref_3553_);
lean_ctor_set(v___x_3586_, 1, v___x_3585_);
v___x_3587_ = l_Lean_PersistentArray_push___redArg(v_traces_3574_, v___x_3586_);
if (v_isShared_3577_ == 0)
{
lean_ctor_set(v___x_3576_, 0, v___x_3587_);
v___x_3589_ = v___x_3576_;
goto v_reusejp_3588_;
}
else
{
lean_object* v_reuseFailAlloc_3597_; 
v_reuseFailAlloc_3597_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_3597_, 0, v___x_3587_);
lean_ctor_set_uint64(v_reuseFailAlloc_3597_, sizeof(void*)*1, v_tid_3573_);
v___x_3589_ = v_reuseFailAlloc_3597_;
goto v_reusejp_3588_;
}
v_reusejp_3588_:
{
lean_object* v___x_3591_; 
if (v_isShared_3572_ == 0)
{
lean_ctor_set(v___x_3571_, 4, v___x_3589_);
v___x_3591_ = v___x_3571_;
goto v_reusejp_3590_;
}
else
{
lean_object* v_reuseFailAlloc_3596_; 
v_reuseFailAlloc_3596_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3596_, 0, v_env_3561_);
lean_ctor_set(v_reuseFailAlloc_3596_, 1, v_nextMacroScope_3562_);
lean_ctor_set(v_reuseFailAlloc_3596_, 2, v_ngen_3563_);
lean_ctor_set(v_reuseFailAlloc_3596_, 3, v_auxDeclNGen_3564_);
lean_ctor_set(v_reuseFailAlloc_3596_, 4, v___x_3589_);
lean_ctor_set(v_reuseFailAlloc_3596_, 5, v_cache_3565_);
lean_ctor_set(v_reuseFailAlloc_3596_, 6, v_recordedDeps_3566_);
lean_ctor_set(v_reuseFailAlloc_3596_, 7, v_messages_3567_);
lean_ctor_set(v_reuseFailAlloc_3596_, 8, v_infoState_3568_);
lean_ctor_set(v_reuseFailAlloc_3596_, 9, v_snapshotTasks_3569_);
v___x_3591_ = v_reuseFailAlloc_3596_;
goto v_reusejp_3590_;
}
v_reusejp_3590_:
{
lean_object* v___x_3592_; lean_object* v___x_3594_; 
v___x_3592_ = lean_st_ref_put(v___y_3551_, v___x_3591_);
if (v_isShared_3558_ == 0)
{
lean_ctor_set(v___x_3557_, 0, v___x_3578_);
v___x_3594_ = v___x_3557_;
goto v_reusejp_3593_;
}
else
{
lean_object* v_reuseFailAlloc_3595_; 
v_reuseFailAlloc_3595_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3595_, 0, v___x_3578_);
v___x_3594_ = v_reuseFailAlloc_3595_;
goto v_reusejp_3593_;
}
v_reusejp_3593_:
{
return v___x_3594_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0___boxed(lean_object* v_cls_3601_, lean_object* v_msg_3602_, lean_object* v___y_3603_, lean_object* v___y_3604_, lean_object* v___y_3605_){
_start:
{
lean_object* v_res_3606_; 
v_res_3606_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_3601_, v_msg_3602_, v___y_3603_, v___y_3604_);
lean_dec(v___y_3604_);
lean_dec_ref(v___y_3603_);
return v_res_3606_;
}
}
static lean_object* _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4___closed__1(void){
_start:
{
lean_object* v___x_3608_; lean_object* v___x_3609_; 
v___x_3608_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4___closed__0));
v___x_3609_ = l_Lean_stringToMessageData(v___x_3608_);
return v___x_3609_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4(lean_object* v_decl_3610_, lean_object* v_cls_3611_, lean_object* v_x_3612_, lean_object* v___y_3613_, lean_object* v___y_3614_){
_start:
{
lean_object* v_toCold_3616_; lean_object* v_options_3617_; uint8_t v_hasTrace_3618_; 
v_toCold_3616_ = lean_ctor_get(v___y_3613_, 0);
v_options_3617_ = lean_ctor_get(v_toCold_3616_, 2);
v_hasTrace_3618_ = lean_ctor_get_uint8(v_options_3617_, sizeof(void*)*1);
if (v_hasTrace_3618_ == 0)
{
lean_object* v___x_3619_; 
lean_dec(v_cls_3611_);
v___x_3619_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_3610_, v___y_3613_, v___y_3614_);
return v___x_3619_;
}
else
{
lean_object* v_inheritedTraceOptions_3620_; lean_object* v___x_3621_; lean_object* v___x_3622_; uint8_t v___x_3623_; 
v_inheritedTraceOptions_3620_ = lean_ctor_get(v_toCold_3616_, 11);
v___x_3621_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0));
lean_inc(v_cls_3611_);
v___x_3622_ = l_Lean_Name_append(v___x_3621_, v_cls_3611_);
v___x_3623_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3620_, v_options_3617_, v___x_3622_);
lean_dec(v___x_3622_);
if (v___x_3623_ == 0)
{
lean_object* v___x_3624_; 
lean_dec(v_cls_3611_);
v___x_3624_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_3610_, v___y_3613_, v___y_3614_);
return v___x_3624_;
}
else
{
lean_object* v___x_3625_; lean_object* v___x_3626_; 
v___x_3625_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4___closed__1, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4___closed__1_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4___closed__1);
v___x_3626_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_3611_, v___x_3625_, v___y_3613_, v___y_3614_);
if (lean_obj_tag(v___x_3626_) == 0)
{
lean_object* v___x_3627_; 
lean_dec_ref_known(v___x_3626_, 1);
v___x_3627_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_3610_, v___y_3613_, v___y_3614_);
return v___x_3627_;
}
else
{
lean_dec(v_decl_3610_);
return v___x_3626_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4___boxed(lean_object* v_decl_3628_, lean_object* v_cls_3629_, lean_object* v_x_3630_, lean_object* v___y_3631_, lean_object* v___y_3632_, lean_object* v___y_3633_){
_start:
{
lean_object* v_res_3634_; 
v_res_3634_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4(v_decl_3628_, v_cls_3629_, v_x_3630_, v___y_3631_, v___y_3632_);
lean_dec(v___y_3632_);
lean_dec_ref(v___y_3631_);
lean_dec(v_x_3630_);
return v_res_3634_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3___redArg(lean_object* v_opt_3635_, lean_object* v___y_3636_){
_start:
{
lean_object* v___x_3638_; uint8_t v___x_3639_; lean_object* v___x_3640_; lean_object* v___x_3641_; 
v___x_3638_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_3636_);
v___x_3639_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v___x_3638_, v_opt_3635_);
lean_dec_ref(v___x_3638_);
v___x_3640_ = lean_box(v___x_3639_);
v___x_3641_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3641_, 0, v___x_3640_);
return v___x_3641_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3___redArg___boxed(lean_object* v_opt_3642_, lean_object* v___y_3643_, lean_object* v___y_3644_){
_start:
{
lean_object* v_res_3645_; 
v_res_3645_ = l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3___redArg(v_opt_3642_, v___y_3643_);
lean_dec_ref(v___y_3643_);
lean_dec_ref(v_opt_3642_);
return v_res_3645_;
}
}
LEAN_EXPORT uint8_t l_List_all___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__2(lean_object* v_x_3646_){
_start:
{
if (lean_obj_tag(v_x_3646_) == 0)
{
uint8_t v___x_3647_; 
v___x_3647_ = 1;
return v___x_3647_;
}
else
{
lean_object* v_head_3648_; lean_object* v_tail_3649_; uint8_t v___x_3650_; 
v_head_3648_ = lean_ctor_get(v_x_3646_, 0);
v_tail_3649_ = lean_ctor_get(v_x_3646_, 1);
v___x_3650_ = l_Lean_isPrivateName(v_head_3648_);
if (v___x_3650_ == 0)
{
return v___x_3650_;
}
else
{
v_x_3646_ = v_tail_3649_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_all___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__2___boxed(lean_object* v_x_3652_){
_start:
{
uint8_t v_res_3653_; lean_object* v_r_3654_; 
v_res_3653_ = l_List_all___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__2(v_x_3652_);
lean_dec(v_x_3652_);
v_r_3654_ = lean_box(v_res_3653_);
return v_r_3654_;
}
}
static lean_object* _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3(void){
_start:
{
lean_object* v___x_3660_; lean_object* v___x_3661_; 
v___x_3660_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__2));
v___x_3661_ = l_Lean_stringToMessageData(v___x_3660_);
return v___x_3661_;
}
}
static lean_object* _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5(void){
_start:
{
lean_object* v___x_3663_; lean_object* v___x_3664_; 
v___x_3663_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__4));
v___x_3664_ = l_Lean_stringToMessageData(v___x_3663_);
return v___x_3664_;
}
}
static lean_object* _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7(void){
_start:
{
lean_object* v___x_3666_; lean_object* v___x_3667_; 
v___x_3666_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__6));
v___x_3667_ = l_Lean_stringToMessageData(v___x_3666_);
return v___x_3667_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9(lean_object* v_decl_3668_, uint8_t v_hasTrace_3669_, uint8_t v___x_3670_, lean_object* v_cls_3671_, lean_object* v___x_3672_, lean_object* v___x_3673_, lean_object* v_____x_3674_, lean_object* v_exportedInfo_x3f_3675_, lean_object* v___y_3676_, lean_object* v___y_3677_){
_start:
{
lean_object* v___y_3680_; lean_object* v___y_3681_; lean_object* v_a_3682_; lean_object* v___y_3693_; lean_object* v___y_3694_; lean_object* v___y_3695_; lean_object* v___y_3696_; lean_object* v___y_3697_; lean_object* v___y_3698_; lean_object* v___y_3699_; lean_object* v___y_3700_; lean_object* v___y_3701_; lean_object* v___y_3702_; lean_object* v___y_3703_; lean_object* v_snd_3774_; lean_object* v_fst_3775_; lean_object* v___x_3777_; uint8_t v_isShared_3778_; uint8_t v_isSharedCheck_3906_; 
v_snd_3774_ = lean_ctor_get(v_____x_3674_, 1);
v_fst_3775_ = lean_ctor_get(v_____x_3674_, 0);
v_isSharedCheck_3906_ = !lean_is_exclusive(v_____x_3674_);
if (v_isSharedCheck_3906_ == 0)
{
v___x_3777_ = v_____x_3674_;
v_isShared_3778_ = v_isSharedCheck_3906_;
goto v_resetjp_3776_;
}
else
{
lean_inc(v_snd_3774_);
lean_inc(v_fst_3775_);
lean_dec(v_____x_3674_);
v___x_3777_ = lean_box(0);
v_isShared_3778_ = v_isSharedCheck_3906_;
goto v_resetjp_3776_;
}
v___jp_3679_:
{
lean_object* v___x_3683_; lean_object* v___x_3685_; uint8_t v_isShared_3686_; uint8_t v_isSharedCheck_3690_; 
v___x_3683_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_3681_, v___y_3680_);
v_isSharedCheck_3690_ = !lean_is_exclusive(v___x_3683_);
if (v_isSharedCheck_3690_ == 0)
{
lean_object* v_unused_3691_; 
v_unused_3691_ = lean_ctor_get(v___x_3683_, 0);
lean_dec(v_unused_3691_);
v___x_3685_ = v___x_3683_;
v_isShared_3686_ = v_isSharedCheck_3690_;
goto v_resetjp_3684_;
}
else
{
lean_dec(v___x_3683_);
v___x_3685_ = lean_box(0);
v_isShared_3686_ = v_isSharedCheck_3690_;
goto v_resetjp_3684_;
}
v_resetjp_3684_:
{
lean_object* v___x_3688_; 
if (v_isShared_3686_ == 0)
{
lean_ctor_set_tag(v___x_3685_, 1);
lean_ctor_set(v___x_3685_, 0, v_a_3682_);
v___x_3688_ = v___x_3685_;
goto v_reusejp_3687_;
}
else
{
lean_object* v_reuseFailAlloc_3689_; 
v_reuseFailAlloc_3689_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3689_, 0, v_a_3682_);
v___x_3688_ = v_reuseFailAlloc_3689_;
goto v_reusejp_3687_;
}
v_reusejp_3687_:
{
return v___x_3688_;
}
}
}
v___jp_3692_:
{
lean_object* v___x_3704_; 
lean_inc_ref(v___y_3699_);
v___x_3704_ = l_Lean_Environment_AddConstAsyncResult_commitConst(v___y_3702_, v___y_3699_, v___y_3698_, v___y_3703_);
if (lean_obj_tag(v___x_3704_) == 0)
{
lean_object* v___x_3705_; lean_object* v___x_3707_; uint8_t v_isShared_3708_; uint8_t v_isSharedCheck_3760_; 
lean_dec_ref_known(v___x_3704_, 1);
lean_dec(v___y_3700_);
lean_inc_ref(v___y_3693_);
v___x_3705_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_3693_, v___y_3694_);
v_isSharedCheck_3760_ = !lean_is_exclusive(v___x_3705_);
if (v_isSharedCheck_3760_ == 0)
{
lean_object* v_unused_3761_; 
v_unused_3761_ = lean_ctor_get(v___x_3705_, 0);
lean_dec(v_unused_3761_);
v___x_3707_ = v___x_3705_;
v_isShared_3708_ = v_isSharedCheck_3760_;
goto v_resetjp_3706_;
}
else
{
lean_dec(v___x_3705_);
v___x_3707_ = lean_box(0);
v_isShared_3708_ = v_isSharedCheck_3760_;
goto v_resetjp_3706_;
}
v_resetjp_3706_:
{
lean_object* v___x_3709_; lean_object* v___x_3710_; uint8_t v___x_3711_; 
v___x_3709_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_3701_);
v___x_3710_ = l_Lean_Elab_async;
v___x_3711_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v___x_3709_, v___x_3710_);
lean_dec_ref(v___x_3709_);
if (v___x_3711_ == 0)
{
lean_object* v___x_3712_; lean_object* v_r_3713_; 
lean_del_object(v___x_3707_);
lean_dec_ref(v___y_3697_);
lean_dec_ref(v___y_3695_);
v___x_3712_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_3699_, v___y_3694_);
lean_dec_ref(v___x_3712_);
v_r_3713_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_3668_, v___y_3701_, v___y_3694_);
if (lean_obj_tag(v_r_3713_) == 0)
{
lean_object* v_a_3714_; lean_object* v___x_3716_; uint8_t v_isShared_3717_; uint8_t v_isSharedCheck_3732_; 
v_a_3714_ = lean_ctor_get(v_r_3713_, 0);
v_isSharedCheck_3732_ = !lean_is_exclusive(v_r_3713_);
if (v_isSharedCheck_3732_ == 0)
{
v___x_3716_ = v_r_3713_;
v_isShared_3717_ = v_isSharedCheck_3732_;
goto v_resetjp_3715_;
}
else
{
lean_inc(v_a_3714_);
lean_dec(v_r_3713_);
v___x_3716_ = lean_box(0);
v_isShared_3717_ = v_isSharedCheck_3732_;
goto v_resetjp_3715_;
}
v_resetjp_3715_:
{
lean_object* v___x_3719_; 
lean_inc(v_a_3714_);
if (v_isShared_3717_ == 0)
{
lean_ctor_set_tag(v___x_3716_, 1);
v___x_3719_ = v___x_3716_;
goto v_reusejp_3718_;
}
else
{
lean_object* v_reuseFailAlloc_3731_; 
v_reuseFailAlloc_3731_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3731_, 0, v_a_3714_);
v___x_3719_ = v_reuseFailAlloc_3731_;
goto v_reusejp_3718_;
}
v_reusejp_3718_:
{
lean_object* v___x_3720_; 
v___x_3720_ = lean_apply_2(v___y_3696_, v___x_3719_, lean_box(0));
if (lean_obj_tag(v___x_3720_) == 0)
{
lean_object* v___x_3721_; lean_object* v___x_3723_; uint8_t v_isShared_3724_; uint8_t v_isSharedCheck_3728_; 
lean_dec_ref_known(v___x_3720_, 1);
v___x_3721_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_3693_, v___y_3694_);
v_isSharedCheck_3728_ = !lean_is_exclusive(v___x_3721_);
if (v_isSharedCheck_3728_ == 0)
{
lean_object* v_unused_3729_; 
v_unused_3729_ = lean_ctor_get(v___x_3721_, 0);
lean_dec(v_unused_3729_);
v___x_3723_ = v___x_3721_;
v_isShared_3724_ = v_isSharedCheck_3728_;
goto v_resetjp_3722_;
}
else
{
lean_dec(v___x_3721_);
v___x_3723_ = lean_box(0);
v_isShared_3724_ = v_isSharedCheck_3728_;
goto v_resetjp_3722_;
}
v_resetjp_3722_:
{
lean_object* v___x_3726_; 
if (v_isShared_3724_ == 0)
{
lean_ctor_set(v___x_3723_, 0, v_a_3714_);
v___x_3726_ = v___x_3723_;
goto v_reusejp_3725_;
}
else
{
lean_object* v_reuseFailAlloc_3727_; 
v_reuseFailAlloc_3727_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3727_, 0, v_a_3714_);
v___x_3726_ = v_reuseFailAlloc_3727_;
goto v_reusejp_3725_;
}
v_reusejp_3725_:
{
return v___x_3726_;
}
}
}
else
{
lean_object* v_a_3730_; 
lean_dec(v_a_3714_);
v_a_3730_ = lean_ctor_get(v___x_3720_, 0);
lean_inc(v_a_3730_);
lean_dec_ref_known(v___x_3720_, 1);
v___y_3680_ = v___y_3694_;
v___y_3681_ = v___y_3693_;
v_a_3682_ = v_a_3730_;
goto v___jp_3679_;
}
}
}
}
else
{
lean_object* v_a_3733_; lean_object* v___x_3734_; lean_object* v___x_3735_; 
v_a_3733_ = lean_ctor_get(v_r_3713_, 0);
lean_inc(v_a_3733_);
lean_dec_ref_known(v_r_3713_, 1);
v___x_3734_ = lean_box(0);
v___x_3735_ = lean_apply_2(v___y_3696_, v___x_3734_, lean_box(0));
if (lean_obj_tag(v___x_3735_) == 0)
{
lean_dec_ref_known(v___x_3735_, 1);
v___y_3680_ = v___y_3694_;
v___y_3681_ = v___y_3693_;
v_a_3682_ = v_a_3733_;
goto v___jp_3679_;
}
else
{
lean_object* v_a_3736_; 
lean_dec(v_a_3733_);
v_a_3736_ = lean_ctor_get(v___x_3735_, 0);
lean_inc(v_a_3736_);
lean_dec_ref_known(v___x_3735_, 1);
v___y_3680_ = v___y_3694_;
v___y_3681_ = v___y_3693_;
v_a_3682_ = v_a_3736_;
goto v___jp_3679_;
}
}
}
else
{
lean_object* v___x_3737_; lean_object* v___x_3739_; 
lean_dec_ref(v___y_3699_);
lean_dec_ref(v___y_3696_);
lean_dec_ref(v___y_3693_);
lean_dec(v_decl_3668_);
v___x_3737_ = l_IO_CancelToken_new();
if (v_isShared_3708_ == 0)
{
lean_ctor_set_tag(v___x_3707_, 1);
lean_ctor_set(v___x_3707_, 0, v___x_3737_);
v___x_3739_ = v___x_3707_;
goto v_reusejp_3738_;
}
else
{
lean_object* v_reuseFailAlloc_3759_; 
v_reuseFailAlloc_3759_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3759_, 0, v___x_3737_);
v___x_3739_ = v_reuseFailAlloc_3759_;
goto v_reusejp_3738_;
}
v_reusejp_3738_:
{
lean_object* v___x_3740_; lean_object* v___x_3741_; lean_object* v___x_3742_; lean_object* v___x_3743_; 
v___x_3740_ = lean_unsigned_to_nat(0u);
v___x_3741_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__1));
v___x_3742_ = l_Lean_Name_toString(v___x_3741_, v_hasTrace_3669_);
lean_inc_ref(v___x_3739_);
v___x_3743_ = l_Lean_Core_wrapAsyncAsSnapshot___redArg(v___y_3697_, v___x_3739_, v___x_3742_, v___y_3701_, v___y_3694_);
if (lean_obj_tag(v___x_3743_) == 0)
{
lean_object* v_a_3744_; lean_object* v_checked_3745_; lean_object* v___x_3746_; lean_object* v___x_3747_; lean_object* v___x_3748_; lean_object* v___x_3749_; lean_object* v___x_3750_; 
v_a_3744_ = lean_ctor_get(v___x_3743_, 0);
lean_inc(v_a_3744_);
lean_dec_ref_known(v___x_3743_, 1);
v_checked_3745_ = lean_ctor_get(v___y_3695_, 2);
lean_inc_ref(v_checked_3745_);
lean_dec_ref(v___y_3695_);
v___x_3746_ = lean_io_map_task(v_a_3744_, v_checked_3745_, v___x_3740_, v___x_3670_);
v___x_3747_ = lean_box(0);
v___x_3748_ = lean_box(2);
v___x_3749_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3749_, 0, v___x_3747_);
lean_ctor_set(v___x_3749_, 1, v___x_3748_);
lean_ctor_set(v___x_3749_, 2, v___x_3739_);
lean_ctor_set(v___x_3749_, 3, v___x_3746_);
v___x_3750_ = l_Lean_Core_logSnapshotTask___redArg(v___x_3749_, v___y_3694_);
return v___x_3750_;
}
else
{
lean_object* v_a_3751_; lean_object* v___x_3753_; uint8_t v_isShared_3754_; uint8_t v_isSharedCheck_3758_; 
lean_dec_ref(v___x_3739_);
lean_dec_ref(v___y_3695_);
v_a_3751_ = lean_ctor_get(v___x_3743_, 0);
v_isSharedCheck_3758_ = !lean_is_exclusive(v___x_3743_);
if (v_isSharedCheck_3758_ == 0)
{
v___x_3753_ = v___x_3743_;
v_isShared_3754_ = v_isSharedCheck_3758_;
goto v_resetjp_3752_;
}
else
{
lean_inc(v_a_3751_);
lean_dec(v___x_3743_);
v___x_3753_ = lean_box(0);
v_isShared_3754_ = v_isSharedCheck_3758_;
goto v_resetjp_3752_;
}
v_resetjp_3752_:
{
lean_object* v___x_3756_; 
if (v_isShared_3754_ == 0)
{
v___x_3756_ = v___x_3753_;
goto v_reusejp_3755_;
}
else
{
lean_object* v_reuseFailAlloc_3757_; 
v_reuseFailAlloc_3757_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3757_, 0, v_a_3751_);
v___x_3756_ = v_reuseFailAlloc_3757_;
goto v_reusejp_3755_;
}
v_reusejp_3755_:
{
return v___x_3756_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_3762_; lean_object* v___x_3764_; uint8_t v_isShared_3765_; uint8_t v_isSharedCheck_3773_; 
lean_dec_ref(v___y_3699_);
lean_dec_ref(v___y_3697_);
lean_dec_ref(v___y_3696_);
lean_dec_ref(v___y_3695_);
lean_dec_ref(v___y_3693_);
lean_dec(v_decl_3668_);
v_a_3762_ = lean_ctor_get(v___x_3704_, 0);
v_isSharedCheck_3773_ = !lean_is_exclusive(v___x_3704_);
if (v_isSharedCheck_3773_ == 0)
{
v___x_3764_ = v___x_3704_;
v_isShared_3765_ = v_isSharedCheck_3773_;
goto v_resetjp_3763_;
}
else
{
lean_inc(v_a_3762_);
lean_dec(v___x_3704_);
v___x_3764_ = lean_box(0);
v_isShared_3765_ = v_isSharedCheck_3773_;
goto v_resetjp_3763_;
}
v_resetjp_3763_:
{
lean_object* v___x_3766_; lean_object* v___x_3767_; lean_object* v___x_3768_; lean_object* v___x_3769_; lean_object* v___x_3771_; 
v___x_3766_ = lean_io_error_to_string(v_a_3762_);
v___x_3767_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3767_, 0, v___x_3766_);
v___x_3768_ = l_Lean_MessageData_ofFormat(v___x_3767_);
v___x_3769_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3769_, 0, v___y_3700_);
lean_ctor_set(v___x_3769_, 1, v___x_3768_);
if (v_isShared_3765_ == 0)
{
lean_ctor_set(v___x_3764_, 0, v___x_3769_);
v___x_3771_ = v___x_3764_;
goto v_reusejp_3770_;
}
else
{
lean_object* v_reuseFailAlloc_3772_; 
v_reuseFailAlloc_3772_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3772_, 0, v___x_3769_);
v___x_3771_ = v_reuseFailAlloc_3772_;
goto v_reusejp_3770_;
}
v_reusejp_3770_:
{
return v___x_3771_;
}
}
}
}
v_resetjp_3776_:
{
lean_object* v_fst_3779_; lean_object* v_snd_3780_; lean_object* v___x_3782_; uint8_t v_isShared_3783_; uint8_t v_isSharedCheck_3905_; 
v_fst_3779_ = lean_ctor_get(v_snd_3774_, 0);
v_snd_3780_ = lean_ctor_get(v_snd_3774_, 1);
v_isSharedCheck_3905_ = !lean_is_exclusive(v_snd_3774_);
if (v_isSharedCheck_3905_ == 0)
{
v___x_3782_ = v_snd_3774_;
v_isShared_3783_ = v_isSharedCheck_3905_;
goto v_resetjp_3781_;
}
else
{
lean_inc(v_snd_3780_);
lean_inc(v_fst_3779_);
lean_dec(v_snd_3774_);
v___x_3782_ = lean_box(0);
v_isShared_3783_ = v_isSharedCheck_3905_;
goto v_resetjp_3781_;
}
v_resetjp_3781_:
{
lean_object* v___y_3785_; lean_object* v___y_3786_; lean_object* v___y_3787_; lean_object* v___y_3788_; lean_object* v___y_3789_; lean_object* v_exportedInfo_x3f_3814_; lean_object* v___y_3815_; lean_object* v___y_3816_; lean_object* v___y_3826_; lean_object* v___y_3827_; lean_object* v___y_3830_; lean_object* v___y_3831_; lean_object* v___y_3834_; lean_object* v___y_3835_; lean_object* v___x_3895_; lean_object* v_env_3896_; uint8_t v___x_3897_; 
v___x_3895_ = lean_st_ref_get(v___y_3677_);
v_env_3896_ = lean_ctor_get(v___x_3895_, 0);
lean_inc_ref(v_env_3896_);
lean_dec(v___x_3895_);
v___x_3897_ = l_Lean_Environment_containsOnBranch(v_env_3896_, v_fst_3775_);
lean_dec_ref(v_env_3896_);
if (v___x_3897_ == 0)
{
lean_del_object(v___x_3777_);
v___y_3834_ = v___y_3676_;
v___y_3835_ = v___y_3677_;
goto v___jp_3833_;
}
else
{
lean_object* v___x_3898_; lean_object* v_env_3899_; lean_object* v___x_3900_; lean_object* v___x_3902_; 
lean_del_object(v___x_3782_);
lean_dec(v_snd_3780_);
lean_dec(v_fst_3779_);
lean_dec(v_exportedInfo_x3f_3675_);
lean_dec(v___x_3673_);
lean_dec_ref(v___x_3672_);
lean_dec(v_cls_3671_);
lean_dec(v_decl_3668_);
v___x_3898_ = lean_st_ref_get(v___y_3677_);
v_env_3899_ = lean_ctor_get(v___x_3898_, 0);
lean_inc_ref(v_env_3899_);
lean_dec(v___x_3898_);
v___x_3900_ = lean_elab_environment_to_kernel_env(v_env_3899_);
lean_dec_ref(v_env_3899_);
if (v_isShared_3778_ == 0)
{
lean_ctor_set_tag(v___x_3777_, 1);
lean_ctor_set(v___x_3777_, 1, v_fst_3775_);
lean_ctor_set(v___x_3777_, 0, v___x_3900_);
v___x_3902_ = v___x_3777_;
goto v_reusejp_3901_;
}
else
{
lean_object* v_reuseFailAlloc_3904_; 
v_reuseFailAlloc_3904_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3904_, 0, v___x_3900_);
lean_ctor_set(v_reuseFailAlloc_3904_, 1, v_fst_3775_);
v___x_3902_ = v_reuseFailAlloc_3904_;
goto v_reusejp_3901_;
}
v_reusejp_3901_:
{
lean_object* v___x_3903_; 
v___x_3903_ = l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0___redArg(v___x_3902_, v___y_3676_, v___y_3677_);
return v___x_3903_;
}
}
v___jp_3784_:
{
lean_object* v_ref_3790_; uint8_t v___x_3791_; lean_object* v___x_3792_; 
v_ref_3790_ = lean_ctor_get(v___y_3785_, 2);
v___x_3791_ = lean_unbox(v_snd_3780_);
lean_dec(v_snd_3780_);
lean_inc_ref(v___y_3788_);
v___x_3792_ = l_Lean_Environment_addConstAsync(v___y_3788_, v_fst_3775_, v___x_3791_, v___y_3789_, v___x_3670_, v_hasTrace_3669_);
if (lean_obj_tag(v___x_3792_) == 0)
{
lean_object* v_a_3793_; lean_object* v_mainEnv_3794_; lean_object* v_asyncEnv_3795_; lean_object* v___f_3796_; lean_object* v___f_3797_; lean_object* v___x_3798_; 
lean_del_object(v___x_3782_);
v_a_3793_ = lean_ctor_get(v___x_3792_, 0);
lean_inc_n(v_a_3793_, 3);
lean_dec_ref_known(v___x_3792_, 1);
v_mainEnv_3794_ = lean_ctor_get(v_a_3793_, 0);
lean_inc_ref(v_mainEnv_3794_);
v_asyncEnv_3795_ = lean_ctor_get(v_a_3793_, 1);
lean_inc_ref_n(v_asyncEnv_3795_, 2);
lean_inc(v_ref_3790_);
lean_inc(v___y_3787_);
v___f_3796_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__0___boxed), 5, 3);
lean_closure_set(v___f_3796_, 0, v___y_3787_);
lean_closure_set(v___f_3796_, 1, v_a_3793_);
lean_closure_set(v___f_3796_, 2, v_ref_3790_);
lean_inc(v_decl_3668_);
v___f_3797_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__2___boxed), 7, 3);
lean_closure_set(v___f_3797_, 0, v_a_3793_);
lean_closure_set(v___f_3797_, 1, v_asyncEnv_3795_);
lean_closure_set(v___f_3797_, 2, v_decl_3668_);
v___x_3798_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3798_, 0, v_fst_3779_);
if (lean_obj_tag(v___y_3786_) == 0)
{
lean_inc(v_ref_3790_);
lean_inc_ref(v___x_3798_);
v___y_3693_ = v_mainEnv_3794_;
v___y_3694_ = v___y_3787_;
v___y_3695_ = v___y_3788_;
v___y_3696_ = v___f_3796_;
v___y_3697_ = v___f_3797_;
v___y_3698_ = v___x_3798_;
v___y_3699_ = v_asyncEnv_3795_;
v___y_3700_ = v_ref_3790_;
v___y_3701_ = v___y_3785_;
v___y_3702_ = v_a_3793_;
v___y_3703_ = v___x_3798_;
goto v___jp_3692_;
}
else
{
lean_inc(v_ref_3790_);
v___y_3693_ = v_mainEnv_3794_;
v___y_3694_ = v___y_3787_;
v___y_3695_ = v___y_3788_;
v___y_3696_ = v___f_3796_;
v___y_3697_ = v___f_3797_;
v___y_3698_ = v___x_3798_;
v___y_3699_ = v_asyncEnv_3795_;
v___y_3700_ = v_ref_3790_;
v___y_3701_ = v___y_3785_;
v___y_3702_ = v_a_3793_;
v___y_3703_ = v___y_3786_;
goto v___jp_3692_;
}
}
else
{
lean_object* v_a_3799_; lean_object* v___x_3801_; uint8_t v_isShared_3802_; uint8_t v_isSharedCheck_3812_; 
lean_dec_ref(v___y_3788_);
lean_dec(v___y_3786_);
lean_dec(v_fst_3779_);
lean_dec(v_decl_3668_);
v_a_3799_ = lean_ctor_get(v___x_3792_, 0);
v_isSharedCheck_3812_ = !lean_is_exclusive(v___x_3792_);
if (v_isSharedCheck_3812_ == 0)
{
v___x_3801_ = v___x_3792_;
v_isShared_3802_ = v_isSharedCheck_3812_;
goto v_resetjp_3800_;
}
else
{
lean_inc(v_a_3799_);
lean_dec(v___x_3792_);
v___x_3801_ = lean_box(0);
v_isShared_3802_ = v_isSharedCheck_3812_;
goto v_resetjp_3800_;
}
v_resetjp_3800_:
{
lean_object* v___x_3803_; lean_object* v___x_3804_; lean_object* v___x_3805_; lean_object* v___x_3807_; 
v___x_3803_ = lean_io_error_to_string(v_a_3799_);
v___x_3804_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3804_, 0, v___x_3803_);
v___x_3805_ = l_Lean_MessageData_ofFormat(v___x_3804_);
lean_inc(v_ref_3790_);
if (v_isShared_3783_ == 0)
{
lean_ctor_set(v___x_3782_, 1, v___x_3805_);
lean_ctor_set(v___x_3782_, 0, v_ref_3790_);
v___x_3807_ = v___x_3782_;
goto v_reusejp_3806_;
}
else
{
lean_object* v_reuseFailAlloc_3811_; 
v_reuseFailAlloc_3811_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3811_, 0, v_ref_3790_);
lean_ctor_set(v_reuseFailAlloc_3811_, 1, v___x_3805_);
v___x_3807_ = v_reuseFailAlloc_3811_;
goto v_reusejp_3806_;
}
v_reusejp_3806_:
{
lean_object* v___x_3809_; 
if (v_isShared_3802_ == 0)
{
lean_ctor_set(v___x_3801_, 0, v___x_3807_);
v___x_3809_ = v___x_3801_;
goto v_reusejp_3808_;
}
else
{
lean_object* v_reuseFailAlloc_3810_; 
v_reuseFailAlloc_3810_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3810_, 0, v___x_3807_);
v___x_3809_ = v_reuseFailAlloc_3810_;
goto v_reusejp_3808_;
}
v_reusejp_3808_:
{
return v___x_3809_;
}
}
}
}
}
v___jp_3813_:
{
lean_object* v___x_3817_; 
v___x_3817_ = lean_st_ref_get(v___y_3816_);
if (lean_obj_tag(v_exportedInfo_x3f_3814_) == 0)
{
lean_object* v_env_3818_; lean_object* v___x_3819_; 
v_env_3818_ = lean_ctor_get(v___x_3817_, 0);
lean_inc_ref(v_env_3818_);
lean_dec(v___x_3817_);
v___x_3819_ = lean_box(0);
v___y_3785_ = v___y_3815_;
v___y_3786_ = v_exportedInfo_x3f_3814_;
v___y_3787_ = v___y_3816_;
v___y_3788_ = v_env_3818_;
v___y_3789_ = v___x_3819_;
goto v___jp_3784_;
}
else
{
lean_object* v_env_3820_; lean_object* v_val_3821_; uint8_t v___x_3822_; lean_object* v___x_3823_; lean_object* v___x_3824_; 
v_env_3820_ = lean_ctor_get(v___x_3817_, 0);
lean_inc_ref(v_env_3820_);
lean_dec(v___x_3817_);
v_val_3821_ = lean_ctor_get(v_exportedInfo_x3f_3814_, 0);
v___x_3822_ = l_Lean_ConstantKind_ofConstantInfo(v_val_3821_);
v___x_3823_ = lean_box(v___x_3822_);
v___x_3824_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3824_, 0, v___x_3823_);
v___y_3785_ = v___y_3815_;
v___y_3786_ = v_exportedInfo_x3f_3814_;
v___y_3787_ = v___y_3816_;
v___y_3788_ = v_env_3820_;
v___y_3789_ = v___x_3824_;
goto v___jp_3784_;
}
}
v___jp_3825_:
{
lean_object* v___x_3828_; 
lean_inc(v_fst_3779_);
v___x_3828_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3828_, 0, v_fst_3779_);
v_exportedInfo_x3f_3814_ = v___x_3828_;
v___y_3815_ = v___y_3826_;
v___y_3816_ = v___y_3827_;
goto v___jp_3813_;
}
v___jp_3829_:
{
lean_object* v___x_3832_; 
lean_inc(v_fst_3779_);
v___x_3832_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3832_, 0, v_fst_3779_);
v_exportedInfo_x3f_3814_ = v___x_3832_;
v___y_3815_ = v___y_3830_;
v___y_3816_ = v___y_3831_;
goto v___jp_3813_;
}
v___jp_3833_:
{
lean_object* v___x_3836_; uint8_t v___x_3837_; 
lean_inc(v_decl_3668_);
v___x_3836_ = l_Lean_Declaration_getTopLevelNames(v_decl_3668_);
v___x_3837_ = l_List_all___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__2(v___x_3836_);
lean_dec(v___x_3836_);
if (v___x_3837_ == 0)
{
lean_dec(v___x_3673_);
if (lean_obj_tag(v_exportedInfo_x3f_3675_) == 0)
{
lean_object* v_toCold_3838_; lean_object* v_options_3839_; uint8_t v_hasTrace_3840_; 
lean_dec_ref(v___x_3672_);
v_toCold_3838_ = lean_ctor_get(v___y_3834_, 0);
v_options_3839_ = lean_ctor_get(v_toCold_3838_, 2);
v_hasTrace_3840_ = lean_ctor_get_uint8(v_options_3839_, sizeof(void*)*1);
if (v_hasTrace_3840_ == 0)
{
lean_dec(v_cls_3671_);
v___y_3826_ = v___y_3834_;
v___y_3827_ = v___y_3835_;
goto v___jp_3825_;
}
else
{
lean_object* v_inheritedTraceOptions_3841_; lean_object* v___x_3842_; lean_object* v___x_3843_; uint8_t v___x_3844_; 
v_inheritedTraceOptions_3841_ = lean_ctor_get(v_toCold_3838_, 11);
v___x_3842_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0));
lean_inc(v_cls_3671_);
v___x_3843_ = l_Lean_Name_append(v___x_3842_, v_cls_3671_);
v___x_3844_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3841_, v_options_3839_, v___x_3843_);
lean_dec(v___x_3843_);
if (v___x_3844_ == 0)
{
lean_dec(v_cls_3671_);
v___y_3826_ = v___y_3834_;
v___y_3827_ = v___y_3835_;
goto v___jp_3825_;
}
else
{
lean_object* v___x_3845_; lean_object* v___x_3846_; 
v___x_3845_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3);
v___x_3846_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_3671_, v___x_3845_, v___y_3834_, v___y_3835_);
if (lean_obj_tag(v___x_3846_) == 0)
{
lean_dec_ref_known(v___x_3846_, 1);
v___y_3826_ = v___y_3834_;
v___y_3827_ = v___y_3835_;
goto v___jp_3825_;
}
else
{
lean_del_object(v___x_3782_);
lean_dec(v_snd_3780_);
lean_dec(v_fst_3779_);
lean_dec(v_fst_3775_);
lean_dec(v_decl_3668_);
return v___x_3846_;
}
}
}
}
else
{
lean_object* v___x_3847_; lean_object* v_env_3848_; lean_object* v___x_3849_; lean_object* v___x_3850_; uint8_t v___x_3851_; lean_object* v___x_3852_; 
lean_dec(v_cls_3671_);
v___x_3847_ = lean_st_ref_get(v___y_3835_);
v_env_3848_ = lean_ctor_get(v___x_3847_, 0);
lean_inc_ref(v_env_3848_);
lean_dec(v___x_3847_);
v___x_3849_ = l___private_Lean_OriginalConstKind_0__Lean_privateConstKindsExt;
v___x_3850_ = lean_box(1);
v___x_3851_ = 0;
lean_inc(v_fst_3775_);
v___x_3852_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v___x_3849_, v_env_3848_, v_fst_3775_, v___x_3850_, v___x_3851_);
if (lean_obj_tag(v___x_3852_) == 0)
{
lean_object* v___x_3853_; lean_object* v_env_3854_; lean_object* v_nextMacroScope_3855_; lean_object* v_ngen_3856_; lean_object* v_auxDeclNGen_3857_; lean_object* v_traceState_3858_; lean_object* v_recordedDeps_3859_; lean_object* v_messages_3860_; lean_object* v_infoState_3861_; lean_object* v_snapshotTasks_3862_; lean_object* v___x_3864_; uint8_t v_isShared_3865_; uint8_t v_isSharedCheck_3871_; 
v___x_3853_ = lean_st_ref_take(v___y_3835_);
v_env_3854_ = lean_ctor_get(v___x_3853_, 0);
v_nextMacroScope_3855_ = lean_ctor_get(v___x_3853_, 1);
v_ngen_3856_ = lean_ctor_get(v___x_3853_, 2);
v_auxDeclNGen_3857_ = lean_ctor_get(v___x_3853_, 3);
v_traceState_3858_ = lean_ctor_get(v___x_3853_, 4);
v_recordedDeps_3859_ = lean_ctor_get(v___x_3853_, 6);
v_messages_3860_ = lean_ctor_get(v___x_3853_, 7);
v_infoState_3861_ = lean_ctor_get(v___x_3853_, 8);
v_snapshotTasks_3862_ = lean_ctor_get(v___x_3853_, 9);
v_isSharedCheck_3871_ = !lean_is_exclusive(v___x_3853_);
if (v_isSharedCheck_3871_ == 0)
{
lean_object* v_unused_3872_; 
v_unused_3872_ = lean_ctor_get(v___x_3853_, 5);
lean_dec(v_unused_3872_);
v___x_3864_ = v___x_3853_;
v_isShared_3865_ = v_isSharedCheck_3871_;
goto v_resetjp_3863_;
}
else
{
lean_inc(v_snapshotTasks_3862_);
lean_inc(v_infoState_3861_);
lean_inc(v_messages_3860_);
lean_inc(v_recordedDeps_3859_);
lean_inc(v_traceState_3858_);
lean_inc(v_auxDeclNGen_3857_);
lean_inc(v_ngen_3856_);
lean_inc(v_nextMacroScope_3855_);
lean_inc(v_env_3854_);
lean_dec(v___x_3853_);
v___x_3864_ = lean_box(0);
v_isShared_3865_ = v_isSharedCheck_3871_;
goto v_resetjp_3863_;
}
v_resetjp_3863_:
{
lean_object* v___x_3866_; lean_object* v___x_3868_; 
lean_inc(v_snd_3780_);
lean_inc(v_fst_3775_);
v___x_3866_ = l_Lean_MapDeclarationExtension_insert___redArg(v___x_3849_, v_env_3854_, v_fst_3775_, v_snd_3780_, v___x_3837_);
if (v_isShared_3865_ == 0)
{
lean_ctor_set(v___x_3864_, 5, v___x_3672_);
lean_ctor_set(v___x_3864_, 0, v___x_3866_);
v___x_3868_ = v___x_3864_;
goto v_reusejp_3867_;
}
else
{
lean_object* v_reuseFailAlloc_3870_; 
v_reuseFailAlloc_3870_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3870_, 0, v___x_3866_);
lean_ctor_set(v_reuseFailAlloc_3870_, 1, v_nextMacroScope_3855_);
lean_ctor_set(v_reuseFailAlloc_3870_, 2, v_ngen_3856_);
lean_ctor_set(v_reuseFailAlloc_3870_, 3, v_auxDeclNGen_3857_);
lean_ctor_set(v_reuseFailAlloc_3870_, 4, v_traceState_3858_);
lean_ctor_set(v_reuseFailAlloc_3870_, 5, v___x_3672_);
lean_ctor_set(v_reuseFailAlloc_3870_, 6, v_recordedDeps_3859_);
lean_ctor_set(v_reuseFailAlloc_3870_, 7, v_messages_3860_);
lean_ctor_set(v_reuseFailAlloc_3870_, 8, v_infoState_3861_);
lean_ctor_set(v_reuseFailAlloc_3870_, 9, v_snapshotTasks_3862_);
v___x_3868_ = v_reuseFailAlloc_3870_;
goto v_reusejp_3867_;
}
v_reusejp_3867_:
{
lean_object* v___x_3869_; 
v___x_3869_ = lean_st_ref_put(v___y_3835_, v___x_3868_);
v_exportedInfo_x3f_3814_ = v_exportedInfo_x3f_3675_;
v___y_3815_ = v___y_3834_;
v___y_3816_ = v___y_3835_;
goto v___jp_3813_;
}
}
}
else
{
lean_dec_ref_known(v___x_3852_, 1);
lean_dec_ref(v___x_3672_);
v_exportedInfo_x3f_3814_ = v_exportedInfo_x3f_3675_;
v___y_3815_ = v___y_3834_;
v___y_3816_ = v___y_3835_;
goto v___jp_3813_;
}
}
}
else
{
lean_object* v___x_3873_; lean_object* v___x_3874_; lean_object* v_a_3875_; uint8_t v___x_3876_; 
lean_dec(v_exportedInfo_x3f_3675_);
lean_dec_ref(v___x_3672_);
v___x_3873_ = l_Lean_ResolveName_backward_privateInPublic;
v___x_3874_ = l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3___redArg(v___x_3873_, v___y_3834_);
v_a_3875_ = lean_ctor_get(v___x_3874_, 0);
lean_inc(v_a_3875_);
lean_dec_ref(v___x_3874_);
v___x_3876_ = lean_unbox(v_a_3875_);
lean_dec(v_a_3875_);
if (v___x_3876_ == 0)
{
lean_object* v_toCold_3877_; lean_object* v_options_3878_; uint8_t v_hasTrace_3879_; 
v_toCold_3877_ = lean_ctor_get(v___y_3834_, 0);
v_options_3878_ = lean_ctor_get(v_toCold_3877_, 2);
v_hasTrace_3879_ = lean_ctor_get_uint8(v_options_3878_, sizeof(void*)*1);
if (v_hasTrace_3879_ == 0)
{
lean_dec(v_cls_3671_);
v_exportedInfo_x3f_3814_ = v___x_3673_;
v___y_3815_ = v___y_3834_;
v___y_3816_ = v___y_3835_;
goto v___jp_3813_;
}
else
{
lean_object* v_inheritedTraceOptions_3880_; lean_object* v___x_3881_; lean_object* v___x_3882_; uint8_t v___x_3883_; 
v_inheritedTraceOptions_3880_ = lean_ctor_get(v_toCold_3877_, 11);
v___x_3881_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0));
lean_inc(v_cls_3671_);
v___x_3882_ = l_Lean_Name_append(v___x_3881_, v_cls_3671_);
v___x_3883_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3880_, v_options_3878_, v___x_3882_);
lean_dec(v___x_3882_);
if (v___x_3883_ == 0)
{
lean_dec(v_cls_3671_);
v_exportedInfo_x3f_3814_ = v___x_3673_;
v___y_3815_ = v___y_3834_;
v___y_3816_ = v___y_3835_;
goto v___jp_3813_;
}
else
{
lean_object* v___x_3884_; lean_object* v___x_3885_; 
v___x_3884_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5);
v___x_3885_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_3671_, v___x_3884_, v___y_3834_, v___y_3835_);
if (lean_obj_tag(v___x_3885_) == 0)
{
lean_dec_ref_known(v___x_3885_, 1);
v_exportedInfo_x3f_3814_ = v___x_3673_;
v___y_3815_ = v___y_3834_;
v___y_3816_ = v___y_3835_;
goto v___jp_3813_;
}
else
{
lean_del_object(v___x_3782_);
lean_dec(v_snd_3780_);
lean_dec(v_fst_3779_);
lean_dec(v_fst_3775_);
lean_dec(v___x_3673_);
lean_dec(v_decl_3668_);
return v___x_3885_;
}
}
}
}
else
{
lean_object* v_toCold_3886_; lean_object* v_options_3887_; uint8_t v_hasTrace_3888_; 
lean_dec(v___x_3673_);
v_toCold_3886_ = lean_ctor_get(v___y_3834_, 0);
v_options_3887_ = lean_ctor_get(v_toCold_3886_, 2);
v_hasTrace_3888_ = lean_ctor_get_uint8(v_options_3887_, sizeof(void*)*1);
if (v_hasTrace_3888_ == 0)
{
lean_dec(v_cls_3671_);
v___y_3830_ = v___y_3834_;
v___y_3831_ = v___y_3835_;
goto v___jp_3829_;
}
else
{
lean_object* v_inheritedTraceOptions_3889_; lean_object* v___x_3890_; lean_object* v___x_3891_; uint8_t v___x_3892_; 
v_inheritedTraceOptions_3889_ = lean_ctor_get(v_toCold_3886_, 11);
v___x_3890_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0));
lean_inc(v_cls_3671_);
v___x_3891_ = l_Lean_Name_append(v___x_3890_, v_cls_3671_);
v___x_3892_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3889_, v_options_3887_, v___x_3891_);
lean_dec(v___x_3891_);
if (v___x_3892_ == 0)
{
lean_dec(v_cls_3671_);
v___y_3830_ = v___y_3834_;
v___y_3831_ = v___y_3835_;
goto v___jp_3829_;
}
else
{
lean_object* v___x_3893_; lean_object* v___x_3894_; 
v___x_3893_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7);
v___x_3894_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_3671_, v___x_3893_, v___y_3834_, v___y_3835_);
if (lean_obj_tag(v___x_3894_) == 0)
{
lean_dec_ref_known(v___x_3894_, 1);
v___y_3830_ = v___y_3834_;
v___y_3831_ = v___y_3835_;
goto v___jp_3829_;
}
else
{
lean_del_object(v___x_3782_);
lean_dec(v_snd_3780_);
lean_dec(v_fst_3779_);
lean_dec(v_fst_3775_);
lean_dec(v_decl_3668_);
return v___x_3894_;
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
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___boxed(lean_object* v_decl_3907_, lean_object* v_hasTrace_3908_, lean_object* v___x_3909_, lean_object* v_cls_3910_, lean_object* v___x_3911_, lean_object* v___x_3912_, lean_object* v_____x_3913_, lean_object* v_exportedInfo_x3f_3914_, lean_object* v___y_3915_, lean_object* v___y_3916_, lean_object* v___y_3917_){
_start:
{
uint8_t v_hasTrace_boxed_3918_; uint8_t v___x_54786__boxed_3919_; lean_object* v_res_3920_; 
v_hasTrace_boxed_3918_ = lean_unbox(v_hasTrace_3908_);
v___x_54786__boxed_3919_ = lean_unbox(v___x_3909_);
v_res_3920_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9(v_decl_3907_, v_hasTrace_boxed_3918_, v___x_54786__boxed_3919_, v_cls_3910_, v___x_3911_, v___x_3912_, v_____x_3913_, v_exportedInfo_x3f_3914_, v___y_3915_, v___y_3916_);
lean_dec(v___y_3916_);
lean_dec_ref(v___y_3915_);
return v_res_3920_;
}
}
static lean_object* _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1(void){
_start:
{
lean_object* v___x_3922_; lean_object* v___x_3923_; 
v___x_3922_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__0));
v___x_3923_ = l_Lean_stringToMessageData(v___x_3922_);
return v___x_3923_;
}
}
static lean_object* _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3(void){
_start:
{
lean_object* v___x_3925_; lean_object* v___x_3926_; 
v___x_3925_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__2));
v___x_3926_ = l_Lean_stringToMessageData(v___x_3925_);
return v___x_3926_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5(lean_object* v___f_3927_, uint8_t v___x_3928_, uint8_t v_forceExpose_3929_, lean_object* v___x_3930_, lean_object* v_cls_3931_, lean_object* v_defn_3932_, lean_object* v___y_3933_, lean_object* v___y_3934_){
_start:
{
lean_object* v_exportedInfo_x3f_3937_; lean_object* v___y_3938_; lean_object* v___y_3939_; lean_object* v___y_3949_; lean_object* v___y_3950_; lean_object* v___y_3951_; uint8_t v___y_3952_; uint8_t v___y_3957_; lean_object* v___x_3962_; lean_object* v_env_3963_; lean_object* v___x_3964_; 
v___x_3962_ = lean_st_ref_get(v___y_3934_);
v_env_3963_ = lean_ctor_get(v___x_3962_, 0);
lean_inc_ref(v_env_3963_);
lean_dec(v___x_3962_);
v___x_3964_ = lean_st_ref_get(v___y_3934_);
if (v_forceExpose_3929_ == 0)
{
lean_object* v_env_3965_; lean_object* v___x_3966_; uint8_t v_isModule_3967_; 
v_env_3965_ = lean_ctor_get(v___x_3964_, 0);
lean_inc_ref(v_env_3965_);
lean_dec(v___x_3964_);
v___x_3966_ = l_Lean_Environment_header(v_env_3963_);
lean_dec_ref(v_env_3963_);
v_isModule_3967_ = lean_ctor_get_uint8(v___x_3966_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_3966_);
if (v_isModule_3967_ == 0)
{
lean_dec_ref(v_env_3965_);
lean_dec(v_cls_3931_);
v_exportedInfo_x3f_3937_ = v___x_3930_;
v___y_3938_ = v___y_3933_;
v___y_3939_ = v___y_3934_;
goto v___jp_3936_;
}
else
{
uint8_t v_isExporting_3968_; 
v_isExporting_3968_ = lean_ctor_get_uint8(v_env_3965_, sizeof(void*)*13);
lean_dec_ref(v_env_3965_);
if (v_isExporting_3968_ == 0)
{
lean_object* v_toCold_3969_; lean_object* v_options_3970_; uint8_t v_hasTrace_3971_; 
lean_dec(v___x_3930_);
v_toCold_3969_ = lean_ctor_get(v___y_3933_, 0);
v_options_3970_ = lean_ctor_get(v_toCold_3969_, 2);
v_hasTrace_3971_ = lean_ctor_get_uint8(v_options_3970_, sizeof(void*)*1);
if (v_hasTrace_3971_ == 0)
{
lean_dec(v_cls_3931_);
v___y_3957_ = v_isModule_3967_;
goto v___jp_3956_;
}
else
{
lean_object* v_inheritedTraceOptions_3972_; lean_object* v___x_3973_; lean_object* v___x_3974_; uint8_t v___x_3975_; 
v_inheritedTraceOptions_3972_ = lean_ctor_get(v_toCold_3969_, 11);
v___x_3973_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0));
lean_inc(v_cls_3931_);
v___x_3974_ = l_Lean_Name_append(v___x_3973_, v_cls_3931_);
v___x_3975_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3972_, v_options_3970_, v___x_3974_);
lean_dec(v___x_3974_);
if (v___x_3975_ == 0)
{
lean_dec(v_cls_3931_);
v___y_3957_ = v_isModule_3967_;
goto v___jp_3956_;
}
else
{
lean_object* v_toConstantVal_3976_; lean_object* v_name_3977_; lean_object* v___x_3978_; lean_object* v___x_3979_; lean_object* v___x_3980_; lean_object* v___x_3981_; lean_object* v___x_3982_; lean_object* v___x_3983_; 
v_toConstantVal_3976_ = lean_ctor_get(v_defn_3932_, 0);
v_name_3977_ = lean_ctor_get(v_toConstantVal_3976_, 0);
v___x_3978_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1);
lean_inc(v_name_3977_);
v___x_3979_ = l_Lean_MessageData_ofName(v_name_3977_);
v___x_3980_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3980_, 0, v___x_3978_);
lean_ctor_set(v___x_3980_, 1, v___x_3979_);
v___x_3981_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3);
v___x_3982_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3982_, 0, v___x_3980_);
lean_ctor_set(v___x_3982_, 1, v___x_3981_);
v___x_3983_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_3931_, v___x_3982_, v___y_3933_, v___y_3934_);
if (lean_obj_tag(v___x_3983_) == 0)
{
lean_dec_ref_known(v___x_3983_, 1);
v___y_3957_ = v_isModule_3967_;
goto v___jp_3956_;
}
else
{
lean_dec_ref(v_defn_3932_);
lean_dec_ref(v___f_3927_);
return v___x_3983_;
}
}
}
}
else
{
lean_dec(v_cls_3931_);
v_exportedInfo_x3f_3937_ = v___x_3930_;
v___y_3938_ = v___y_3933_;
v___y_3939_ = v___y_3934_;
goto v___jp_3936_;
}
}
}
else
{
lean_dec(v___x_3964_);
lean_dec_ref(v_env_3963_);
lean_dec(v_cls_3931_);
v_exportedInfo_x3f_3937_ = v___x_3930_;
v___y_3938_ = v___y_3933_;
v___y_3939_ = v___y_3934_;
goto v___jp_3936_;
}
v___jp_3936_:
{
lean_object* v_toConstantVal_3940_; lean_object* v_name_3941_; lean_object* v___x_3942_; uint8_t v___x_3943_; lean_object* v___x_3944_; lean_object* v___x_3945_; lean_object* v___x_3946_; lean_object* v___x_3947_; 
v_toConstantVal_3940_ = lean_ctor_get(v_defn_3932_, 0);
v_name_3941_ = lean_ctor_get(v_toConstantVal_3940_, 0);
lean_inc(v_name_3941_);
v___x_3942_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3942_, 0, v_defn_3932_);
v___x_3943_ = 0;
v___x_3944_ = lean_box(v___x_3943_);
v___x_3945_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3945_, 0, v___x_3942_);
lean_ctor_set(v___x_3945_, 1, v___x_3944_);
v___x_3946_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3946_, 0, v_name_3941_);
lean_ctor_set(v___x_3946_, 1, v___x_3945_);
lean_inc(v___y_3939_);
lean_inc_ref(v___y_3938_);
v___x_3947_ = lean_apply_5(v___f_3927_, v___x_3946_, v_exportedInfo_x3f_3937_, v___y_3938_, v___y_3939_, lean_box(0));
return v___x_3947_;
}
v___jp_3948_:
{
lean_object* v___x_3953_; lean_object* v___x_3954_; lean_object* v___x_3955_; 
v___x_3953_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3953_, 0, v___y_3951_);
lean_ctor_set_uint8(v___x_3953_, sizeof(void*)*1, v___y_3952_);
v___x_3954_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3954_, 0, v___x_3953_);
v___x_3955_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3955_, 0, v___x_3954_);
v_exportedInfo_x3f_3937_ = v___x_3955_;
v___y_3938_ = v___y_3950_;
v___y_3939_ = v___y_3949_;
goto v___jp_3936_;
}
v___jp_3956_:
{
lean_object* v_toConstantVal_3958_; uint8_t v_safety_3959_; uint8_t v___x_3960_; uint8_t v___x_3961_; 
v_toConstantVal_3958_ = lean_ctor_get(v_defn_3932_, 0);
v_safety_3959_ = lean_ctor_get_uint8(v_defn_3932_, sizeof(void*)*4);
v___x_3960_ = 1;
v___x_3961_ = l_Lean_instBEqDefinitionSafety_beq(v_safety_3959_, v___x_3960_);
if (v___x_3961_ == 0)
{
lean_inc_ref(v_toConstantVal_3958_);
v___y_3949_ = v___y_3934_;
v___y_3950_ = v___y_3933_;
v___y_3951_ = v_toConstantVal_3958_;
v___y_3952_ = v___y_3957_;
goto v___jp_3948_;
}
else
{
lean_inc_ref(v_toConstantVal_3958_);
v___y_3949_ = v___y_3934_;
v___y_3950_ = v___y_3933_;
v___y_3951_ = v_toConstantVal_3958_;
v___y_3952_ = v___x_3928_;
goto v___jp_3948_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___boxed(lean_object* v___f_3984_, lean_object* v___x_3985_, lean_object* v_forceExpose_3986_, lean_object* v___x_3987_, lean_object* v_cls_3988_, lean_object* v_defn_3989_, lean_object* v___y_3990_, lean_object* v___y_3991_, lean_object* v___y_3992_){
_start:
{
uint8_t v___x_55254__boxed_3993_; uint8_t v_forceExpose_boxed_3994_; lean_object* v_res_3995_; 
v___x_55254__boxed_3993_ = lean_unbox(v___x_3985_);
v_forceExpose_boxed_3994_ = lean_unbox(v_forceExpose_3986_);
v_res_3995_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5(v___f_3984_, v___x_55254__boxed_3993_, v_forceExpose_boxed_3994_, v___x_3987_, v_cls_3988_, v_defn_3989_, v___y_3990_, v___y_3991_);
lean_dec(v___y_3991_);
lean_dec_ref(v___y_3990_);
return v_res_3995_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__6(lean_object* v_val_3996_, lean_object* v___f_3997_, lean_object* v_____r_3998_, lean_object* v_exportedInfo_x3f_3999_, lean_object* v___y_4000_, lean_object* v___y_4001_){
_start:
{
lean_object* v_toConstantVal_4003_; lean_object* v_name_4004_; lean_object* v___x_4005_; uint8_t v___x_4006_; lean_object* v___x_4007_; lean_object* v___x_4008_; lean_object* v___x_4009_; lean_object* v___x_4010_; 
v_toConstantVal_4003_ = lean_ctor_get(v_val_3996_, 0);
v_name_4004_ = lean_ctor_get(v_toConstantVal_4003_, 0);
lean_inc(v_name_4004_);
v___x_4005_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_4005_, 0, v_val_3996_);
v___x_4006_ = 1;
v___x_4007_ = lean_box(v___x_4006_);
v___x_4008_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4008_, 0, v___x_4005_);
lean_ctor_set(v___x_4008_, 1, v___x_4007_);
v___x_4009_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4009_, 0, v_name_4004_);
lean_ctor_set(v___x_4009_, 1, v___x_4008_);
lean_inc(v___y_4001_);
lean_inc_ref(v___y_4000_);
v___x_4010_ = lean_apply_5(v___f_3997_, v___x_4009_, v_exportedInfo_x3f_3999_, v___y_4000_, v___y_4001_, lean_box(0));
return v___x_4010_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__6___boxed(lean_object* v_val_4011_, lean_object* v___f_4012_, lean_object* v_____r_4013_, lean_object* v_exportedInfo_x3f_4014_, lean_object* v___y_4015_, lean_object* v___y_4016_, lean_object* v___y_4017_){
_start:
{
lean_object* v_res_4018_; 
v_res_4018_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__6(v_val_4011_, v___f_4012_, v_____r_4013_, v_exportedInfo_x3f_4014_, v___y_4015_, v___y_4016_);
lean_dec(v___y_4016_);
lean_dec_ref(v___y_4015_);
return v_res_4018_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__7(lean_object* v_val_4019_, uint8_t v___x_4020_, lean_object* v___f_4021_, lean_object* v_____r_4022_, lean_object* v___y_4023_, lean_object* v___y_4024_){
_start:
{
lean_object* v_toConstantVal_4026_; lean_object* v___x_4027_; lean_object* v___x_4028_; lean_object* v___x_4029_; lean_object* v___x_4030_; lean_object* v___x_4031_; 
v_toConstantVal_4026_ = lean_ctor_get(v_val_4019_, 0);
lean_inc_ref(v_toConstantVal_4026_);
v___x_4027_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4027_, 0, v_toConstantVal_4026_);
lean_ctor_set_uint8(v___x_4027_, sizeof(void*)*1, v___x_4020_);
v___x_4028_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4028_, 0, v___x_4027_);
v___x_4029_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4029_, 0, v___x_4028_);
v___x_4030_ = lean_box(0);
lean_inc(v___y_4024_);
lean_inc_ref(v___y_4023_);
v___x_4031_ = lean_apply_5(v___f_4021_, v___x_4030_, v___x_4029_, v___y_4023_, v___y_4024_, lean_box(0));
return v___x_4031_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__7___boxed(lean_object* v_val_4032_, lean_object* v___x_4033_, lean_object* v___f_4034_, lean_object* v_____r_4035_, lean_object* v___y_4036_, lean_object* v___y_4037_, lean_object* v___y_4038_){
_start:
{
uint8_t v___x_55379__boxed_4039_; lean_object* v_res_4040_; 
v___x_55379__boxed_4039_ = lean_unbox(v___x_4033_);
v_res_4040_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__7(v_val_4032_, v___x_55379__boxed_4039_, v___f_4034_, v_____r_4035_, v___y_4036_, v___y_4037_);
lean_dec(v___y_4037_);
lean_dec_ref(v___y_4036_);
lean_dec_ref(v_val_4032_);
return v_res_4040_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__8(lean_object* v_val_4041_, lean_object* v___f_4042_, lean_object* v_____r_4043_, lean_object* v_exportedInfo_x3f_4044_, lean_object* v___y_4045_, lean_object* v___y_4046_){
_start:
{
lean_object* v_toConstantVal_4048_; lean_object* v_name_4049_; lean_object* v___x_4050_; uint8_t v___x_4051_; lean_object* v___x_4052_; lean_object* v___x_4053_; lean_object* v___x_4054_; lean_object* v___x_4055_; 
v_toConstantVal_4048_ = lean_ctor_get(v_val_4041_, 0);
v_name_4049_ = lean_ctor_get(v_toConstantVal_4048_, 0);
lean_inc(v_name_4049_);
v___x_4050_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4050_, 0, v_val_4041_);
v___x_4051_ = 3;
v___x_4052_ = lean_box(v___x_4051_);
v___x_4053_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4053_, 0, v___x_4050_);
lean_ctor_set(v___x_4053_, 1, v___x_4052_);
v___x_4054_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4054_, 0, v_name_4049_);
lean_ctor_set(v___x_4054_, 1, v___x_4053_);
lean_inc(v___y_4046_);
lean_inc_ref(v___y_4045_);
v___x_4055_ = lean_apply_5(v___f_4042_, v___x_4054_, v_exportedInfo_x3f_4044_, v___y_4045_, v___y_4046_, lean_box(0));
return v___x_4055_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__8___boxed(lean_object* v_val_4056_, lean_object* v___f_4057_, lean_object* v_____r_4058_, lean_object* v_exportedInfo_x3f_4059_, lean_object* v___y_4060_, lean_object* v___y_4061_, lean_object* v___y_4062_){
_start:
{
lean_object* v_res_4063_; 
v_res_4063_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__8(v_val_4056_, v___f_4057_, v_____r_4058_, v_exportedInfo_x3f_4059_, v___y_4060_, v___y_4061_);
lean_dec(v___y_4061_);
lean_dec_ref(v___y_4060_);
return v_res_4063_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__10(lean_object* v_val_4064_, lean_object* v___f_4065_, lean_object* v_____r_4066_, lean_object* v___y_4067_, lean_object* v___y_4068_){
_start:
{
lean_object* v_toConstantVal_4070_; uint8_t v_isUnsafe_4071_; lean_object* v___x_4072_; lean_object* v___x_4073_; lean_object* v___x_4074_; lean_object* v___x_4075_; lean_object* v___x_4076_; 
v_toConstantVal_4070_ = lean_ctor_get(v_val_4064_, 0);
v_isUnsafe_4071_ = lean_ctor_get_uint8(v_val_4064_, sizeof(void*)*3);
lean_inc_ref(v_toConstantVal_4070_);
v___x_4072_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4072_, 0, v_toConstantVal_4070_);
lean_ctor_set_uint8(v___x_4072_, sizeof(void*)*1, v_isUnsafe_4071_);
v___x_4073_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4073_, 0, v___x_4072_);
v___x_4074_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4074_, 0, v___x_4073_);
v___x_4075_ = lean_box(0);
lean_inc(v___y_4068_);
lean_inc_ref(v___y_4067_);
v___x_4076_ = lean_apply_5(v___f_4065_, v___x_4075_, v___x_4074_, v___y_4067_, v___y_4068_, lean_box(0));
return v___x_4076_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__10___boxed(lean_object* v_val_4077_, lean_object* v___f_4078_, lean_object* v_____r_4079_, lean_object* v___y_4080_, lean_object* v___y_4081_, lean_object* v___y_4082_){
_start:
{
lean_object* v_res_4083_; 
v_res_4083_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__10(v_val_4077_, v___f_4078_, v_____r_4079_, v___y_4080_, v___y_4081_);
lean_dec(v___y_4081_);
lean_dec_ref(v___y_4080_);
lean_dec_ref(v_val_4077_);
return v_res_4083_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__14(lean_object* v_decl_4084_, uint8_t v___x_4085_, lean_object* v_cls_4086_, lean_object* v___x_4087_, lean_object* v___x_4088_, lean_object* v_____x_4089_, lean_object* v_exportedInfo_x3f_4090_, lean_object* v___y_4091_, lean_object* v___y_4092_){
_start:
{
lean_object* v___y_4095_; lean_object* v___y_4096_; lean_object* v_a_4097_; lean_object* v___y_4108_; lean_object* v___y_4109_; lean_object* v___y_4110_; lean_object* v___y_4111_; lean_object* v___y_4112_; lean_object* v___y_4113_; lean_object* v___y_4114_; lean_object* v___y_4115_; lean_object* v___y_4116_; lean_object* v___y_4117_; uint8_t v___y_4118_; lean_object* v___y_4119_; lean_object* v_snd_4190_; lean_object* v_fst_4191_; lean_object* v___x_4193_; uint8_t v_isShared_4194_; uint8_t v_isSharedCheck_4323_; 
v_snd_4190_ = lean_ctor_get(v_____x_4089_, 1);
v_fst_4191_ = lean_ctor_get(v_____x_4089_, 0);
v_isSharedCheck_4323_ = !lean_is_exclusive(v_____x_4089_);
if (v_isSharedCheck_4323_ == 0)
{
v___x_4193_ = v_____x_4089_;
v_isShared_4194_ = v_isSharedCheck_4323_;
goto v_resetjp_4192_;
}
else
{
lean_inc(v_snd_4190_);
lean_inc(v_fst_4191_);
lean_dec(v_____x_4089_);
v___x_4193_ = lean_box(0);
v_isShared_4194_ = v_isSharedCheck_4323_;
goto v_resetjp_4192_;
}
v___jp_4094_:
{
lean_object* v___x_4098_; lean_object* v___x_4100_; uint8_t v_isShared_4101_; uint8_t v_isSharedCheck_4105_; 
v___x_4098_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_4096_, v___y_4095_);
v_isSharedCheck_4105_ = !lean_is_exclusive(v___x_4098_);
if (v_isSharedCheck_4105_ == 0)
{
lean_object* v_unused_4106_; 
v_unused_4106_ = lean_ctor_get(v___x_4098_, 0);
lean_dec(v_unused_4106_);
v___x_4100_ = v___x_4098_;
v_isShared_4101_ = v_isSharedCheck_4105_;
goto v_resetjp_4099_;
}
else
{
lean_dec(v___x_4098_);
v___x_4100_ = lean_box(0);
v_isShared_4101_ = v_isSharedCheck_4105_;
goto v_resetjp_4099_;
}
v_resetjp_4099_:
{
lean_object* v___x_4103_; 
if (v_isShared_4101_ == 0)
{
lean_ctor_set_tag(v___x_4100_, 1);
lean_ctor_set(v___x_4100_, 0, v_a_4097_);
v___x_4103_ = v___x_4100_;
goto v_reusejp_4102_;
}
else
{
lean_object* v_reuseFailAlloc_4104_; 
v_reuseFailAlloc_4104_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4104_, 0, v_a_4097_);
v___x_4103_ = v_reuseFailAlloc_4104_;
goto v_reusejp_4102_;
}
v_reusejp_4102_:
{
return v___x_4103_;
}
}
}
v___jp_4107_:
{
lean_object* v___x_4120_; 
lean_inc_ref(v___y_4112_);
v___x_4120_ = l_Lean_Environment_AddConstAsyncResult_commitConst(v___y_4109_, v___y_4112_, v___y_4116_, v___y_4119_);
if (lean_obj_tag(v___x_4120_) == 0)
{
lean_object* v___x_4121_; lean_object* v___x_4123_; uint8_t v_isShared_4124_; uint8_t v_isSharedCheck_4176_; 
lean_dec_ref_known(v___x_4120_, 1);
lean_dec(v___y_4113_);
lean_inc_ref(v___y_4111_);
v___x_4121_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_4111_, v___y_4110_);
v_isSharedCheck_4176_ = !lean_is_exclusive(v___x_4121_);
if (v_isSharedCheck_4176_ == 0)
{
lean_object* v_unused_4177_; 
v_unused_4177_ = lean_ctor_get(v___x_4121_, 0);
lean_dec(v_unused_4177_);
v___x_4123_ = v___x_4121_;
v_isShared_4124_ = v_isSharedCheck_4176_;
goto v_resetjp_4122_;
}
else
{
lean_dec(v___x_4121_);
v___x_4123_ = lean_box(0);
v_isShared_4124_ = v_isSharedCheck_4176_;
goto v_resetjp_4122_;
}
v_resetjp_4122_:
{
lean_object* v___x_4125_; lean_object* v___x_4126_; uint8_t v___x_4127_; 
v___x_4125_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_4117_);
v___x_4126_ = l_Lean_Elab_async;
v___x_4127_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v___x_4125_, v___x_4126_);
lean_dec_ref(v___x_4125_);
if (v___x_4127_ == 0)
{
lean_object* v___x_4128_; lean_object* v_r_4129_; 
lean_del_object(v___x_4123_);
lean_dec_ref(v___y_4114_);
lean_dec_ref(v___y_4108_);
v___x_4128_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_4112_, v___y_4110_);
lean_dec_ref(v___x_4128_);
v_r_4129_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_4084_, v___y_4117_, v___y_4110_);
if (lean_obj_tag(v_r_4129_) == 0)
{
lean_object* v_a_4130_; lean_object* v___x_4132_; uint8_t v_isShared_4133_; uint8_t v_isSharedCheck_4148_; 
v_a_4130_ = lean_ctor_get(v_r_4129_, 0);
v_isSharedCheck_4148_ = !lean_is_exclusive(v_r_4129_);
if (v_isSharedCheck_4148_ == 0)
{
v___x_4132_ = v_r_4129_;
v_isShared_4133_ = v_isSharedCheck_4148_;
goto v_resetjp_4131_;
}
else
{
lean_inc(v_a_4130_);
lean_dec(v_r_4129_);
v___x_4132_ = lean_box(0);
v_isShared_4133_ = v_isSharedCheck_4148_;
goto v_resetjp_4131_;
}
v_resetjp_4131_:
{
lean_object* v___x_4135_; 
lean_inc(v_a_4130_);
if (v_isShared_4133_ == 0)
{
lean_ctor_set_tag(v___x_4132_, 1);
v___x_4135_ = v___x_4132_;
goto v_reusejp_4134_;
}
else
{
lean_object* v_reuseFailAlloc_4147_; 
v_reuseFailAlloc_4147_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4147_, 0, v_a_4130_);
v___x_4135_ = v_reuseFailAlloc_4147_;
goto v_reusejp_4134_;
}
v_reusejp_4134_:
{
lean_object* v___x_4136_; 
v___x_4136_ = lean_apply_2(v___y_4115_, v___x_4135_, lean_box(0));
if (lean_obj_tag(v___x_4136_) == 0)
{
lean_object* v___x_4137_; lean_object* v___x_4139_; uint8_t v_isShared_4140_; uint8_t v_isSharedCheck_4144_; 
lean_dec_ref_known(v___x_4136_, 1);
v___x_4137_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_4111_, v___y_4110_);
v_isSharedCheck_4144_ = !lean_is_exclusive(v___x_4137_);
if (v_isSharedCheck_4144_ == 0)
{
lean_object* v_unused_4145_; 
v_unused_4145_ = lean_ctor_get(v___x_4137_, 0);
lean_dec(v_unused_4145_);
v___x_4139_ = v___x_4137_;
v_isShared_4140_ = v_isSharedCheck_4144_;
goto v_resetjp_4138_;
}
else
{
lean_dec(v___x_4137_);
v___x_4139_ = lean_box(0);
v_isShared_4140_ = v_isSharedCheck_4144_;
goto v_resetjp_4138_;
}
v_resetjp_4138_:
{
lean_object* v___x_4142_; 
if (v_isShared_4140_ == 0)
{
lean_ctor_set(v___x_4139_, 0, v_a_4130_);
v___x_4142_ = v___x_4139_;
goto v_reusejp_4141_;
}
else
{
lean_object* v_reuseFailAlloc_4143_; 
v_reuseFailAlloc_4143_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4143_, 0, v_a_4130_);
v___x_4142_ = v_reuseFailAlloc_4143_;
goto v_reusejp_4141_;
}
v_reusejp_4141_:
{
return v___x_4142_;
}
}
}
else
{
lean_object* v_a_4146_; 
lean_dec(v_a_4130_);
v_a_4146_ = lean_ctor_get(v___x_4136_, 0);
lean_inc(v_a_4146_);
lean_dec_ref_known(v___x_4136_, 1);
v___y_4095_ = v___y_4110_;
v___y_4096_ = v___y_4111_;
v_a_4097_ = v_a_4146_;
goto v___jp_4094_;
}
}
}
}
else
{
lean_object* v_a_4149_; lean_object* v___x_4150_; lean_object* v___x_4151_; 
v_a_4149_ = lean_ctor_get(v_r_4129_, 0);
lean_inc(v_a_4149_);
lean_dec_ref_known(v_r_4129_, 1);
v___x_4150_ = lean_box(0);
v___x_4151_ = lean_apply_2(v___y_4115_, v___x_4150_, lean_box(0));
if (lean_obj_tag(v___x_4151_) == 0)
{
lean_dec_ref_known(v___x_4151_, 1);
v___y_4095_ = v___y_4110_;
v___y_4096_ = v___y_4111_;
v_a_4097_ = v_a_4149_;
goto v___jp_4094_;
}
else
{
lean_object* v_a_4152_; 
lean_dec(v_a_4149_);
v_a_4152_ = lean_ctor_get(v___x_4151_, 0);
lean_inc(v_a_4152_);
lean_dec_ref_known(v___x_4151_, 1);
v___y_4095_ = v___y_4110_;
v___y_4096_ = v___y_4111_;
v_a_4097_ = v_a_4152_;
goto v___jp_4094_;
}
}
}
else
{
lean_object* v___x_4153_; lean_object* v___x_4155_; 
lean_dec_ref(v___y_4115_);
lean_dec_ref(v___y_4112_);
lean_dec_ref(v___y_4111_);
lean_dec(v_decl_4084_);
v___x_4153_ = l_IO_CancelToken_new();
if (v_isShared_4124_ == 0)
{
lean_ctor_set_tag(v___x_4123_, 1);
lean_ctor_set(v___x_4123_, 0, v___x_4153_);
v___x_4155_ = v___x_4123_;
goto v_reusejp_4154_;
}
else
{
lean_object* v_reuseFailAlloc_4175_; 
v_reuseFailAlloc_4175_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4175_, 0, v___x_4153_);
v___x_4155_ = v_reuseFailAlloc_4175_;
goto v_reusejp_4154_;
}
v_reusejp_4154_:
{
lean_object* v___x_4156_; lean_object* v___x_4157_; lean_object* v___x_4158_; lean_object* v___x_4159_; 
v___x_4156_ = lean_unsigned_to_nat(0u);
v___x_4157_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__1));
v___x_4158_ = l_Lean_Name_toString(v___x_4157_, v___x_4085_);
lean_inc_ref(v___x_4155_);
v___x_4159_ = l_Lean_Core_wrapAsyncAsSnapshot___redArg(v___y_4114_, v___x_4155_, v___x_4158_, v___y_4117_, v___y_4110_);
if (lean_obj_tag(v___x_4159_) == 0)
{
lean_object* v_a_4160_; lean_object* v_checked_4161_; lean_object* v___x_4162_; lean_object* v___x_4163_; lean_object* v___x_4164_; lean_object* v___x_4165_; lean_object* v___x_4166_; 
v_a_4160_ = lean_ctor_get(v___x_4159_, 0);
lean_inc(v_a_4160_);
lean_dec_ref_known(v___x_4159_, 1);
v_checked_4161_ = lean_ctor_get(v___y_4108_, 2);
lean_inc_ref(v_checked_4161_);
lean_dec_ref(v___y_4108_);
v___x_4162_ = lean_io_map_task(v_a_4160_, v_checked_4161_, v___x_4156_, v___y_4118_);
v___x_4163_ = lean_box(0);
v___x_4164_ = lean_box(2);
v___x_4165_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_4165_, 0, v___x_4163_);
lean_ctor_set(v___x_4165_, 1, v___x_4164_);
lean_ctor_set(v___x_4165_, 2, v___x_4155_);
lean_ctor_set(v___x_4165_, 3, v___x_4162_);
v___x_4166_ = l_Lean_Core_logSnapshotTask___redArg(v___x_4165_, v___y_4110_);
return v___x_4166_;
}
else
{
lean_object* v_a_4167_; lean_object* v___x_4169_; uint8_t v_isShared_4170_; uint8_t v_isSharedCheck_4174_; 
lean_dec_ref(v___x_4155_);
lean_dec_ref(v___y_4108_);
v_a_4167_ = lean_ctor_get(v___x_4159_, 0);
v_isSharedCheck_4174_ = !lean_is_exclusive(v___x_4159_);
if (v_isSharedCheck_4174_ == 0)
{
v___x_4169_ = v___x_4159_;
v_isShared_4170_ = v_isSharedCheck_4174_;
goto v_resetjp_4168_;
}
else
{
lean_inc(v_a_4167_);
lean_dec(v___x_4159_);
v___x_4169_ = lean_box(0);
v_isShared_4170_ = v_isSharedCheck_4174_;
goto v_resetjp_4168_;
}
v_resetjp_4168_:
{
lean_object* v___x_4172_; 
if (v_isShared_4170_ == 0)
{
v___x_4172_ = v___x_4169_;
goto v_reusejp_4171_;
}
else
{
lean_object* v_reuseFailAlloc_4173_; 
v_reuseFailAlloc_4173_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4173_, 0, v_a_4167_);
v___x_4172_ = v_reuseFailAlloc_4173_;
goto v_reusejp_4171_;
}
v_reusejp_4171_:
{
return v___x_4172_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_4178_; lean_object* v___x_4180_; uint8_t v_isShared_4181_; uint8_t v_isSharedCheck_4189_; 
lean_dec_ref(v___y_4115_);
lean_dec_ref(v___y_4114_);
lean_dec_ref(v___y_4112_);
lean_dec_ref(v___y_4111_);
lean_dec_ref(v___y_4108_);
lean_dec(v_decl_4084_);
v_a_4178_ = lean_ctor_get(v___x_4120_, 0);
v_isSharedCheck_4189_ = !lean_is_exclusive(v___x_4120_);
if (v_isSharedCheck_4189_ == 0)
{
v___x_4180_ = v___x_4120_;
v_isShared_4181_ = v_isSharedCheck_4189_;
goto v_resetjp_4179_;
}
else
{
lean_inc(v_a_4178_);
lean_dec(v___x_4120_);
v___x_4180_ = lean_box(0);
v_isShared_4181_ = v_isSharedCheck_4189_;
goto v_resetjp_4179_;
}
v_resetjp_4179_:
{
lean_object* v___x_4182_; lean_object* v___x_4183_; lean_object* v___x_4184_; lean_object* v___x_4185_; lean_object* v___x_4187_; 
v___x_4182_ = lean_io_error_to_string(v_a_4178_);
v___x_4183_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4183_, 0, v___x_4182_);
v___x_4184_ = l_Lean_MessageData_ofFormat(v___x_4183_);
v___x_4185_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4185_, 0, v___y_4113_);
lean_ctor_set(v___x_4185_, 1, v___x_4184_);
if (v_isShared_4181_ == 0)
{
lean_ctor_set(v___x_4180_, 0, v___x_4185_);
v___x_4187_ = v___x_4180_;
goto v_reusejp_4186_;
}
else
{
lean_object* v_reuseFailAlloc_4188_; 
v_reuseFailAlloc_4188_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4188_, 0, v___x_4185_);
v___x_4187_ = v_reuseFailAlloc_4188_;
goto v_reusejp_4186_;
}
v_reusejp_4186_:
{
return v___x_4187_;
}
}
}
}
v_resetjp_4192_:
{
lean_object* v_fst_4195_; lean_object* v_snd_4196_; lean_object* v___x_4198_; uint8_t v_isShared_4199_; uint8_t v_isSharedCheck_4322_; 
v_fst_4195_ = lean_ctor_get(v_snd_4190_, 0);
v_snd_4196_ = lean_ctor_get(v_snd_4190_, 1);
v_isSharedCheck_4322_ = !lean_is_exclusive(v_snd_4190_);
if (v_isSharedCheck_4322_ == 0)
{
v___x_4198_ = v_snd_4190_;
v_isShared_4199_ = v_isSharedCheck_4322_;
goto v_resetjp_4197_;
}
else
{
lean_inc(v_snd_4196_);
lean_inc(v_fst_4195_);
lean_dec(v_snd_4190_);
v___x_4198_ = lean_box(0);
v_isShared_4199_ = v_isSharedCheck_4322_;
goto v_resetjp_4197_;
}
v_resetjp_4197_:
{
lean_object* v___y_4201_; lean_object* v___y_4202_; lean_object* v___y_4203_; lean_object* v___y_4204_; lean_object* v___y_4205_; lean_object* v_exportedInfo_x3f_4231_; lean_object* v___y_4232_; lean_object* v___y_4233_; lean_object* v___y_4243_; lean_object* v___y_4244_; lean_object* v___y_4247_; lean_object* v___y_4248_; lean_object* v___y_4251_; lean_object* v___y_4252_; lean_object* v___x_4312_; lean_object* v_env_4313_; uint8_t v___x_4314_; 
v___x_4312_ = lean_st_ref_get(v___y_4092_);
v_env_4313_ = lean_ctor_get(v___x_4312_, 0);
lean_inc_ref(v_env_4313_);
lean_dec(v___x_4312_);
v___x_4314_ = l_Lean_Environment_containsOnBranch(v_env_4313_, v_fst_4191_);
lean_dec_ref(v_env_4313_);
if (v___x_4314_ == 0)
{
lean_del_object(v___x_4193_);
v___y_4251_ = v___y_4091_;
v___y_4252_ = v___y_4092_;
goto v___jp_4250_;
}
else
{
lean_object* v___x_4315_; lean_object* v_env_4316_; lean_object* v___x_4317_; lean_object* v___x_4319_; 
lean_del_object(v___x_4198_);
lean_dec(v_snd_4196_);
lean_dec(v_fst_4195_);
lean_dec(v_exportedInfo_x3f_4090_);
lean_dec(v___x_4088_);
lean_dec_ref(v___x_4087_);
lean_dec(v_cls_4086_);
lean_dec(v_decl_4084_);
v___x_4315_ = lean_st_ref_get(v___y_4092_);
v_env_4316_ = lean_ctor_get(v___x_4315_, 0);
lean_inc_ref(v_env_4316_);
lean_dec(v___x_4315_);
v___x_4317_ = lean_elab_environment_to_kernel_env(v_env_4316_);
lean_dec_ref(v_env_4316_);
if (v_isShared_4194_ == 0)
{
lean_ctor_set_tag(v___x_4193_, 1);
lean_ctor_set(v___x_4193_, 1, v_fst_4191_);
lean_ctor_set(v___x_4193_, 0, v___x_4317_);
v___x_4319_ = v___x_4193_;
goto v_reusejp_4318_;
}
else
{
lean_object* v_reuseFailAlloc_4321_; 
v_reuseFailAlloc_4321_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4321_, 0, v___x_4317_);
lean_ctor_set(v_reuseFailAlloc_4321_, 1, v_fst_4191_);
v___x_4319_ = v_reuseFailAlloc_4321_;
goto v_reusejp_4318_;
}
v_reusejp_4318_:
{
lean_object* v___x_4320_; 
v___x_4320_ = l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0___redArg(v___x_4319_, v___y_4091_, v___y_4092_);
return v___x_4320_;
}
}
v___jp_4200_:
{
lean_object* v_ref_4206_; uint8_t v___x_4207_; uint8_t v___x_4208_; lean_object* v___x_4209_; 
v_ref_4206_ = lean_ctor_get(v___y_4203_, 2);
v___x_4207_ = 0;
v___x_4208_ = lean_unbox(v_snd_4196_);
lean_dec(v_snd_4196_);
lean_inc_ref(v___y_4204_);
v___x_4209_ = l_Lean_Environment_addConstAsync(v___y_4204_, v_fst_4191_, v___x_4208_, v___y_4205_, v___x_4207_, v___x_4085_);
if (lean_obj_tag(v___x_4209_) == 0)
{
lean_object* v_a_4210_; lean_object* v_mainEnv_4211_; lean_object* v_asyncEnv_4212_; lean_object* v___f_4213_; lean_object* v___f_4214_; lean_object* v___x_4215_; 
lean_del_object(v___x_4198_);
v_a_4210_ = lean_ctor_get(v___x_4209_, 0);
lean_inc_n(v_a_4210_, 3);
lean_dec_ref_known(v___x_4209_, 1);
v_mainEnv_4211_ = lean_ctor_get(v_a_4210_, 0);
lean_inc_ref(v_mainEnv_4211_);
v_asyncEnv_4212_ = lean_ctor_get(v_a_4210_, 1);
lean_inc_ref_n(v_asyncEnv_4212_, 2);
lean_inc(v_ref_4206_);
lean_inc(v___y_4202_);
v___f_4213_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__0___boxed), 5, 3);
lean_closure_set(v___f_4213_, 0, v___y_4202_);
lean_closure_set(v___f_4213_, 1, v_a_4210_);
lean_closure_set(v___f_4213_, 2, v_ref_4206_);
lean_inc(v_decl_4084_);
v___f_4214_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__2___boxed), 7, 3);
lean_closure_set(v___f_4214_, 0, v_a_4210_);
lean_closure_set(v___f_4214_, 1, v_asyncEnv_4212_);
lean_closure_set(v___f_4214_, 2, v_decl_4084_);
v___x_4215_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4215_, 0, v_fst_4195_);
if (lean_obj_tag(v___y_4201_) == 0)
{
lean_inc_ref(v___x_4215_);
lean_inc(v_ref_4206_);
v___y_4108_ = v___y_4204_;
v___y_4109_ = v_a_4210_;
v___y_4110_ = v___y_4202_;
v___y_4111_ = v_mainEnv_4211_;
v___y_4112_ = v_asyncEnv_4212_;
v___y_4113_ = v_ref_4206_;
v___y_4114_ = v___f_4214_;
v___y_4115_ = v___f_4213_;
v___y_4116_ = v___x_4215_;
v___y_4117_ = v___y_4203_;
v___y_4118_ = v___x_4207_;
v___y_4119_ = v___x_4215_;
goto v___jp_4107_;
}
else
{
lean_inc(v_ref_4206_);
v___y_4108_ = v___y_4204_;
v___y_4109_ = v_a_4210_;
v___y_4110_ = v___y_4202_;
v___y_4111_ = v_mainEnv_4211_;
v___y_4112_ = v_asyncEnv_4212_;
v___y_4113_ = v_ref_4206_;
v___y_4114_ = v___f_4214_;
v___y_4115_ = v___f_4213_;
v___y_4116_ = v___x_4215_;
v___y_4117_ = v___y_4203_;
v___y_4118_ = v___x_4207_;
v___y_4119_ = v___y_4201_;
goto v___jp_4107_;
}
}
else
{
lean_object* v_a_4216_; lean_object* v___x_4218_; uint8_t v_isShared_4219_; uint8_t v_isSharedCheck_4229_; 
lean_dec_ref(v___y_4204_);
lean_dec(v___y_4201_);
lean_dec(v_fst_4195_);
lean_dec(v_decl_4084_);
v_a_4216_ = lean_ctor_get(v___x_4209_, 0);
v_isSharedCheck_4229_ = !lean_is_exclusive(v___x_4209_);
if (v_isSharedCheck_4229_ == 0)
{
v___x_4218_ = v___x_4209_;
v_isShared_4219_ = v_isSharedCheck_4229_;
goto v_resetjp_4217_;
}
else
{
lean_inc(v_a_4216_);
lean_dec(v___x_4209_);
v___x_4218_ = lean_box(0);
v_isShared_4219_ = v_isSharedCheck_4229_;
goto v_resetjp_4217_;
}
v_resetjp_4217_:
{
lean_object* v___x_4220_; lean_object* v___x_4221_; lean_object* v___x_4222_; lean_object* v___x_4224_; 
v___x_4220_ = lean_io_error_to_string(v_a_4216_);
v___x_4221_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4221_, 0, v___x_4220_);
v___x_4222_ = l_Lean_MessageData_ofFormat(v___x_4221_);
lean_inc(v_ref_4206_);
if (v_isShared_4199_ == 0)
{
lean_ctor_set(v___x_4198_, 1, v___x_4222_);
lean_ctor_set(v___x_4198_, 0, v_ref_4206_);
v___x_4224_ = v___x_4198_;
goto v_reusejp_4223_;
}
else
{
lean_object* v_reuseFailAlloc_4228_; 
v_reuseFailAlloc_4228_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4228_, 0, v_ref_4206_);
lean_ctor_set(v_reuseFailAlloc_4228_, 1, v___x_4222_);
v___x_4224_ = v_reuseFailAlloc_4228_;
goto v_reusejp_4223_;
}
v_reusejp_4223_:
{
lean_object* v___x_4226_; 
if (v_isShared_4219_ == 0)
{
lean_ctor_set(v___x_4218_, 0, v___x_4224_);
v___x_4226_ = v___x_4218_;
goto v_reusejp_4225_;
}
else
{
lean_object* v_reuseFailAlloc_4227_; 
v_reuseFailAlloc_4227_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4227_, 0, v___x_4224_);
v___x_4226_ = v_reuseFailAlloc_4227_;
goto v_reusejp_4225_;
}
v_reusejp_4225_:
{
return v___x_4226_;
}
}
}
}
}
v___jp_4230_:
{
lean_object* v___x_4234_; 
v___x_4234_ = lean_st_ref_get(v___y_4233_);
if (lean_obj_tag(v_exportedInfo_x3f_4231_) == 0)
{
lean_object* v_env_4235_; lean_object* v___x_4236_; 
v_env_4235_ = lean_ctor_get(v___x_4234_, 0);
lean_inc_ref(v_env_4235_);
lean_dec(v___x_4234_);
v___x_4236_ = lean_box(0);
v___y_4201_ = v_exportedInfo_x3f_4231_;
v___y_4202_ = v___y_4233_;
v___y_4203_ = v___y_4232_;
v___y_4204_ = v_env_4235_;
v___y_4205_ = v___x_4236_;
goto v___jp_4200_;
}
else
{
lean_object* v_env_4237_; lean_object* v_val_4238_; uint8_t v___x_4239_; lean_object* v___x_4240_; lean_object* v___x_4241_; 
v_env_4237_ = lean_ctor_get(v___x_4234_, 0);
lean_inc_ref(v_env_4237_);
lean_dec(v___x_4234_);
v_val_4238_ = lean_ctor_get(v_exportedInfo_x3f_4231_, 0);
v___x_4239_ = l_Lean_ConstantKind_ofConstantInfo(v_val_4238_);
v___x_4240_ = lean_box(v___x_4239_);
v___x_4241_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4241_, 0, v___x_4240_);
v___y_4201_ = v_exportedInfo_x3f_4231_;
v___y_4202_ = v___y_4233_;
v___y_4203_ = v___y_4232_;
v___y_4204_ = v_env_4237_;
v___y_4205_ = v___x_4241_;
goto v___jp_4200_;
}
}
v___jp_4242_:
{
lean_object* v___x_4245_; 
lean_inc(v_fst_4195_);
v___x_4245_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4245_, 0, v_fst_4195_);
v_exportedInfo_x3f_4231_ = v___x_4245_;
v___y_4232_ = v___y_4243_;
v___y_4233_ = v___y_4244_;
goto v___jp_4230_;
}
v___jp_4246_:
{
lean_object* v___x_4249_; 
lean_inc(v_fst_4195_);
v___x_4249_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4249_, 0, v_fst_4195_);
v_exportedInfo_x3f_4231_ = v___x_4249_;
v___y_4232_ = v___y_4247_;
v___y_4233_ = v___y_4248_;
goto v___jp_4230_;
}
v___jp_4250_:
{
lean_object* v___x_4253_; uint8_t v___x_4254_; 
lean_inc(v_decl_4084_);
v___x_4253_ = l_Lean_Declaration_getTopLevelNames(v_decl_4084_);
v___x_4254_ = l_List_all___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__2(v___x_4253_);
lean_dec(v___x_4253_);
if (v___x_4254_ == 0)
{
lean_dec(v___x_4088_);
if (lean_obj_tag(v_exportedInfo_x3f_4090_) == 0)
{
lean_object* v_toCold_4255_; lean_object* v_options_4256_; uint8_t v_hasTrace_4257_; 
lean_dec_ref(v___x_4087_);
v_toCold_4255_ = lean_ctor_get(v___y_4251_, 0);
v_options_4256_ = lean_ctor_get(v_toCold_4255_, 2);
v_hasTrace_4257_ = lean_ctor_get_uint8(v_options_4256_, sizeof(void*)*1);
if (v_hasTrace_4257_ == 0)
{
lean_dec(v_cls_4086_);
v___y_4243_ = v___y_4251_;
v___y_4244_ = v___y_4252_;
goto v___jp_4242_;
}
else
{
lean_object* v_inheritedTraceOptions_4258_; lean_object* v___x_4259_; lean_object* v___x_4260_; uint8_t v___x_4261_; 
v_inheritedTraceOptions_4258_ = lean_ctor_get(v_toCold_4255_, 11);
v___x_4259_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0));
lean_inc(v_cls_4086_);
v___x_4260_ = l_Lean_Name_append(v___x_4259_, v_cls_4086_);
v___x_4261_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4258_, v_options_4256_, v___x_4260_);
lean_dec(v___x_4260_);
if (v___x_4261_ == 0)
{
lean_dec(v_cls_4086_);
v___y_4243_ = v___y_4251_;
v___y_4244_ = v___y_4252_;
goto v___jp_4242_;
}
else
{
lean_object* v___x_4262_; lean_object* v___x_4263_; 
v___x_4262_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3);
v___x_4263_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4086_, v___x_4262_, v___y_4251_, v___y_4252_);
if (lean_obj_tag(v___x_4263_) == 0)
{
lean_dec_ref_known(v___x_4263_, 1);
v___y_4243_ = v___y_4251_;
v___y_4244_ = v___y_4252_;
goto v___jp_4242_;
}
else
{
lean_del_object(v___x_4198_);
lean_dec(v_snd_4196_);
lean_dec(v_fst_4195_);
lean_dec(v_fst_4191_);
lean_dec(v_decl_4084_);
return v___x_4263_;
}
}
}
}
else
{
lean_object* v___x_4264_; lean_object* v_env_4265_; lean_object* v___x_4266_; lean_object* v___x_4267_; uint8_t v___x_4268_; lean_object* v___x_4269_; 
lean_dec(v_cls_4086_);
v___x_4264_ = lean_st_ref_get(v___y_4252_);
v_env_4265_ = lean_ctor_get(v___x_4264_, 0);
lean_inc_ref(v_env_4265_);
lean_dec(v___x_4264_);
v___x_4266_ = l___private_Lean_OriginalConstKind_0__Lean_privateConstKindsExt;
v___x_4267_ = lean_box(1);
v___x_4268_ = 0;
lean_inc(v_fst_4191_);
v___x_4269_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v___x_4266_, v_env_4265_, v_fst_4191_, v___x_4267_, v___x_4268_);
if (lean_obj_tag(v___x_4269_) == 0)
{
lean_object* v___x_4270_; lean_object* v_env_4271_; lean_object* v_nextMacroScope_4272_; lean_object* v_ngen_4273_; lean_object* v_auxDeclNGen_4274_; lean_object* v_traceState_4275_; lean_object* v_recordedDeps_4276_; lean_object* v_messages_4277_; lean_object* v_infoState_4278_; lean_object* v_snapshotTasks_4279_; lean_object* v___x_4281_; uint8_t v_isShared_4282_; uint8_t v_isSharedCheck_4288_; 
v___x_4270_ = lean_st_ref_take(v___y_4252_);
v_env_4271_ = lean_ctor_get(v___x_4270_, 0);
v_nextMacroScope_4272_ = lean_ctor_get(v___x_4270_, 1);
v_ngen_4273_ = lean_ctor_get(v___x_4270_, 2);
v_auxDeclNGen_4274_ = lean_ctor_get(v___x_4270_, 3);
v_traceState_4275_ = lean_ctor_get(v___x_4270_, 4);
v_recordedDeps_4276_ = lean_ctor_get(v___x_4270_, 6);
v_messages_4277_ = lean_ctor_get(v___x_4270_, 7);
v_infoState_4278_ = lean_ctor_get(v___x_4270_, 8);
v_snapshotTasks_4279_ = lean_ctor_get(v___x_4270_, 9);
v_isSharedCheck_4288_ = !lean_is_exclusive(v___x_4270_);
if (v_isSharedCheck_4288_ == 0)
{
lean_object* v_unused_4289_; 
v_unused_4289_ = lean_ctor_get(v___x_4270_, 5);
lean_dec(v_unused_4289_);
v___x_4281_ = v___x_4270_;
v_isShared_4282_ = v_isSharedCheck_4288_;
goto v_resetjp_4280_;
}
else
{
lean_inc(v_snapshotTasks_4279_);
lean_inc(v_infoState_4278_);
lean_inc(v_messages_4277_);
lean_inc(v_recordedDeps_4276_);
lean_inc(v_traceState_4275_);
lean_inc(v_auxDeclNGen_4274_);
lean_inc(v_ngen_4273_);
lean_inc(v_nextMacroScope_4272_);
lean_inc(v_env_4271_);
lean_dec(v___x_4270_);
v___x_4281_ = lean_box(0);
v_isShared_4282_ = v_isSharedCheck_4288_;
goto v_resetjp_4280_;
}
v_resetjp_4280_:
{
lean_object* v___x_4283_; lean_object* v___x_4285_; 
lean_inc(v_snd_4196_);
lean_inc(v_fst_4191_);
v___x_4283_ = l_Lean_MapDeclarationExtension_insert___redArg(v___x_4266_, v_env_4271_, v_fst_4191_, v_snd_4196_, v___x_4254_);
if (v_isShared_4282_ == 0)
{
lean_ctor_set(v___x_4281_, 5, v___x_4087_);
lean_ctor_set(v___x_4281_, 0, v___x_4283_);
v___x_4285_ = v___x_4281_;
goto v_reusejp_4284_;
}
else
{
lean_object* v_reuseFailAlloc_4287_; 
v_reuseFailAlloc_4287_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4287_, 0, v___x_4283_);
lean_ctor_set(v_reuseFailAlloc_4287_, 1, v_nextMacroScope_4272_);
lean_ctor_set(v_reuseFailAlloc_4287_, 2, v_ngen_4273_);
lean_ctor_set(v_reuseFailAlloc_4287_, 3, v_auxDeclNGen_4274_);
lean_ctor_set(v_reuseFailAlloc_4287_, 4, v_traceState_4275_);
lean_ctor_set(v_reuseFailAlloc_4287_, 5, v___x_4087_);
lean_ctor_set(v_reuseFailAlloc_4287_, 6, v_recordedDeps_4276_);
lean_ctor_set(v_reuseFailAlloc_4287_, 7, v_messages_4277_);
lean_ctor_set(v_reuseFailAlloc_4287_, 8, v_infoState_4278_);
lean_ctor_set(v_reuseFailAlloc_4287_, 9, v_snapshotTasks_4279_);
v___x_4285_ = v_reuseFailAlloc_4287_;
goto v_reusejp_4284_;
}
v_reusejp_4284_:
{
lean_object* v___x_4286_; 
v___x_4286_ = lean_st_ref_put(v___y_4252_, v___x_4285_);
v_exportedInfo_x3f_4231_ = v_exportedInfo_x3f_4090_;
v___y_4232_ = v___y_4251_;
v___y_4233_ = v___y_4252_;
goto v___jp_4230_;
}
}
}
else
{
lean_dec_ref_known(v___x_4269_, 1);
lean_dec_ref(v___x_4087_);
v_exportedInfo_x3f_4231_ = v_exportedInfo_x3f_4090_;
v___y_4232_ = v___y_4251_;
v___y_4233_ = v___y_4252_;
goto v___jp_4230_;
}
}
}
else
{
lean_object* v___x_4290_; lean_object* v___x_4291_; lean_object* v_a_4292_; uint8_t v___x_4293_; 
lean_dec(v_exportedInfo_x3f_4090_);
lean_dec_ref(v___x_4087_);
v___x_4290_ = l_Lean_ResolveName_backward_privateInPublic;
v___x_4291_ = l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3___redArg(v___x_4290_, v___y_4251_);
v_a_4292_ = lean_ctor_get(v___x_4291_, 0);
lean_inc(v_a_4292_);
lean_dec_ref(v___x_4291_);
v___x_4293_ = lean_unbox(v_a_4292_);
lean_dec(v_a_4292_);
if (v___x_4293_ == 0)
{
lean_object* v_toCold_4294_; lean_object* v_options_4295_; uint8_t v_hasTrace_4296_; 
v_toCold_4294_ = lean_ctor_get(v___y_4251_, 0);
v_options_4295_ = lean_ctor_get(v_toCold_4294_, 2);
v_hasTrace_4296_ = lean_ctor_get_uint8(v_options_4295_, sizeof(void*)*1);
if (v_hasTrace_4296_ == 0)
{
lean_dec(v_cls_4086_);
v_exportedInfo_x3f_4231_ = v___x_4088_;
v___y_4232_ = v___y_4251_;
v___y_4233_ = v___y_4252_;
goto v___jp_4230_;
}
else
{
lean_object* v_inheritedTraceOptions_4297_; lean_object* v___x_4298_; lean_object* v___x_4299_; uint8_t v___x_4300_; 
v_inheritedTraceOptions_4297_ = lean_ctor_get(v_toCold_4294_, 11);
v___x_4298_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0));
lean_inc(v_cls_4086_);
v___x_4299_ = l_Lean_Name_append(v___x_4298_, v_cls_4086_);
v___x_4300_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4297_, v_options_4295_, v___x_4299_);
lean_dec(v___x_4299_);
if (v___x_4300_ == 0)
{
lean_dec(v_cls_4086_);
v_exportedInfo_x3f_4231_ = v___x_4088_;
v___y_4232_ = v___y_4251_;
v___y_4233_ = v___y_4252_;
goto v___jp_4230_;
}
else
{
lean_object* v___x_4301_; lean_object* v___x_4302_; 
v___x_4301_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5);
v___x_4302_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4086_, v___x_4301_, v___y_4251_, v___y_4252_);
if (lean_obj_tag(v___x_4302_) == 0)
{
lean_dec_ref_known(v___x_4302_, 1);
v_exportedInfo_x3f_4231_ = v___x_4088_;
v___y_4232_ = v___y_4251_;
v___y_4233_ = v___y_4252_;
goto v___jp_4230_;
}
else
{
lean_del_object(v___x_4198_);
lean_dec(v_snd_4196_);
lean_dec(v_fst_4195_);
lean_dec(v_fst_4191_);
lean_dec(v___x_4088_);
lean_dec(v_decl_4084_);
return v___x_4302_;
}
}
}
}
else
{
lean_object* v_toCold_4303_; lean_object* v_options_4304_; uint8_t v_hasTrace_4305_; 
lean_dec(v___x_4088_);
v_toCold_4303_ = lean_ctor_get(v___y_4251_, 0);
v_options_4304_ = lean_ctor_get(v_toCold_4303_, 2);
v_hasTrace_4305_ = lean_ctor_get_uint8(v_options_4304_, sizeof(void*)*1);
if (v_hasTrace_4305_ == 0)
{
lean_dec(v_cls_4086_);
v___y_4247_ = v___y_4251_;
v___y_4248_ = v___y_4252_;
goto v___jp_4246_;
}
else
{
lean_object* v_inheritedTraceOptions_4306_; lean_object* v___x_4307_; lean_object* v___x_4308_; uint8_t v___x_4309_; 
v_inheritedTraceOptions_4306_ = lean_ctor_get(v_toCold_4303_, 11);
v___x_4307_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0));
lean_inc(v_cls_4086_);
v___x_4308_ = l_Lean_Name_append(v___x_4307_, v_cls_4086_);
v___x_4309_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4306_, v_options_4304_, v___x_4308_);
lean_dec(v___x_4308_);
if (v___x_4309_ == 0)
{
lean_dec(v_cls_4086_);
v___y_4247_ = v___y_4251_;
v___y_4248_ = v___y_4252_;
goto v___jp_4246_;
}
else
{
lean_object* v___x_4310_; lean_object* v___x_4311_; 
v___x_4310_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7);
v___x_4311_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4086_, v___x_4310_, v___y_4251_, v___y_4252_);
if (lean_obj_tag(v___x_4311_) == 0)
{
lean_dec_ref_known(v___x_4311_, 1);
v___y_4247_ = v___y_4251_;
v___y_4248_ = v___y_4252_;
goto v___jp_4246_;
}
else
{
lean_del_object(v___x_4198_);
lean_dec(v_snd_4196_);
lean_dec(v_fst_4195_);
lean_dec(v_fst_4191_);
lean_dec(v_decl_4084_);
return v___x_4311_;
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
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__14___boxed(lean_object* v_decl_4324_, lean_object* v___x_4325_, lean_object* v_cls_4326_, lean_object* v___x_4327_, lean_object* v___x_4328_, lean_object* v_____x_4329_, lean_object* v_exportedInfo_x3f_4330_, lean_object* v___y_4331_, lean_object* v___y_4332_, lean_object* v___y_4333_){
_start:
{
uint8_t v___x_55510__boxed_4334_; lean_object* v_res_4335_; 
v___x_55510__boxed_4334_ = lean_unbox(v___x_4325_);
v_res_4335_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__14(v_decl_4324_, v___x_55510__boxed_4334_, v_cls_4326_, v___x_4327_, v___x_4328_, v_____x_4329_, v_exportedInfo_x3f_4330_, v___y_4331_, v___y_4332_);
lean_dec(v___y_4332_);
lean_dec_ref(v___y_4331_);
return v_res_4335_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__11(lean_object* v___f_4336_, uint8_t v_forceExpose_4337_, lean_object* v___x_4338_, lean_object* v_cls_4339_, lean_object* v_defn_4340_, lean_object* v___y_4341_, lean_object* v___y_4342_){
_start:
{
lean_object* v_exportedInfo_x3f_4345_; lean_object* v___y_4346_; lean_object* v___y_4347_; lean_object* v___y_4357_; lean_object* v___y_4358_; lean_object* v___y_4359_; uint8_t v___y_4360_; lean_object* v___x_4364_; lean_object* v_env_4365_; lean_object* v___x_4366_; 
v___x_4364_ = lean_st_ref_get(v___y_4342_);
v_env_4365_ = lean_ctor_get(v___x_4364_, 0);
lean_inc_ref(v_env_4365_);
lean_dec(v___x_4364_);
v___x_4366_ = lean_st_ref_get(v___y_4342_);
if (v_forceExpose_4337_ == 0)
{
lean_object* v_env_4367_; lean_object* v___x_4368_; uint8_t v_isModule_4369_; 
v_env_4367_ = lean_ctor_get(v___x_4366_, 0);
lean_inc_ref(v_env_4367_);
lean_dec(v___x_4366_);
v___x_4368_ = l_Lean_Environment_header(v_env_4365_);
lean_dec_ref(v_env_4365_);
v_isModule_4369_ = lean_ctor_get_uint8(v___x_4368_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_4368_);
if (v_isModule_4369_ == 0)
{
lean_dec_ref(v_env_4367_);
lean_dec(v_cls_4339_);
v_exportedInfo_x3f_4345_ = v___x_4338_;
v___y_4346_ = v___y_4341_;
v___y_4347_ = v___y_4342_;
goto v___jp_4344_;
}
else
{
uint8_t v_isExporting_4370_; lean_object* v___y_4372_; lean_object* v___y_4373_; 
v_isExporting_4370_ = lean_ctor_get_uint8(v_env_4367_, sizeof(void*)*13);
lean_dec_ref(v_env_4367_);
if (v_isExporting_4370_ == 0)
{
lean_object* v_toCold_4378_; lean_object* v_options_4379_; uint8_t v_hasTrace_4380_; 
lean_dec(v___x_4338_);
v_toCold_4378_ = lean_ctor_get(v___y_4341_, 0);
v_options_4379_ = lean_ctor_get(v_toCold_4378_, 2);
v_hasTrace_4380_ = lean_ctor_get_uint8(v_options_4379_, sizeof(void*)*1);
if (v_hasTrace_4380_ == 0)
{
lean_dec(v_cls_4339_);
v___y_4372_ = v___y_4341_;
v___y_4373_ = v___y_4342_;
goto v___jp_4371_;
}
else
{
lean_object* v_inheritedTraceOptions_4381_; lean_object* v___x_4382_; lean_object* v___x_4383_; uint8_t v___x_4384_; 
v_inheritedTraceOptions_4381_ = lean_ctor_get(v_toCold_4378_, 11);
v___x_4382_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0));
lean_inc(v_cls_4339_);
v___x_4383_ = l_Lean_Name_append(v___x_4382_, v_cls_4339_);
v___x_4384_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4381_, v_options_4379_, v___x_4383_);
lean_dec(v___x_4383_);
if (v___x_4384_ == 0)
{
lean_dec(v_cls_4339_);
v___y_4372_ = v___y_4341_;
v___y_4373_ = v___y_4342_;
goto v___jp_4371_;
}
else
{
lean_object* v_toConstantVal_4385_; lean_object* v_name_4386_; lean_object* v___x_4387_; lean_object* v___x_4388_; lean_object* v___x_4389_; lean_object* v___x_4390_; lean_object* v___x_4391_; lean_object* v___x_4392_; 
v_toConstantVal_4385_ = lean_ctor_get(v_defn_4340_, 0);
v_name_4386_ = lean_ctor_get(v_toConstantVal_4385_, 0);
v___x_4387_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1);
lean_inc(v_name_4386_);
v___x_4388_ = l_Lean_MessageData_ofName(v_name_4386_);
v___x_4389_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4389_, 0, v___x_4387_);
lean_ctor_set(v___x_4389_, 1, v___x_4388_);
v___x_4390_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3);
v___x_4391_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4391_, 0, v___x_4389_);
lean_ctor_set(v___x_4391_, 1, v___x_4390_);
v___x_4392_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4339_, v___x_4391_, v___y_4341_, v___y_4342_);
if (lean_obj_tag(v___x_4392_) == 0)
{
lean_dec_ref_known(v___x_4392_, 1);
v___y_4372_ = v___y_4341_;
v___y_4373_ = v___y_4342_;
goto v___jp_4371_;
}
else
{
lean_dec_ref(v_defn_4340_);
lean_dec_ref(v___f_4336_);
return v___x_4392_;
}
}
}
}
else
{
lean_dec(v_cls_4339_);
v_exportedInfo_x3f_4345_ = v___x_4338_;
v___y_4346_ = v___y_4341_;
v___y_4347_ = v___y_4342_;
goto v___jp_4344_;
}
v___jp_4371_:
{
lean_object* v_toConstantVal_4374_; uint8_t v_safety_4375_; uint8_t v___x_4376_; uint8_t v___x_4377_; 
v_toConstantVal_4374_ = lean_ctor_get(v_defn_4340_, 0);
v_safety_4375_ = lean_ctor_get_uint8(v_defn_4340_, sizeof(void*)*4);
v___x_4376_ = 1;
v___x_4377_ = l_Lean_instBEqDefinitionSafety_beq(v_safety_4375_, v___x_4376_);
if (v___x_4377_ == 0)
{
lean_inc_ref(v_toConstantVal_4374_);
v___y_4357_ = v_toConstantVal_4374_;
v___y_4358_ = v___y_4372_;
v___y_4359_ = v___y_4373_;
v___y_4360_ = v_isModule_4369_;
goto v___jp_4356_;
}
else
{
lean_inc_ref(v_toConstantVal_4374_);
v___y_4357_ = v_toConstantVal_4374_;
v___y_4358_ = v___y_4372_;
v___y_4359_ = v___y_4373_;
v___y_4360_ = v_isExporting_4370_;
goto v___jp_4356_;
}
}
}
}
else
{
lean_dec(v___x_4366_);
lean_dec_ref(v_env_4365_);
lean_dec(v_cls_4339_);
v_exportedInfo_x3f_4345_ = v___x_4338_;
v___y_4346_ = v___y_4341_;
v___y_4347_ = v___y_4342_;
goto v___jp_4344_;
}
v___jp_4344_:
{
lean_object* v_toConstantVal_4348_; lean_object* v_name_4349_; lean_object* v___x_4350_; uint8_t v___x_4351_; lean_object* v___x_4352_; lean_object* v___x_4353_; lean_object* v___x_4354_; lean_object* v___x_4355_; 
v_toConstantVal_4348_ = lean_ctor_get(v_defn_4340_, 0);
v_name_4349_ = lean_ctor_get(v_toConstantVal_4348_, 0);
lean_inc(v_name_4349_);
v___x_4350_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4350_, 0, v_defn_4340_);
v___x_4351_ = 0;
v___x_4352_ = lean_box(v___x_4351_);
v___x_4353_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4353_, 0, v___x_4350_);
lean_ctor_set(v___x_4353_, 1, v___x_4352_);
v___x_4354_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4354_, 0, v_name_4349_);
lean_ctor_set(v___x_4354_, 1, v___x_4353_);
lean_inc(v___y_4347_);
lean_inc_ref(v___y_4346_);
v___x_4355_ = lean_apply_5(v___f_4336_, v___x_4354_, v_exportedInfo_x3f_4345_, v___y_4346_, v___y_4347_, lean_box(0));
return v___x_4355_;
}
v___jp_4356_:
{
lean_object* v___x_4361_; lean_object* v___x_4362_; lean_object* v___x_4363_; 
v___x_4361_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4361_, 0, v___y_4357_);
lean_ctor_set_uint8(v___x_4361_, sizeof(void*)*1, v___y_4360_);
v___x_4362_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4362_, 0, v___x_4361_);
v___x_4363_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4363_, 0, v___x_4362_);
v_exportedInfo_x3f_4345_ = v___x_4363_;
v___y_4346_ = v___y_4358_;
v___y_4347_ = v___y_4359_;
goto v___jp_4344_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__11___boxed(lean_object* v___f_4393_, lean_object* v_forceExpose_4394_, lean_object* v___x_4395_, lean_object* v_cls_4396_, lean_object* v_defn_4397_, lean_object* v___y_4398_, lean_object* v___y_4399_, lean_object* v___y_4400_){
_start:
{
uint8_t v_forceExpose_boxed_4401_; lean_object* v_res_4402_; 
v_forceExpose_boxed_4401_ = lean_unbox(v_forceExpose_4394_);
v_res_4402_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__11(v___f_4393_, v_forceExpose_boxed_4401_, v___x_4395_, v_cls_4396_, v_defn_4397_, v___y_4398_, v___y_4399_);
lean_dec(v___y_4399_);
lean_dec_ref(v___y_4398_);
return v_res_4402_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__13(lean_object* v_val_4403_, lean_object* v___f_4404_, lean_object* v_____r_4405_, lean_object* v___y_4406_, lean_object* v___y_4407_){
_start:
{
lean_object* v_toConstantVal_4409_; uint8_t v___x_4410_; lean_object* v___x_4411_; lean_object* v___x_4412_; lean_object* v___x_4413_; lean_object* v___x_4414_; lean_object* v___x_4415_; 
v_toConstantVal_4409_ = lean_ctor_get(v_val_4403_, 0);
v___x_4410_ = 0;
lean_inc_ref(v_toConstantVal_4409_);
v___x_4411_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4411_, 0, v_toConstantVal_4409_);
lean_ctor_set_uint8(v___x_4411_, sizeof(void*)*1, v___x_4410_);
v___x_4412_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4412_, 0, v___x_4411_);
v___x_4413_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4413_, 0, v___x_4412_);
v___x_4414_ = lean_box(0);
lean_inc(v___y_4407_);
lean_inc_ref(v___y_4406_);
v___x_4415_ = lean_apply_5(v___f_4404_, v___x_4414_, v___x_4413_, v___y_4406_, v___y_4407_, lean_box(0));
return v___x_4415_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__13___boxed(lean_object* v_val_4416_, lean_object* v___f_4417_, lean_object* v_____r_4418_, lean_object* v___y_4419_, lean_object* v___y_4420_, lean_object* v___y_4421_){
_start:
{
lean_object* v_res_4422_; 
v_res_4422_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__13(v_val_4416_, v___f_4417_, v_____r_4418_, v___y_4419_, v___y_4420_);
lean_dec(v___y_4420_);
lean_dec_ref(v___y_4419_);
lean_dec_ref(v_val_4416_);
return v_res_4422_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__1(lean_object* v_x_4423_, lean_object* v_x_4424_){
_start:
{
if (lean_obj_tag(v_x_4424_) == 0)
{
return v_x_4423_;
}
else
{
lean_object* v_head_4425_; lean_object* v_tail_4426_; lean_object* v___x_4427_; 
v_head_4425_ = lean_ctor_get(v_x_4424_, 0);
lean_inc(v_head_4425_);
v_tail_4426_ = lean_ctor_get(v_x_4424_, 1);
lean_inc(v_tail_4426_);
lean_dec_ref_known(v_x_4424_, 2);
v___x_4427_ = l___private_Lean_AddDecl_0__Lean_registerNamePrefixes(v_x_4423_, v_head_4425_);
v_x_4423_ = v___x_4427_;
v_x_4424_ = v_tail_4426_;
goto _start;
}
}
}
static lean_object* _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0(void){
_start:
{
lean_object* v_cls_4429_; lean_object* v___x_4430_; lean_object* v___x_4431_; 
v_cls_4429_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_initFn___closed__1_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2_));
v___x_4430_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__0));
v___x_4431_ = l_Lean_Name_append(v___x_4430_, v_cls_4429_);
return v___x_4431_;
}
}
static lean_object* _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__2(void){
_start:
{
lean_object* v___x_4433_; lean_object* v___x_4434_; 
v___x_4433_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__1));
v___x_4434_ = l_Lean_stringToMessageData(v___x_4433_);
return v___x_4434_;
}
}
static lean_object* _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__4(void){
_start:
{
lean_object* v___x_4436_; lean_object* v___x_4437_; 
v___x_4436_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__3));
v___x_4437_ = l_Lean_stringToMessageData(v___x_4436_);
return v___x_4437_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore(lean_object* v_decl_4438_, uint8_t v_forceExpose_4439_, lean_object* v_a_4440_, lean_object* v_a_4441_){
_start:
{
lean_object* v___y_4444_; lean_object* v___y_4445_; lean_object* v_a_4446_; lean_object* v___y_4457_; lean_object* v___y_4458_; lean_object* v_a_4459_; lean_object* v_toCold_4469_; lean_object* v_options_4470_; lean_object* v_inheritedTraceOptions_4471_; uint8_t v_hasTrace_4472_; lean_object* v___y_4474_; lean_object* v___y_4475_; lean_object* v___y_4476_; lean_object* v___y_4477_; uint8_t v___y_4478_; lean_object* v___y_4479_; lean_object* v___y_4480_; lean_object* v___y_4481_; lean_object* v___y_4482_; lean_object* v___y_4483_; lean_object* v___y_4484_; lean_object* v___y_4485_; lean_object* v___y_4557_; lean_object* v___y_4558_; lean_object* v___y_4559_; uint8_t v___y_4560_; lean_object* v___y_4561_; lean_object* v___y_4562_; lean_object* v___y_4563_; lean_object* v___y_4564_; uint8_t v___y_4587_; lean_object* v___y_4588_; lean_object* v___y_4589_; lean_object* v_exportedInfo_x3f_4590_; lean_object* v___y_4591_; lean_object* v___y_4592_; uint8_t v___y_4602_; lean_object* v___y_4603_; lean_object* v___y_4604_; lean_object* v___y_4605_; lean_object* v___y_4606_; uint8_t v___y_4609_; lean_object* v___y_4610_; lean_object* v___y_4611_; lean_object* v___y_4612_; lean_object* v___y_4613_; lean_object* v_cls_4615_; lean_object* v___y_4617_; lean_object* v_options_4618_; lean_object* v_inheritedTraceOptions_4619_; lean_object* v___y_4620_; 
v_toCold_4469_ = lean_ctor_get(v_a_4440_, 0);
v_options_4470_ = lean_ctor_get(v_toCold_4469_, 2);
v_inheritedTraceOptions_4471_ = lean_ctor_get(v_toCold_4469_, 11);
v_hasTrace_4472_ = lean_ctor_get_uint8(v_options_4470_, sizeof(void*)*1);
v_cls_4615_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_initFn___closed__1_00___x40_Lean_AddDecl_337188874____hygCtx___hyg_2_));
if (v_hasTrace_4472_ == 0)
{
lean_object* v___x_4627_; lean_object* v_env_4628_; lean_object* v_nextMacroScope_4629_; lean_object* v_ngen_4630_; lean_object* v_auxDeclNGen_4631_; lean_object* v_traceState_4632_; lean_object* v_recordedDeps_4633_; lean_object* v_messages_4634_; lean_object* v_infoState_4635_; lean_object* v_snapshotTasks_4636_; lean_object* v___x_4638_; uint8_t v_isShared_4639_; uint8_t v_isSharedCheck_4837_; 
v___x_4627_ = lean_st_ref_take(v_a_4441_);
v_env_4628_ = lean_ctor_get(v___x_4627_, 0);
v_nextMacroScope_4629_ = lean_ctor_get(v___x_4627_, 1);
v_ngen_4630_ = lean_ctor_get(v___x_4627_, 2);
v_auxDeclNGen_4631_ = lean_ctor_get(v___x_4627_, 3);
v_traceState_4632_ = lean_ctor_get(v___x_4627_, 4);
v_recordedDeps_4633_ = lean_ctor_get(v___x_4627_, 6);
v_messages_4634_ = lean_ctor_get(v___x_4627_, 7);
v_infoState_4635_ = lean_ctor_get(v___x_4627_, 8);
v_snapshotTasks_4636_ = lean_ctor_get(v___x_4627_, 9);
v_isSharedCheck_4837_ = !lean_is_exclusive(v___x_4627_);
if (v_isSharedCheck_4837_ == 0)
{
lean_object* v_unused_4838_; 
v_unused_4838_ = lean_ctor_get(v___x_4627_, 5);
lean_dec(v_unused_4838_);
v___x_4638_ = v___x_4627_;
v_isShared_4639_ = v_isSharedCheck_4837_;
goto v_resetjp_4637_;
}
else
{
lean_inc(v_snapshotTasks_4636_);
lean_inc(v_infoState_4635_);
lean_inc(v_messages_4634_);
lean_inc(v_recordedDeps_4633_);
lean_inc(v_traceState_4632_);
lean_inc(v_auxDeclNGen_4631_);
lean_inc(v_ngen_4630_);
lean_inc(v_nextMacroScope_4629_);
lean_inc(v_env_4628_);
lean_dec(v___x_4627_);
v___x_4638_ = lean_box(0);
v_isShared_4639_ = v_isSharedCheck_4837_;
goto v_resetjp_4637_;
}
v_resetjp_4637_:
{
lean_object* v___x_4640_; lean_object* v___x_4641_; lean_object* v___x_4642_; lean_object* v___x_4644_; 
lean_inc(v_decl_4438_);
v___x_4640_ = l_Lean_Declaration_getNames(v_decl_4438_);
v___x_4641_ = l_List_foldl___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__1(v_env_4628_, v___x_4640_);
v___x_4642_ = lean_obj_once(&l_Lean_snapshotEnvLinterOptions___closed__2, &l_Lean_snapshotEnvLinterOptions___closed__2_once, _init_l_Lean_snapshotEnvLinterOptions___closed__2);
if (v_isShared_4639_ == 0)
{
lean_ctor_set(v___x_4638_, 5, v___x_4642_);
lean_ctor_set(v___x_4638_, 0, v___x_4641_);
v___x_4644_ = v___x_4638_;
goto v_reusejp_4643_;
}
else
{
lean_object* v_reuseFailAlloc_4836_; 
v_reuseFailAlloc_4836_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4836_, 0, v___x_4641_);
lean_ctor_set(v_reuseFailAlloc_4836_, 1, v_nextMacroScope_4629_);
lean_ctor_set(v_reuseFailAlloc_4836_, 2, v_ngen_4630_);
lean_ctor_set(v_reuseFailAlloc_4836_, 3, v_auxDeclNGen_4631_);
lean_ctor_set(v_reuseFailAlloc_4836_, 4, v_traceState_4632_);
lean_ctor_set(v_reuseFailAlloc_4836_, 5, v___x_4642_);
lean_ctor_set(v_reuseFailAlloc_4836_, 6, v_recordedDeps_4633_);
lean_ctor_set(v_reuseFailAlloc_4836_, 7, v_messages_4634_);
lean_ctor_set(v_reuseFailAlloc_4836_, 8, v_infoState_4635_);
lean_ctor_set(v_reuseFailAlloc_4836_, 9, v_snapshotTasks_4636_);
v___x_4644_ = v_reuseFailAlloc_4836_;
goto v_reusejp_4643_;
}
v_reusejp_4643_:
{
lean_object* v___x_4645_; lean_object* v___x_4646_; lean_object* v___y_4648_; uint8_t v___y_4649_; lean_object* v___y_4650_; lean_object* v___y_4651_; lean_object* v___y_4652_; lean_object* v___y_4653_; lean_object* v_fst_4712_; lean_object* v_fst_4713_; uint8_t v_snd_4714_; lean_object* v_exportedInfo_x3f_4715_; lean_object* v___y_4716_; lean_object* v___y_4717_; lean_object* v___y_4727_; lean_object* v_exportedInfo_x3f_4728_; lean_object* v___y_4729_; lean_object* v___y_4730_; lean_object* v___y_4736_; lean_object* v___y_4737_; lean_object* v___y_4738_; lean_object* v___y_4739_; uint8_t v___y_4740_; lean_object* v___y_4745_; lean_object* v_toConstantVal_4746_; uint8_t v_safety_4747_; uint8_t v___y_4748_; lean_object* v___y_4749_; lean_object* v___y_4750_; lean_object* v___y_4754_; uint8_t v___y_4755_; lean_object* v___y_4756_; lean_object* v___y_4757_; lean_object* v_defn_4761_; lean_object* v___y_4762_; lean_object* v___y_4763_; 
v___x_4645_ = lean_st_ref_put(v_a_4441_, v___x_4644_);
v___x_4646_ = lean_box(0);
switch(lean_obj_tag(v_decl_4438_))
{
case 2:
{
lean_object* v_val_4786_; lean_object* v_exportedInfo_x3f_4788_; lean_object* v___y_4789_; lean_object* v___y_4790_; lean_object* v___x_4795_; 
v_val_4786_ = lean_ctor_get(v_decl_4438_, 0);
v___x_4795_ = lean_st_ref_get(v_a_4441_);
if (v_forceExpose_4439_ == 0)
{
lean_object* v_env_4796_; lean_object* v___x_4797_; uint8_t v_isModule_4798_; 
v_env_4796_ = lean_ctor_get(v___x_4795_, 0);
lean_inc_ref(v_env_4796_);
lean_dec(v___x_4795_);
v___x_4797_ = l_Lean_Environment_header(v_env_4796_);
lean_dec_ref(v_env_4796_);
v_isModule_4798_ = lean_ctor_get_uint8(v___x_4797_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_4797_);
if (v_isModule_4798_ == 0)
{
v_exportedInfo_x3f_4788_ = v___x_4646_;
v___y_4789_ = v_a_4440_;
v___y_4790_ = v_a_4441_;
goto v___jp_4787_;
}
else
{
lean_object* v_toConstantVal_4799_; lean_object* v___x_4800_; lean_object* v___x_4801_; lean_object* v___x_4802_; 
v_toConstantVal_4799_ = lean_ctor_get(v_val_4786_, 0);
lean_inc_ref(v_toConstantVal_4799_);
v___x_4800_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4800_, 0, v_toConstantVal_4799_);
lean_ctor_set_uint8(v___x_4800_, sizeof(void*)*1, v_hasTrace_4472_);
v___x_4801_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4801_, 0, v___x_4800_);
v___x_4802_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4802_, 0, v___x_4801_);
v_exportedInfo_x3f_4788_ = v___x_4802_;
v___y_4789_ = v_a_4440_;
v___y_4790_ = v_a_4441_;
goto v___jp_4787_;
}
}
else
{
lean_dec(v___x_4795_);
v_exportedInfo_x3f_4788_ = v___x_4646_;
v___y_4789_ = v_a_4440_;
v___y_4790_ = v_a_4441_;
goto v___jp_4787_;
}
v___jp_4787_:
{
lean_object* v_toConstantVal_4791_; lean_object* v_name_4792_; lean_object* v___x_4793_; uint8_t v___x_4794_; 
v_toConstantVal_4791_ = lean_ctor_get(v_val_4786_, 0);
v_name_4792_ = lean_ctor_get(v_toConstantVal_4791_, 0);
lean_inc_ref(v_val_4786_);
v___x_4793_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_4793_, 0, v_val_4786_);
v___x_4794_ = 1;
lean_inc(v_name_4792_);
v_fst_4712_ = v_name_4792_;
v_fst_4713_ = v___x_4793_;
v_snd_4714_ = v___x_4794_;
v_exportedInfo_x3f_4715_ = v_exportedInfo_x3f_4788_;
v___y_4716_ = v___y_4789_;
v___y_4717_ = v___y_4790_;
goto v___jp_4711_;
}
}
case 1:
{
lean_object* v_val_4803_; 
v_val_4803_ = lean_ctor_get(v_decl_4438_, 0);
lean_inc_ref(v_val_4803_);
v_defn_4761_ = v_val_4803_;
v___y_4762_ = v_a_4440_;
v___y_4763_ = v_a_4441_;
goto v___jp_4760_;
}
case 5:
{
lean_object* v_defns_4804_; 
v_defns_4804_ = lean_ctor_get(v_decl_4438_, 0);
if (lean_obj_tag(v_defns_4804_) == 1)
{
lean_object* v_tail_4805_; 
v_tail_4805_ = lean_ctor_get(v_defns_4804_, 1);
if (lean_obj_tag(v_tail_4805_) == 0)
{
lean_object* v_head_4806_; 
v_head_4806_ = lean_ctor_get(v_defns_4804_, 0);
lean_inc(v_head_4806_);
v_defn_4761_ = v_head_4806_;
v___y_4762_ = v_a_4440_;
v___y_4763_ = v_a_4441_;
goto v___jp_4760_;
}
else
{
lean_object* v___x_4807_; 
v___x_4807_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_4438_, v_a_4440_, v_a_4441_);
return v___x_4807_;
}
}
else
{
lean_object* v___x_4808_; 
v___x_4808_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_4438_, v_a_4440_, v_a_4441_);
return v___x_4808_;
}
}
case 3:
{
lean_object* v_val_4809_; lean_object* v_exportedInfo_x3f_4811_; lean_object* v___y_4812_; lean_object* v___y_4813_; lean_object* v___x_4818_; lean_object* v_env_4819_; lean_object* v___x_4820_; 
v_val_4809_ = lean_ctor_get(v_decl_4438_, 0);
v___x_4818_ = lean_st_ref_get(v_a_4441_);
v_env_4819_ = lean_ctor_get(v___x_4818_, 0);
lean_inc_ref(v_env_4819_);
lean_dec(v___x_4818_);
v___x_4820_ = lean_st_ref_get(v_a_4441_);
if (v_forceExpose_4439_ == 0)
{
lean_object* v_env_4821_; lean_object* v___x_4822_; uint8_t v_isModule_4823_; 
v_env_4821_ = lean_ctor_get(v___x_4820_, 0);
lean_inc_ref(v_env_4821_);
lean_dec(v___x_4820_);
v___x_4822_ = l_Lean_Environment_header(v_env_4819_);
lean_dec_ref(v_env_4819_);
v_isModule_4823_ = lean_ctor_get_uint8(v___x_4822_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_4822_);
if (v_isModule_4823_ == 0)
{
lean_dec_ref(v_env_4821_);
v_exportedInfo_x3f_4811_ = v___x_4646_;
v___y_4812_ = v_a_4440_;
v___y_4813_ = v_a_4441_;
goto v___jp_4810_;
}
else
{
uint8_t v_isExporting_4824_; 
v_isExporting_4824_ = lean_ctor_get_uint8(v_env_4821_, sizeof(void*)*13);
lean_dec_ref(v_env_4821_);
if (v_isExporting_4824_ == 0)
{
lean_object* v_toConstantVal_4825_; uint8_t v_isUnsafe_4826_; lean_object* v___x_4827_; lean_object* v___x_4828_; lean_object* v___x_4829_; 
v_toConstantVal_4825_ = lean_ctor_get(v_val_4809_, 0);
v_isUnsafe_4826_ = lean_ctor_get_uint8(v_val_4809_, sizeof(void*)*3);
lean_inc_ref(v_toConstantVal_4825_);
v___x_4827_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4827_, 0, v_toConstantVal_4825_);
lean_ctor_set_uint8(v___x_4827_, sizeof(void*)*1, v_isUnsafe_4826_);
v___x_4828_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4828_, 0, v___x_4827_);
v___x_4829_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4829_, 0, v___x_4828_);
v_exportedInfo_x3f_4811_ = v___x_4829_;
v___y_4812_ = v_a_4440_;
v___y_4813_ = v_a_4441_;
goto v___jp_4810_;
}
else
{
v_exportedInfo_x3f_4811_ = v___x_4646_;
v___y_4812_ = v_a_4440_;
v___y_4813_ = v_a_4441_;
goto v___jp_4810_;
}
}
}
else
{
lean_dec(v___x_4820_);
lean_dec_ref(v_env_4819_);
v_exportedInfo_x3f_4811_ = v___x_4646_;
v___y_4812_ = v_a_4440_;
v___y_4813_ = v_a_4441_;
goto v___jp_4810_;
}
v___jp_4810_:
{
lean_object* v_toConstantVal_4814_; lean_object* v_name_4815_; lean_object* v___x_4816_; uint8_t v___x_4817_; 
v_toConstantVal_4814_ = lean_ctor_get(v_val_4809_, 0);
v_name_4815_ = lean_ctor_get(v_toConstantVal_4814_, 0);
lean_inc_ref(v_val_4809_);
v___x_4816_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4816_, 0, v_val_4809_);
v___x_4817_ = 3;
lean_inc(v_name_4815_);
v_fst_4712_ = v_name_4815_;
v_fst_4713_ = v___x_4816_;
v_snd_4714_ = v___x_4817_;
v_exportedInfo_x3f_4715_ = v_exportedInfo_x3f_4811_;
v___y_4716_ = v___y_4812_;
v___y_4717_ = v___y_4813_;
goto v___jp_4711_;
}
}
case 0:
{
lean_object* v_val_4830_; lean_object* v_toConstantVal_4831_; lean_object* v_name_4832_; lean_object* v___x_4833_; uint8_t v___x_4834_; 
v_val_4830_ = lean_ctor_get(v_decl_4438_, 0);
v_toConstantVal_4831_ = lean_ctor_get(v_val_4830_, 0);
v_name_4832_ = lean_ctor_get(v_toConstantVal_4831_, 0);
lean_inc_ref(v_val_4830_);
v___x_4833_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4833_, 0, v_val_4830_);
v___x_4834_ = 2;
lean_inc(v_name_4832_);
v_fst_4712_ = v_name_4832_;
v_fst_4713_ = v___x_4833_;
v_snd_4714_ = v___x_4834_;
v_exportedInfo_x3f_4715_ = v___x_4646_;
v___y_4716_ = v_a_4440_;
v___y_4717_ = v_a_4441_;
goto v___jp_4711_;
}
default: 
{
lean_object* v___x_4835_; 
v___x_4835_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_4438_, v_a_4440_, v_a_4441_);
return v___x_4835_;
}
}
v___jp_4647_:
{
lean_object* v___x_4654_; uint8_t v___x_4655_; 
lean_inc(v_decl_4438_);
v___x_4654_ = l_Lean_Declaration_getTopLevelNames(v_decl_4438_);
v___x_4655_ = l_List_all___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__2(v___x_4654_);
lean_dec(v___x_4654_);
if (v___x_4655_ == 0)
{
if (lean_obj_tag(v___y_4648_) == 0)
{
lean_object* v_toCold_4656_; lean_object* v_options_4657_; uint8_t v_hasTrace_4658_; 
v_toCold_4656_ = lean_ctor_get(v___y_4652_, 0);
v_options_4657_ = lean_ctor_get(v_toCold_4656_, 2);
v_hasTrace_4658_ = lean_ctor_get_uint8(v_options_4657_, sizeof(void*)*1);
if (v_hasTrace_4658_ == 0)
{
v___y_4609_ = v___y_4649_;
v___y_4610_ = v___y_4650_;
v___y_4611_ = v___y_4651_;
v___y_4612_ = v___y_4652_;
v___y_4613_ = v___y_4653_;
goto v___jp_4608_;
}
else
{
lean_object* v_inheritedTraceOptions_4659_; lean_object* v___x_4660_; uint8_t v___x_4661_; 
v_inheritedTraceOptions_4659_ = lean_ctor_get(v_toCold_4656_, 11);
v___x_4660_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0, &l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0);
v___x_4661_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4659_, v_options_4657_, v___x_4660_);
if (v___x_4661_ == 0)
{
v___y_4609_ = v___y_4649_;
v___y_4610_ = v___y_4650_;
v___y_4611_ = v___y_4651_;
v___y_4612_ = v___y_4652_;
v___y_4613_ = v___y_4653_;
goto v___jp_4608_;
}
else
{
lean_object* v___x_4662_; lean_object* v___x_4663_; 
v___x_4662_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3);
v___x_4663_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4615_, v___x_4662_, v___y_4652_, v___y_4653_);
if (lean_obj_tag(v___x_4663_) == 0)
{
lean_dec_ref_known(v___x_4663_, 1);
v___y_4609_ = v___y_4649_;
v___y_4610_ = v___y_4650_;
v___y_4611_ = v___y_4651_;
v___y_4612_ = v___y_4652_;
v___y_4613_ = v___y_4653_;
goto v___jp_4608_;
}
else
{
lean_dec(v___y_4651_);
lean_dec_ref(v___y_4650_);
lean_dec(v_decl_4438_);
return v___x_4663_;
}
}
}
}
else
{
lean_object* v___x_4664_; lean_object* v_env_4665_; lean_object* v___x_4666_; lean_object* v___x_4667_; uint8_t v___x_4668_; lean_object* v___x_4669_; 
v___x_4664_ = lean_st_ref_get(v___y_4653_);
v_env_4665_ = lean_ctor_get(v___x_4664_, 0);
lean_inc_ref(v_env_4665_);
lean_dec(v___x_4664_);
v___x_4666_ = l___private_Lean_OriginalConstKind_0__Lean_privateConstKindsExt;
v___x_4667_ = lean_box(1);
v___x_4668_ = 0;
lean_inc(v___y_4651_);
v___x_4669_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v___x_4666_, v_env_4665_, v___y_4651_, v___x_4667_, v___x_4668_);
if (lean_obj_tag(v___x_4669_) == 0)
{
lean_object* v___x_4670_; lean_object* v_env_4671_; lean_object* v_nextMacroScope_4672_; lean_object* v_ngen_4673_; lean_object* v_auxDeclNGen_4674_; lean_object* v_traceState_4675_; lean_object* v_recordedDeps_4676_; lean_object* v_messages_4677_; lean_object* v_infoState_4678_; lean_object* v_snapshotTasks_4679_; lean_object* v___x_4681_; uint8_t v_isShared_4682_; uint8_t v_isSharedCheck_4689_; 
v___x_4670_ = lean_st_ref_take(v___y_4653_);
v_env_4671_ = lean_ctor_get(v___x_4670_, 0);
v_nextMacroScope_4672_ = lean_ctor_get(v___x_4670_, 1);
v_ngen_4673_ = lean_ctor_get(v___x_4670_, 2);
v_auxDeclNGen_4674_ = lean_ctor_get(v___x_4670_, 3);
v_traceState_4675_ = lean_ctor_get(v___x_4670_, 4);
v_recordedDeps_4676_ = lean_ctor_get(v___x_4670_, 6);
v_messages_4677_ = lean_ctor_get(v___x_4670_, 7);
v_infoState_4678_ = lean_ctor_get(v___x_4670_, 8);
v_snapshotTasks_4679_ = lean_ctor_get(v___x_4670_, 9);
v_isSharedCheck_4689_ = !lean_is_exclusive(v___x_4670_);
if (v_isSharedCheck_4689_ == 0)
{
lean_object* v_unused_4690_; 
v_unused_4690_ = lean_ctor_get(v___x_4670_, 5);
lean_dec(v_unused_4690_);
v___x_4681_ = v___x_4670_;
v_isShared_4682_ = v_isSharedCheck_4689_;
goto v_resetjp_4680_;
}
else
{
lean_inc(v_snapshotTasks_4679_);
lean_inc(v_infoState_4678_);
lean_inc(v_messages_4677_);
lean_inc(v_recordedDeps_4676_);
lean_inc(v_traceState_4675_);
lean_inc(v_auxDeclNGen_4674_);
lean_inc(v_ngen_4673_);
lean_inc(v_nextMacroScope_4672_);
lean_inc(v_env_4671_);
lean_dec(v___x_4670_);
v___x_4681_ = lean_box(0);
v_isShared_4682_ = v_isSharedCheck_4689_;
goto v_resetjp_4680_;
}
v_resetjp_4680_:
{
lean_object* v___x_4683_; lean_object* v___x_4684_; lean_object* v___x_4686_; 
v___x_4683_ = lean_box(v___y_4649_);
lean_inc(v___y_4651_);
v___x_4684_ = l_Lean_MapDeclarationExtension_insert___redArg(v___x_4666_, v_env_4671_, v___y_4651_, v___x_4683_, v___x_4655_);
if (v_isShared_4682_ == 0)
{
lean_ctor_set(v___x_4681_, 5, v___x_4642_);
lean_ctor_set(v___x_4681_, 0, v___x_4684_);
v___x_4686_ = v___x_4681_;
goto v_reusejp_4685_;
}
else
{
lean_object* v_reuseFailAlloc_4688_; 
v_reuseFailAlloc_4688_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4688_, 0, v___x_4684_);
lean_ctor_set(v_reuseFailAlloc_4688_, 1, v_nextMacroScope_4672_);
lean_ctor_set(v_reuseFailAlloc_4688_, 2, v_ngen_4673_);
lean_ctor_set(v_reuseFailAlloc_4688_, 3, v_auxDeclNGen_4674_);
lean_ctor_set(v_reuseFailAlloc_4688_, 4, v_traceState_4675_);
lean_ctor_set(v_reuseFailAlloc_4688_, 5, v___x_4642_);
lean_ctor_set(v_reuseFailAlloc_4688_, 6, v_recordedDeps_4676_);
lean_ctor_set(v_reuseFailAlloc_4688_, 7, v_messages_4677_);
lean_ctor_set(v_reuseFailAlloc_4688_, 8, v_infoState_4678_);
lean_ctor_set(v_reuseFailAlloc_4688_, 9, v_snapshotTasks_4679_);
v___x_4686_ = v_reuseFailAlloc_4688_;
goto v_reusejp_4685_;
}
v_reusejp_4685_:
{
lean_object* v___x_4687_; 
v___x_4687_ = lean_st_ref_put(v___y_4653_, v___x_4686_);
v___y_4587_ = v___y_4649_;
v___y_4588_ = v___y_4650_;
v___y_4589_ = v___y_4651_;
v_exportedInfo_x3f_4590_ = v___y_4648_;
v___y_4591_ = v___y_4652_;
v___y_4592_ = v___y_4653_;
goto v___jp_4586_;
}
}
}
else
{
lean_dec_ref_known(v___x_4669_, 1);
v___y_4587_ = v___y_4649_;
v___y_4588_ = v___y_4650_;
v___y_4589_ = v___y_4651_;
v_exportedInfo_x3f_4590_ = v___y_4648_;
v___y_4591_ = v___y_4652_;
v___y_4592_ = v___y_4653_;
goto v___jp_4586_;
}
}
}
else
{
lean_object* v___x_4691_; lean_object* v___x_4692_; lean_object* v_a_4693_; uint8_t v___x_4694_; 
lean_dec(v___y_4648_);
v___x_4691_ = l_Lean_ResolveName_backward_privateInPublic;
v___x_4692_ = l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3___redArg(v___x_4691_, v___y_4652_);
v_a_4693_ = lean_ctor_get(v___x_4692_, 0);
lean_inc(v_a_4693_);
lean_dec_ref(v___x_4692_);
v___x_4694_ = lean_unbox(v_a_4693_);
lean_dec(v_a_4693_);
if (v___x_4694_ == 0)
{
lean_object* v_toCold_4695_; lean_object* v_options_4696_; uint8_t v_hasTrace_4697_; 
v_toCold_4695_ = lean_ctor_get(v___y_4652_, 0);
v_options_4696_ = lean_ctor_get(v_toCold_4695_, 2);
v_hasTrace_4697_ = lean_ctor_get_uint8(v_options_4696_, sizeof(void*)*1);
if (v_hasTrace_4697_ == 0)
{
v___y_4587_ = v___y_4649_;
v___y_4588_ = v___y_4650_;
v___y_4589_ = v___y_4651_;
v_exportedInfo_x3f_4590_ = v___x_4646_;
v___y_4591_ = v___y_4652_;
v___y_4592_ = v___y_4653_;
goto v___jp_4586_;
}
else
{
lean_object* v_inheritedTraceOptions_4698_; lean_object* v___x_4699_; uint8_t v___x_4700_; 
v_inheritedTraceOptions_4698_ = lean_ctor_get(v_toCold_4695_, 11);
v___x_4699_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0, &l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0);
v___x_4700_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4698_, v_options_4696_, v___x_4699_);
if (v___x_4700_ == 0)
{
v___y_4587_ = v___y_4649_;
v___y_4588_ = v___y_4650_;
v___y_4589_ = v___y_4651_;
v_exportedInfo_x3f_4590_ = v___x_4646_;
v___y_4591_ = v___y_4652_;
v___y_4592_ = v___y_4653_;
goto v___jp_4586_;
}
else
{
lean_object* v___x_4701_; lean_object* v___x_4702_; 
v___x_4701_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5);
v___x_4702_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4615_, v___x_4701_, v___y_4652_, v___y_4653_);
if (lean_obj_tag(v___x_4702_) == 0)
{
lean_dec_ref_known(v___x_4702_, 1);
v___y_4587_ = v___y_4649_;
v___y_4588_ = v___y_4650_;
v___y_4589_ = v___y_4651_;
v_exportedInfo_x3f_4590_ = v___x_4646_;
v___y_4591_ = v___y_4652_;
v___y_4592_ = v___y_4653_;
goto v___jp_4586_;
}
else
{
lean_dec(v___y_4651_);
lean_dec_ref(v___y_4650_);
lean_dec(v_decl_4438_);
return v___x_4702_;
}
}
}
}
else
{
lean_object* v_toCold_4703_; lean_object* v_options_4704_; uint8_t v_hasTrace_4705_; 
v_toCold_4703_ = lean_ctor_get(v___y_4652_, 0);
v_options_4704_ = lean_ctor_get(v_toCold_4703_, 2);
v_hasTrace_4705_ = lean_ctor_get_uint8(v_options_4704_, sizeof(void*)*1);
if (v_hasTrace_4705_ == 0)
{
v___y_4602_ = v___y_4649_;
v___y_4603_ = v___y_4650_;
v___y_4604_ = v___y_4651_;
v___y_4605_ = v___y_4652_;
v___y_4606_ = v___y_4653_;
goto v___jp_4601_;
}
else
{
lean_object* v_inheritedTraceOptions_4706_; lean_object* v___x_4707_; uint8_t v___x_4708_; 
v_inheritedTraceOptions_4706_ = lean_ctor_get(v_toCold_4703_, 11);
v___x_4707_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0, &l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0);
v___x_4708_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4706_, v_options_4704_, v___x_4707_);
if (v___x_4708_ == 0)
{
v___y_4602_ = v___y_4649_;
v___y_4603_ = v___y_4650_;
v___y_4604_ = v___y_4651_;
v___y_4605_ = v___y_4652_;
v___y_4606_ = v___y_4653_;
goto v___jp_4601_;
}
else
{
lean_object* v___x_4709_; lean_object* v___x_4710_; 
v___x_4709_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7);
v___x_4710_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4615_, v___x_4709_, v___y_4652_, v___y_4653_);
if (lean_obj_tag(v___x_4710_) == 0)
{
lean_dec_ref_known(v___x_4710_, 1);
v___y_4602_ = v___y_4649_;
v___y_4603_ = v___y_4650_;
v___y_4604_ = v___y_4651_;
v___y_4605_ = v___y_4652_;
v___y_4606_ = v___y_4653_;
goto v___jp_4601_;
}
else
{
lean_dec(v___y_4651_);
lean_dec_ref(v___y_4650_);
lean_dec(v_decl_4438_);
return v___x_4710_;
}
}
}
}
}
}
v___jp_4711_:
{
lean_object* v___x_4718_; lean_object* v_env_4719_; uint8_t v___x_4720_; 
v___x_4718_ = lean_st_ref_get(v___y_4717_);
v_env_4719_ = lean_ctor_get(v___x_4718_, 0);
lean_inc_ref(v_env_4719_);
lean_dec(v___x_4718_);
v___x_4720_ = l_Lean_Environment_containsOnBranch(v_env_4719_, v_fst_4712_);
lean_dec_ref(v_env_4719_);
if (v___x_4720_ == 0)
{
v___y_4648_ = v_exportedInfo_x3f_4715_;
v___y_4649_ = v_snd_4714_;
v___y_4650_ = v_fst_4713_;
v___y_4651_ = v_fst_4712_;
v___y_4652_ = v___y_4716_;
v___y_4653_ = v___y_4717_;
goto v___jp_4647_;
}
else
{
lean_object* v___x_4721_; lean_object* v_env_4722_; lean_object* v___x_4723_; lean_object* v___x_4724_; lean_object* v___x_4725_; 
lean_dec(v_exportedInfo_x3f_4715_);
lean_dec_ref(v_fst_4713_);
lean_dec(v_decl_4438_);
v___x_4721_ = lean_st_ref_get(v___y_4717_);
v_env_4722_ = lean_ctor_get(v___x_4721_, 0);
lean_inc_ref(v_env_4722_);
lean_dec(v___x_4721_);
v___x_4723_ = lean_elab_environment_to_kernel_env(v_env_4722_);
lean_dec_ref(v_env_4722_);
v___x_4724_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4724_, 0, v___x_4723_);
lean_ctor_set(v___x_4724_, 1, v_fst_4712_);
v___x_4725_ = l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0___redArg(v___x_4724_, v___y_4716_, v___y_4717_);
return v___x_4725_;
}
}
v___jp_4726_:
{
lean_object* v_toConstantVal_4731_; lean_object* v_name_4732_; lean_object* v___x_4733_; uint8_t v___x_4734_; 
v_toConstantVal_4731_ = lean_ctor_get(v___y_4727_, 0);
v_name_4732_ = lean_ctor_get(v_toConstantVal_4731_, 0);
lean_inc(v_name_4732_);
v___x_4733_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4733_, 0, v___y_4727_);
v___x_4734_ = 0;
v_fst_4712_ = v_name_4732_;
v_fst_4713_ = v___x_4733_;
v_snd_4714_ = v___x_4734_;
v_exportedInfo_x3f_4715_ = v_exportedInfo_x3f_4728_;
v___y_4716_ = v___y_4729_;
v___y_4717_ = v___y_4730_;
goto v___jp_4711_;
}
v___jp_4735_:
{
lean_object* v___x_4741_; lean_object* v___x_4742_; lean_object* v___x_4743_; 
v___x_4741_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4741_, 0, v___y_4739_);
lean_ctor_set_uint8(v___x_4741_, sizeof(void*)*1, v___y_4740_);
v___x_4742_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4742_, 0, v___x_4741_);
v___x_4743_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4743_, 0, v___x_4742_);
v___y_4727_ = v___y_4737_;
v_exportedInfo_x3f_4728_ = v___x_4743_;
v___y_4729_ = v___y_4738_;
v___y_4730_ = v___y_4736_;
goto v___jp_4726_;
}
v___jp_4744_:
{
uint8_t v___x_4751_; uint8_t v___x_4752_; 
v___x_4751_ = 1;
v___x_4752_ = l_Lean_instBEqDefinitionSafety_beq(v_safety_4747_, v___x_4751_);
if (v___x_4752_ == 0)
{
v___y_4736_ = v___y_4750_;
v___y_4737_ = v___y_4745_;
v___y_4738_ = v___y_4749_;
v___y_4739_ = v_toConstantVal_4746_;
v___y_4740_ = v___y_4748_;
goto v___jp_4735_;
}
else
{
v___y_4736_ = v___y_4750_;
v___y_4737_ = v___y_4745_;
v___y_4738_ = v___y_4749_;
v___y_4739_ = v_toConstantVal_4746_;
v___y_4740_ = v_hasTrace_4472_;
goto v___jp_4735_;
}
}
v___jp_4753_:
{
lean_object* v_toConstantVal_4758_; uint8_t v_safety_4759_; 
v_toConstantVal_4758_ = lean_ctor_get(v___y_4754_, 0);
lean_inc_ref(v_toConstantVal_4758_);
v_safety_4759_ = lean_ctor_get_uint8(v___y_4754_, sizeof(void*)*4);
v___y_4745_ = v___y_4754_;
v_toConstantVal_4746_ = v_toConstantVal_4758_;
v_safety_4747_ = v_safety_4759_;
v___y_4748_ = v___y_4755_;
v___y_4749_ = v___y_4756_;
v___y_4750_ = v___y_4757_;
goto v___jp_4744_;
}
v___jp_4760_:
{
lean_object* v___x_4764_; lean_object* v_env_4765_; lean_object* v___x_4766_; 
v___x_4764_ = lean_st_ref_get(v___y_4763_);
v_env_4765_ = lean_ctor_get(v___x_4764_, 0);
lean_inc_ref(v_env_4765_);
lean_dec(v___x_4764_);
v___x_4766_ = lean_st_ref_get(v___y_4763_);
if (v_forceExpose_4439_ == 0)
{
lean_object* v_env_4767_; lean_object* v___x_4768_; uint8_t v_isModule_4769_; 
v_env_4767_ = lean_ctor_get(v___x_4766_, 0);
lean_inc_ref(v_env_4767_);
lean_dec(v___x_4766_);
v___x_4768_ = l_Lean_Environment_header(v_env_4765_);
lean_dec_ref(v_env_4765_);
v_isModule_4769_ = lean_ctor_get_uint8(v___x_4768_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_4768_);
if (v_isModule_4769_ == 0)
{
lean_dec_ref(v_env_4767_);
v___y_4727_ = v_defn_4761_;
v_exportedInfo_x3f_4728_ = v___x_4646_;
v___y_4729_ = v___y_4762_;
v___y_4730_ = v___y_4763_;
goto v___jp_4726_;
}
else
{
uint8_t v_isExporting_4770_; 
v_isExporting_4770_ = lean_ctor_get_uint8(v_env_4767_, sizeof(void*)*13);
lean_dec_ref(v_env_4767_);
if (v_isExporting_4770_ == 0)
{
lean_object* v_toCold_4771_; lean_object* v_options_4772_; uint8_t v_hasTrace_4773_; 
v_toCold_4771_ = lean_ctor_get(v___y_4762_, 0);
v_options_4772_ = lean_ctor_get(v_toCold_4771_, 2);
v_hasTrace_4773_ = lean_ctor_get_uint8(v_options_4772_, sizeof(void*)*1);
if (v_hasTrace_4773_ == 0)
{
v___y_4754_ = v_defn_4761_;
v___y_4755_ = v_isModule_4769_;
v___y_4756_ = v___y_4762_;
v___y_4757_ = v___y_4763_;
goto v___jp_4753_;
}
else
{
lean_object* v_inheritedTraceOptions_4774_; lean_object* v___x_4775_; uint8_t v___x_4776_; 
v_inheritedTraceOptions_4774_ = lean_ctor_get(v_toCold_4771_, 11);
v___x_4775_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0, &l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0);
v___x_4776_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4774_, v_options_4772_, v___x_4775_);
if (v___x_4776_ == 0)
{
v___y_4754_ = v_defn_4761_;
v___y_4755_ = v_isModule_4769_;
v___y_4756_ = v___y_4762_;
v___y_4757_ = v___y_4763_;
goto v___jp_4753_;
}
else
{
lean_object* v_toConstantVal_4777_; uint8_t v_safety_4778_; lean_object* v_name_4779_; lean_object* v___x_4780_; lean_object* v___x_4781_; lean_object* v___x_4782_; lean_object* v___x_4783_; lean_object* v___x_4784_; lean_object* v___x_4785_; 
v_toConstantVal_4777_ = lean_ctor_get(v_defn_4761_, 0);
lean_inc_ref(v_toConstantVal_4777_);
v_safety_4778_ = lean_ctor_get_uint8(v_defn_4761_, sizeof(void*)*4);
v_name_4779_ = lean_ctor_get(v_toConstantVal_4777_, 0);
v___x_4780_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1);
lean_inc(v_name_4779_);
v___x_4781_ = l_Lean_MessageData_ofName(v_name_4779_);
v___x_4782_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4782_, 0, v___x_4780_);
lean_ctor_set(v___x_4782_, 1, v___x_4781_);
v___x_4783_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3);
v___x_4784_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4784_, 0, v___x_4782_);
lean_ctor_set(v___x_4784_, 1, v___x_4783_);
v___x_4785_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4615_, v___x_4784_, v___y_4762_, v___y_4763_);
if (lean_obj_tag(v___x_4785_) == 0)
{
lean_dec_ref_known(v___x_4785_, 1);
v___y_4745_ = v_defn_4761_;
v_toConstantVal_4746_ = v_toConstantVal_4777_;
v_safety_4747_ = v_safety_4778_;
v___y_4748_ = v_isModule_4769_;
v___y_4749_ = v___y_4762_;
v___y_4750_ = v___y_4763_;
goto v___jp_4744_;
}
else
{
lean_dec_ref(v_toConstantVal_4777_);
lean_dec_ref(v_defn_4761_);
lean_dec(v_decl_4438_);
return v___x_4785_;
}
}
}
}
else
{
v___y_4727_ = v_defn_4761_;
v_exportedInfo_x3f_4728_ = v___x_4646_;
v___y_4729_ = v___y_4762_;
v___y_4730_ = v___y_4763_;
goto v___jp_4726_;
}
}
}
else
{
lean_dec(v___x_4766_);
lean_dec_ref(v_env_4765_);
v___y_4727_ = v_defn_4761_;
v_exportedInfo_x3f_4728_ = v___x_4646_;
v___y_4729_ = v___y_4762_;
v___y_4730_ = v___y_4763_;
goto v___jp_4726_;
}
}
}
}
}
else
{
lean_object* v___f_4839_; lean_object* v___x_4840_; lean_object* v___x_4841_; uint8_t v___x_4842_; lean_object* v___y_4844_; lean_object* v___y_4845_; lean_object* v_a_4846_; lean_object* v___y_4859_; lean_object* v___y_4860_; lean_object* v_a_4861_; lean_object* v___y_4864_; lean_object* v___y_4865_; lean_object* v___y_4866_; lean_object* v___y_4877_; lean_object* v___y_4878_; lean_object* v___y_4879_; lean_object* v___y_4880_; lean_object* v___y_4884_; lean_object* v___y_4885_; lean_object* v___y_4886_; lean_object* v___y_4887_; lean_object* v___y_4891_; lean_object* v___y_4892_; lean_object* v_a_4893_; lean_object* v___y_4903_; lean_object* v___y_4904_; lean_object* v_a_4905_; lean_object* v___y_4908_; lean_object* v___y_4909_; lean_object* v___y_4910_; lean_object* v___y_4921_; lean_object* v___y_4922_; lean_object* v___y_4923_; lean_object* v___y_4924_; lean_object* v___y_4928_; lean_object* v___y_4929_; lean_object* v___y_4930_; lean_object* v___y_4931_; 
lean_inc(v_decl_4438_);
v___f_4839_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__3___boxed), 5, 1);
lean_closure_set(v___f_4839_, 0, v_decl_4438_);
v___x_4840_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_warnIfUsesSorry_spec__3_spec__6_spec__11___closed__0));
v___x_4841_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0, &l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0);
v___x_4842_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4471_, v_options_4470_, v___x_4841_);
if (v___x_4842_ == 0)
{
lean_object* v___x_5118_; uint8_t v___x_5119_; lean_object* v___y_5121_; lean_object* v___y_5122_; lean_object* v___y_5123_; lean_object* v___y_5124_; lean_object* v___y_5125_; lean_object* v___y_5126_; lean_object* v___y_5127_; lean_object* v___y_5128_; lean_object* v___y_5129_; lean_object* v___y_5130_; lean_object* v___y_5131_; lean_object* v___y_5203_; lean_object* v___y_5204_; lean_object* v___y_5205_; lean_object* v___y_5206_; uint8_t v___y_5207_; lean_object* v___y_5208_; lean_object* v___y_5209_; lean_object* v___y_5210_; uint8_t v___y_5232_; lean_object* v___y_5233_; lean_object* v___y_5234_; lean_object* v_exportedInfo_x3f_5235_; lean_object* v___y_5236_; lean_object* v___y_5237_; uint8_t v___y_5247_; lean_object* v___y_5248_; lean_object* v___y_5249_; lean_object* v___y_5250_; lean_object* v___y_5251_; uint8_t v___y_5254_; lean_object* v___y_5255_; lean_object* v___y_5256_; lean_object* v___y_5257_; lean_object* v___y_5258_; 
v___x_5118_ = l_Lean_trace_profiler;
v___x_5119_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v_options_4470_, v___x_5118_);
if (v___x_5119_ == 0)
{
lean_object* v___x_5260_; lean_object* v_env_5261_; lean_object* v_nextMacroScope_5262_; lean_object* v_ngen_5263_; lean_object* v_auxDeclNGen_5264_; lean_object* v_traceState_5265_; lean_object* v_recordedDeps_5266_; lean_object* v_messages_5267_; lean_object* v_infoState_5268_; lean_object* v_snapshotTasks_5269_; lean_object* v___x_5271_; uint8_t v_isShared_5272_; uint8_t v_isSharedCheck_5485_; 
lean_dec_ref(v___f_4839_);
v___x_5260_ = lean_st_ref_take(v_a_4441_);
v_env_5261_ = lean_ctor_get(v___x_5260_, 0);
v_nextMacroScope_5262_ = lean_ctor_get(v___x_5260_, 1);
v_ngen_5263_ = lean_ctor_get(v___x_5260_, 2);
v_auxDeclNGen_5264_ = lean_ctor_get(v___x_5260_, 3);
v_traceState_5265_ = lean_ctor_get(v___x_5260_, 4);
v_recordedDeps_5266_ = lean_ctor_get(v___x_5260_, 6);
v_messages_5267_ = lean_ctor_get(v___x_5260_, 7);
v_infoState_5268_ = lean_ctor_get(v___x_5260_, 8);
v_snapshotTasks_5269_ = lean_ctor_get(v___x_5260_, 9);
v_isSharedCheck_5485_ = !lean_is_exclusive(v___x_5260_);
if (v_isSharedCheck_5485_ == 0)
{
lean_object* v_unused_5486_; 
v_unused_5486_ = lean_ctor_get(v___x_5260_, 5);
lean_dec(v_unused_5486_);
v___x_5271_ = v___x_5260_;
v_isShared_5272_ = v_isSharedCheck_5485_;
goto v_resetjp_5270_;
}
else
{
lean_inc(v_snapshotTasks_5269_);
lean_inc(v_infoState_5268_);
lean_inc(v_messages_5267_);
lean_inc(v_recordedDeps_5266_);
lean_inc(v_traceState_5265_);
lean_inc(v_auxDeclNGen_5264_);
lean_inc(v_ngen_5263_);
lean_inc(v_nextMacroScope_5262_);
lean_inc(v_env_5261_);
lean_dec(v___x_5260_);
v___x_5271_ = lean_box(0);
v_isShared_5272_ = v_isSharedCheck_5485_;
goto v_resetjp_5270_;
}
v_resetjp_5270_:
{
lean_object* v___x_5273_; lean_object* v___x_5274_; lean_object* v___x_5275_; lean_object* v___x_5277_; 
lean_inc(v_decl_4438_);
v___x_5273_ = l_Lean_Declaration_getNames(v_decl_4438_);
v___x_5274_ = l_List_foldl___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__1(v_env_5261_, v___x_5273_);
v___x_5275_ = lean_obj_once(&l_Lean_snapshotEnvLinterOptions___closed__2, &l_Lean_snapshotEnvLinterOptions___closed__2_once, _init_l_Lean_snapshotEnvLinterOptions___closed__2);
if (v_isShared_5272_ == 0)
{
lean_ctor_set(v___x_5271_, 5, v___x_5275_);
lean_ctor_set(v___x_5271_, 0, v___x_5274_);
v___x_5277_ = v___x_5271_;
goto v_reusejp_5276_;
}
else
{
lean_object* v_reuseFailAlloc_5484_; 
v_reuseFailAlloc_5484_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_5484_, 0, v___x_5274_);
lean_ctor_set(v_reuseFailAlloc_5484_, 1, v_nextMacroScope_5262_);
lean_ctor_set(v_reuseFailAlloc_5484_, 2, v_ngen_5263_);
lean_ctor_set(v_reuseFailAlloc_5484_, 3, v_auxDeclNGen_5264_);
lean_ctor_set(v_reuseFailAlloc_5484_, 4, v_traceState_5265_);
lean_ctor_set(v_reuseFailAlloc_5484_, 5, v___x_5275_);
lean_ctor_set(v_reuseFailAlloc_5484_, 6, v_recordedDeps_5266_);
lean_ctor_set(v_reuseFailAlloc_5484_, 7, v_messages_5267_);
lean_ctor_set(v_reuseFailAlloc_5484_, 8, v_infoState_5268_);
lean_ctor_set(v_reuseFailAlloc_5484_, 9, v_snapshotTasks_5269_);
v___x_5277_ = v_reuseFailAlloc_5484_;
goto v_reusejp_5276_;
}
v_reusejp_5276_:
{
lean_object* v___x_5278_; lean_object* v___x_5279_; uint8_t v___y_5281_; lean_object* v___y_5282_; lean_object* v___y_5283_; lean_object* v___y_5284_; lean_object* v___y_5285_; lean_object* v___y_5286_; lean_object* v_fst_5342_; lean_object* v_fst_5343_; uint8_t v_snd_5344_; lean_object* v_exportedInfo_x3f_5345_; lean_object* v___y_5346_; lean_object* v___y_5347_; lean_object* v___y_5357_; lean_object* v_exportedInfo_x3f_5358_; lean_object* v___y_5359_; lean_object* v___y_5360_; lean_object* v___y_5366_; lean_object* v___y_5367_; lean_object* v___y_5368_; lean_object* v___y_5369_; uint8_t v___y_5370_; lean_object* v___y_5375_; lean_object* v_toConstantVal_5376_; uint8_t v_safety_5377_; uint8_t v___y_5378_; lean_object* v___y_5379_; lean_object* v___y_5380_; lean_object* v___y_5384_; uint8_t v___y_5385_; lean_object* v___y_5386_; lean_object* v___y_5387_; lean_object* v_defn_5391_; lean_object* v___y_5392_; lean_object* v___y_5393_; 
v___x_5278_ = lean_st_ref_put(v_a_4441_, v___x_5277_);
v___x_5279_ = lean_box(0);
switch(lean_obj_tag(v_decl_4438_))
{
case 2:
{
lean_object* v_val_5415_; lean_object* v_exportedInfo_x3f_5417_; lean_object* v___y_5418_; lean_object* v___y_5419_; lean_object* v___y_5425_; lean_object* v___y_5426_; lean_object* v___x_5431_; 
v_val_5415_ = lean_ctor_get(v_decl_4438_, 0);
v___x_5431_ = lean_st_ref_get(v_a_4441_);
if (v_forceExpose_4439_ == 0)
{
lean_object* v_env_5432_; lean_object* v___x_5433_; uint8_t v_isModule_5434_; 
v_env_5432_ = lean_ctor_get(v___x_5431_, 0);
lean_inc_ref(v_env_5432_);
lean_dec(v___x_5431_);
v___x_5433_ = l_Lean_Environment_header(v_env_5432_);
lean_dec_ref(v_env_5432_);
v_isModule_5434_ = lean_ctor_get_uint8(v___x_5433_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_5433_);
if (v_isModule_5434_ == 0)
{
v_exportedInfo_x3f_5417_ = v___x_5279_;
v___y_5418_ = v_a_4440_;
v___y_5419_ = v_a_4441_;
goto v___jp_5416_;
}
else
{
if (v___x_4842_ == 0)
{
v___y_5425_ = v_a_4440_;
v___y_5426_ = v_a_4441_;
goto v___jp_5424_;
}
else
{
lean_object* v_toConstantVal_5435_; lean_object* v_name_5436_; lean_object* v___x_5437_; lean_object* v___x_5438_; lean_object* v___x_5439_; lean_object* v___x_5440_; lean_object* v___x_5441_; lean_object* v___x_5442_; 
v_toConstantVal_5435_ = lean_ctor_get(v_val_5415_, 0);
v_name_5436_ = lean_ctor_get(v_toConstantVal_5435_, 0);
v___x_5437_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__2, &l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__2_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__2);
lean_inc(v_name_5436_);
v___x_5438_ = l_Lean_MessageData_ofName(v_name_5436_);
v___x_5439_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5439_, 0, v___x_5437_);
lean_ctor_set(v___x_5439_, 1, v___x_5438_);
v___x_5440_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3);
v___x_5441_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5441_, 0, v___x_5439_);
lean_ctor_set(v___x_5441_, 1, v___x_5440_);
v___x_5442_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4615_, v___x_5441_, v_a_4440_, v_a_4441_);
if (lean_obj_tag(v___x_5442_) == 0)
{
lean_dec_ref_known(v___x_5442_, 1);
v___y_5425_ = v_a_4440_;
v___y_5426_ = v_a_4441_;
goto v___jp_5424_;
}
else
{
lean_dec_ref_known(v_decl_4438_, 1);
return v___x_5442_;
}
}
}
}
else
{
lean_dec(v___x_5431_);
v_exportedInfo_x3f_5417_ = v___x_5279_;
v___y_5418_ = v_a_4440_;
v___y_5419_ = v_a_4441_;
goto v___jp_5416_;
}
v___jp_5416_:
{
lean_object* v_toConstantVal_5420_; lean_object* v_name_5421_; lean_object* v___x_5422_; uint8_t v___x_5423_; 
v_toConstantVal_5420_ = lean_ctor_get(v_val_5415_, 0);
v_name_5421_ = lean_ctor_get(v_toConstantVal_5420_, 0);
lean_inc_ref(v_val_5415_);
v___x_5422_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_5422_, 0, v_val_5415_);
v___x_5423_ = 1;
lean_inc(v_name_5421_);
v_fst_5342_ = v_name_5421_;
v_fst_5343_ = v___x_5422_;
v_snd_5344_ = v___x_5423_;
v_exportedInfo_x3f_5345_ = v_exportedInfo_x3f_5417_;
v___y_5346_ = v___y_5418_;
v___y_5347_ = v___y_5419_;
goto v___jp_5341_;
}
v___jp_5424_:
{
lean_object* v_toConstantVal_5427_; lean_object* v___x_5428_; lean_object* v___x_5429_; lean_object* v___x_5430_; 
v_toConstantVal_5427_ = lean_ctor_get(v_val_5415_, 0);
lean_inc_ref(v_toConstantVal_5427_);
v___x_5428_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5428_, 0, v_toConstantVal_5427_);
lean_ctor_set_uint8(v___x_5428_, sizeof(void*)*1, v___x_5119_);
v___x_5429_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5429_, 0, v___x_5428_);
v___x_5430_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5430_, 0, v___x_5429_);
v_exportedInfo_x3f_5417_ = v___x_5430_;
v___y_5418_ = v___y_5425_;
v___y_5419_ = v___y_5426_;
goto v___jp_5416_;
}
}
case 1:
{
lean_object* v_val_5443_; 
v_val_5443_ = lean_ctor_get(v_decl_4438_, 0);
lean_inc_ref(v_val_5443_);
v_defn_5391_ = v_val_5443_;
v___y_5392_ = v_a_4440_;
v___y_5393_ = v_a_4441_;
goto v___jp_5390_;
}
case 5:
{
lean_object* v_defns_5444_; 
v_defns_5444_ = lean_ctor_get(v_decl_4438_, 0);
if (lean_obj_tag(v_defns_5444_) == 1)
{
lean_object* v_tail_5445_; 
v_tail_5445_ = lean_ctor_get(v_defns_5444_, 1);
if (lean_obj_tag(v_tail_5445_) == 0)
{
lean_object* v_head_5446_; 
v_head_5446_ = lean_ctor_get(v_defns_5444_, 0);
lean_inc(v_head_5446_);
v_defn_5391_ = v_head_5446_;
v___y_5392_ = v_a_4440_;
v___y_5393_ = v_a_4441_;
goto v___jp_5390_;
}
else
{
v___y_4617_ = v_a_4440_;
v_options_4618_ = v_options_4470_;
v_inheritedTraceOptions_4619_ = v_inheritedTraceOptions_4471_;
v___y_4620_ = v_a_4441_;
goto v___jp_4616_;
}
}
else
{
v___y_4617_ = v_a_4440_;
v_options_4618_ = v_options_4470_;
v_inheritedTraceOptions_4619_ = v_inheritedTraceOptions_4471_;
v___y_4620_ = v_a_4441_;
goto v___jp_4616_;
}
}
case 3:
{
lean_object* v_val_5447_; lean_object* v_exportedInfo_x3f_5449_; lean_object* v___y_5450_; lean_object* v___y_5451_; lean_object* v___y_5457_; lean_object* v___y_5458_; lean_object* v___x_5464_; lean_object* v_env_5465_; lean_object* v___x_5466_; 
v_val_5447_ = lean_ctor_get(v_decl_4438_, 0);
v___x_5464_ = lean_st_ref_get(v_a_4441_);
v_env_5465_ = lean_ctor_get(v___x_5464_, 0);
lean_inc_ref(v_env_5465_);
lean_dec(v___x_5464_);
v___x_5466_ = lean_st_ref_get(v_a_4441_);
if (v_forceExpose_4439_ == 0)
{
lean_object* v_env_5467_; lean_object* v___x_5468_; uint8_t v_isModule_5469_; 
v_env_5467_ = lean_ctor_get(v___x_5466_, 0);
lean_inc_ref(v_env_5467_);
lean_dec(v___x_5466_);
v___x_5468_ = l_Lean_Environment_header(v_env_5465_);
lean_dec_ref(v_env_5465_);
v_isModule_5469_ = lean_ctor_get_uint8(v___x_5468_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_5468_);
if (v_isModule_5469_ == 0)
{
lean_dec_ref(v_env_5467_);
v_exportedInfo_x3f_5449_ = v___x_5279_;
v___y_5450_ = v_a_4440_;
v___y_5451_ = v_a_4441_;
goto v___jp_5448_;
}
else
{
uint8_t v_isExporting_5470_; 
v_isExporting_5470_ = lean_ctor_get_uint8(v_env_5467_, sizeof(void*)*13);
lean_dec_ref(v_env_5467_);
if (v_isExporting_5470_ == 0)
{
if (v___x_4842_ == 0)
{
v___y_5457_ = v_a_4440_;
v___y_5458_ = v_a_4441_;
goto v___jp_5456_;
}
else
{
lean_object* v_toConstantVal_5471_; lean_object* v_name_5472_; lean_object* v___x_5473_; lean_object* v___x_5474_; lean_object* v___x_5475_; lean_object* v___x_5476_; lean_object* v___x_5477_; lean_object* v___x_5478_; 
v_toConstantVal_5471_ = lean_ctor_get(v_val_5447_, 0);
v_name_5472_ = lean_ctor_get(v_toConstantVal_5471_, 0);
v___x_5473_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__4, &l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__4_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__4);
lean_inc(v_name_5472_);
v___x_5474_ = l_Lean_MessageData_ofName(v_name_5472_);
v___x_5475_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5475_, 0, v___x_5473_);
lean_ctor_set(v___x_5475_, 1, v___x_5474_);
v___x_5476_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3);
v___x_5477_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5477_, 0, v___x_5475_);
lean_ctor_set(v___x_5477_, 1, v___x_5476_);
v___x_5478_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4615_, v___x_5477_, v_a_4440_, v_a_4441_);
if (lean_obj_tag(v___x_5478_) == 0)
{
lean_dec_ref_known(v___x_5478_, 1);
v___y_5457_ = v_a_4440_;
v___y_5458_ = v_a_4441_;
goto v___jp_5456_;
}
else
{
lean_dec_ref_known(v_decl_4438_, 1);
return v___x_5478_;
}
}
}
else
{
v_exportedInfo_x3f_5449_ = v___x_5279_;
v___y_5450_ = v_a_4440_;
v___y_5451_ = v_a_4441_;
goto v___jp_5448_;
}
}
}
else
{
lean_dec(v___x_5466_);
lean_dec_ref(v_env_5465_);
v_exportedInfo_x3f_5449_ = v___x_5279_;
v___y_5450_ = v_a_4440_;
v___y_5451_ = v_a_4441_;
goto v___jp_5448_;
}
v___jp_5448_:
{
lean_object* v_toConstantVal_5452_; lean_object* v_name_5453_; lean_object* v___x_5454_; uint8_t v___x_5455_; 
v_toConstantVal_5452_ = lean_ctor_get(v_val_5447_, 0);
v_name_5453_ = lean_ctor_get(v_toConstantVal_5452_, 0);
lean_inc_ref(v_val_5447_);
v___x_5454_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_5454_, 0, v_val_5447_);
v___x_5455_ = 3;
lean_inc(v_name_5453_);
v_fst_5342_ = v_name_5453_;
v_fst_5343_ = v___x_5454_;
v_snd_5344_ = v___x_5455_;
v_exportedInfo_x3f_5345_ = v_exportedInfo_x3f_5449_;
v___y_5346_ = v___y_5450_;
v___y_5347_ = v___y_5451_;
goto v___jp_5341_;
}
v___jp_5456_:
{
lean_object* v_toConstantVal_5459_; uint8_t v_isUnsafe_5460_; lean_object* v___x_5461_; lean_object* v___x_5462_; lean_object* v___x_5463_; 
v_toConstantVal_5459_ = lean_ctor_get(v_val_5447_, 0);
v_isUnsafe_5460_ = lean_ctor_get_uint8(v_val_5447_, sizeof(void*)*3);
lean_inc_ref(v_toConstantVal_5459_);
v___x_5461_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5461_, 0, v_toConstantVal_5459_);
lean_ctor_set_uint8(v___x_5461_, sizeof(void*)*1, v_isUnsafe_5460_);
v___x_5462_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5462_, 0, v___x_5461_);
v___x_5463_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5463_, 0, v___x_5462_);
v_exportedInfo_x3f_5449_ = v___x_5463_;
v___y_5450_ = v___y_5457_;
v___y_5451_ = v___y_5458_;
goto v___jp_5448_;
}
}
case 0:
{
lean_object* v_val_5479_; lean_object* v_toConstantVal_5480_; lean_object* v_name_5481_; lean_object* v___x_5482_; uint8_t v___x_5483_; 
v_val_5479_ = lean_ctor_get(v_decl_4438_, 0);
v_toConstantVal_5480_ = lean_ctor_get(v_val_5479_, 0);
v_name_5481_ = lean_ctor_get(v_toConstantVal_5480_, 0);
lean_inc_ref(v_val_5479_);
v___x_5482_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5482_, 0, v_val_5479_);
v___x_5483_ = 2;
lean_inc(v_name_5481_);
v_fst_5342_ = v_name_5481_;
v_fst_5343_ = v___x_5482_;
v_snd_5344_ = v___x_5483_;
v_exportedInfo_x3f_5345_ = v___x_5279_;
v___y_5346_ = v_a_4440_;
v___y_5347_ = v_a_4441_;
goto v___jp_5341_;
}
default: 
{
v___y_4617_ = v_a_4440_;
v_options_4618_ = v_options_4470_;
v_inheritedTraceOptions_4619_ = v_inheritedTraceOptions_4471_;
v___y_4620_ = v_a_4441_;
goto v___jp_4616_;
}
}
v___jp_5280_:
{
lean_object* v___x_5287_; uint8_t v___x_5288_; 
lean_inc(v_decl_4438_);
v___x_5287_ = l_Lean_Declaration_getTopLevelNames(v_decl_4438_);
v___x_5288_ = l_List_all___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__2(v___x_5287_);
lean_dec(v___x_5287_);
if (v___x_5288_ == 0)
{
if (lean_obj_tag(v___y_5283_) == 0)
{
lean_object* v_toCold_5289_; lean_object* v_options_5290_; uint8_t v_hasTrace_5291_; 
v_toCold_5289_ = lean_ctor_get(v___y_5285_, 0);
v_options_5290_ = lean_ctor_get(v_toCold_5289_, 2);
v_hasTrace_5291_ = lean_ctor_get_uint8(v_options_5290_, sizeof(void*)*1);
if (v_hasTrace_5291_ == 0)
{
v___y_5254_ = v___y_5281_;
v___y_5255_ = v___y_5282_;
v___y_5256_ = v___y_5284_;
v___y_5257_ = v___y_5285_;
v___y_5258_ = v___y_5286_;
goto v___jp_5253_;
}
else
{
lean_object* v_inheritedTraceOptions_5292_; uint8_t v___x_5293_; 
v_inheritedTraceOptions_5292_ = lean_ctor_get(v_toCold_5289_, 11);
v___x_5293_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_5292_, v_options_5290_, v___x_4841_);
if (v___x_5293_ == 0)
{
v___y_5254_ = v___y_5281_;
v___y_5255_ = v___y_5282_;
v___y_5256_ = v___y_5284_;
v___y_5257_ = v___y_5285_;
v___y_5258_ = v___y_5286_;
goto v___jp_5253_;
}
else
{
lean_object* v___x_5294_; lean_object* v___x_5295_; 
v___x_5294_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__3);
v___x_5295_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4615_, v___x_5294_, v___y_5285_, v___y_5286_);
if (lean_obj_tag(v___x_5295_) == 0)
{
lean_dec_ref_known(v___x_5295_, 1);
v___y_5254_ = v___y_5281_;
v___y_5255_ = v___y_5282_;
v___y_5256_ = v___y_5284_;
v___y_5257_ = v___y_5285_;
v___y_5258_ = v___y_5286_;
goto v___jp_5253_;
}
else
{
lean_dec(v___y_5284_);
lean_dec_ref(v___y_5282_);
lean_dec(v_decl_4438_);
return v___x_5295_;
}
}
}
}
else
{
lean_object* v___x_5296_; lean_object* v_env_5297_; lean_object* v___x_5298_; lean_object* v___x_5299_; uint8_t v___x_5300_; lean_object* v___x_5301_; 
v___x_5296_ = lean_st_ref_get(v___y_5286_);
v_env_5297_ = lean_ctor_get(v___x_5296_, 0);
lean_inc_ref(v_env_5297_);
lean_dec(v___x_5296_);
v___x_5298_ = l___private_Lean_OriginalConstKind_0__Lean_privateConstKindsExt;
v___x_5299_ = lean_box(1);
v___x_5300_ = 0;
lean_inc(v___y_5284_);
v___x_5301_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v___x_5298_, v_env_5297_, v___y_5284_, v___x_5299_, v___x_5300_);
if (lean_obj_tag(v___x_5301_) == 0)
{
lean_object* v___x_5302_; lean_object* v_env_5303_; lean_object* v_nextMacroScope_5304_; lean_object* v_ngen_5305_; lean_object* v_auxDeclNGen_5306_; lean_object* v_traceState_5307_; lean_object* v_recordedDeps_5308_; lean_object* v_messages_5309_; lean_object* v_infoState_5310_; lean_object* v_snapshotTasks_5311_; lean_object* v___x_5313_; uint8_t v_isShared_5314_; uint8_t v_isSharedCheck_5321_; 
v___x_5302_ = lean_st_ref_take(v___y_5286_);
v_env_5303_ = lean_ctor_get(v___x_5302_, 0);
v_nextMacroScope_5304_ = lean_ctor_get(v___x_5302_, 1);
v_ngen_5305_ = lean_ctor_get(v___x_5302_, 2);
v_auxDeclNGen_5306_ = lean_ctor_get(v___x_5302_, 3);
v_traceState_5307_ = lean_ctor_get(v___x_5302_, 4);
v_recordedDeps_5308_ = lean_ctor_get(v___x_5302_, 6);
v_messages_5309_ = lean_ctor_get(v___x_5302_, 7);
v_infoState_5310_ = lean_ctor_get(v___x_5302_, 8);
v_snapshotTasks_5311_ = lean_ctor_get(v___x_5302_, 9);
v_isSharedCheck_5321_ = !lean_is_exclusive(v___x_5302_);
if (v_isSharedCheck_5321_ == 0)
{
lean_object* v_unused_5322_; 
v_unused_5322_ = lean_ctor_get(v___x_5302_, 5);
lean_dec(v_unused_5322_);
v___x_5313_ = v___x_5302_;
v_isShared_5314_ = v_isSharedCheck_5321_;
goto v_resetjp_5312_;
}
else
{
lean_inc(v_snapshotTasks_5311_);
lean_inc(v_infoState_5310_);
lean_inc(v_messages_5309_);
lean_inc(v_recordedDeps_5308_);
lean_inc(v_traceState_5307_);
lean_inc(v_auxDeclNGen_5306_);
lean_inc(v_ngen_5305_);
lean_inc(v_nextMacroScope_5304_);
lean_inc(v_env_5303_);
lean_dec(v___x_5302_);
v___x_5313_ = lean_box(0);
v_isShared_5314_ = v_isSharedCheck_5321_;
goto v_resetjp_5312_;
}
v_resetjp_5312_:
{
lean_object* v___x_5315_; lean_object* v___x_5316_; lean_object* v___x_5318_; 
v___x_5315_ = lean_box(v___y_5281_);
lean_inc(v___y_5284_);
v___x_5316_ = l_Lean_MapDeclarationExtension_insert___redArg(v___x_5298_, v_env_5303_, v___y_5284_, v___x_5315_, v___x_5288_);
if (v_isShared_5314_ == 0)
{
lean_ctor_set(v___x_5313_, 5, v___x_5275_);
lean_ctor_set(v___x_5313_, 0, v___x_5316_);
v___x_5318_ = v___x_5313_;
goto v_reusejp_5317_;
}
else
{
lean_object* v_reuseFailAlloc_5320_; 
v_reuseFailAlloc_5320_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_5320_, 0, v___x_5316_);
lean_ctor_set(v_reuseFailAlloc_5320_, 1, v_nextMacroScope_5304_);
lean_ctor_set(v_reuseFailAlloc_5320_, 2, v_ngen_5305_);
lean_ctor_set(v_reuseFailAlloc_5320_, 3, v_auxDeclNGen_5306_);
lean_ctor_set(v_reuseFailAlloc_5320_, 4, v_traceState_5307_);
lean_ctor_set(v_reuseFailAlloc_5320_, 5, v___x_5275_);
lean_ctor_set(v_reuseFailAlloc_5320_, 6, v_recordedDeps_5308_);
lean_ctor_set(v_reuseFailAlloc_5320_, 7, v_messages_5309_);
lean_ctor_set(v_reuseFailAlloc_5320_, 8, v_infoState_5310_);
lean_ctor_set(v_reuseFailAlloc_5320_, 9, v_snapshotTasks_5311_);
v___x_5318_ = v_reuseFailAlloc_5320_;
goto v_reusejp_5317_;
}
v_reusejp_5317_:
{
lean_object* v___x_5319_; 
v___x_5319_ = lean_st_ref_put(v___y_5286_, v___x_5318_);
v___y_5232_ = v___y_5281_;
v___y_5233_ = v___y_5282_;
v___y_5234_ = v___y_5284_;
v_exportedInfo_x3f_5235_ = v___y_5283_;
v___y_5236_ = v___y_5285_;
v___y_5237_ = v___y_5286_;
goto v___jp_5231_;
}
}
}
else
{
lean_dec_ref_known(v___x_5301_, 1);
v___y_5232_ = v___y_5281_;
v___y_5233_ = v___y_5282_;
v___y_5234_ = v___y_5284_;
v_exportedInfo_x3f_5235_ = v___y_5283_;
v___y_5236_ = v___y_5285_;
v___y_5237_ = v___y_5286_;
goto v___jp_5231_;
}
}
}
else
{
lean_object* v___x_5323_; lean_object* v___x_5324_; lean_object* v_a_5325_; uint8_t v___x_5326_; 
lean_dec(v___y_5283_);
v___x_5323_ = l_Lean_ResolveName_backward_privateInPublic;
v___x_5324_ = l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3___redArg(v___x_5323_, v___y_5285_);
v_a_5325_ = lean_ctor_get(v___x_5324_, 0);
lean_inc(v_a_5325_);
lean_dec_ref(v___x_5324_);
v___x_5326_ = lean_unbox(v_a_5325_);
lean_dec(v_a_5325_);
if (v___x_5326_ == 0)
{
lean_object* v_toCold_5327_; lean_object* v_options_5328_; uint8_t v_hasTrace_5329_; 
v_toCold_5327_ = lean_ctor_get(v___y_5285_, 0);
v_options_5328_ = lean_ctor_get(v_toCold_5327_, 2);
v_hasTrace_5329_ = lean_ctor_get_uint8(v_options_5328_, sizeof(void*)*1);
if (v_hasTrace_5329_ == 0)
{
v___y_5232_ = v___y_5281_;
v___y_5233_ = v___y_5282_;
v___y_5234_ = v___y_5284_;
v_exportedInfo_x3f_5235_ = v___x_5279_;
v___y_5236_ = v___y_5285_;
v___y_5237_ = v___y_5286_;
goto v___jp_5231_;
}
else
{
lean_object* v_inheritedTraceOptions_5330_; uint8_t v___x_5331_; 
v_inheritedTraceOptions_5330_ = lean_ctor_get(v_toCold_5327_, 11);
v___x_5331_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_5330_, v_options_5328_, v___x_4841_);
if (v___x_5331_ == 0)
{
v___y_5232_ = v___y_5281_;
v___y_5233_ = v___y_5282_;
v___y_5234_ = v___y_5284_;
v_exportedInfo_x3f_5235_ = v___x_5279_;
v___y_5236_ = v___y_5285_;
v___y_5237_ = v___y_5286_;
goto v___jp_5231_;
}
else
{
lean_object* v___x_5332_; lean_object* v___x_5333_; 
v___x_5332_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__5);
v___x_5333_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4615_, v___x_5332_, v___y_5285_, v___y_5286_);
if (lean_obj_tag(v___x_5333_) == 0)
{
lean_dec_ref_known(v___x_5333_, 1);
v___y_5232_ = v___y_5281_;
v___y_5233_ = v___y_5282_;
v___y_5234_ = v___y_5284_;
v_exportedInfo_x3f_5235_ = v___x_5279_;
v___y_5236_ = v___y_5285_;
v___y_5237_ = v___y_5286_;
goto v___jp_5231_;
}
else
{
lean_dec(v___y_5284_);
lean_dec_ref(v___y_5282_);
lean_dec(v_decl_4438_);
return v___x_5333_;
}
}
}
}
else
{
lean_object* v_toCold_5334_; lean_object* v_options_5335_; uint8_t v_hasTrace_5336_; 
v_toCold_5334_ = lean_ctor_get(v___y_5285_, 0);
v_options_5335_ = lean_ctor_get(v_toCold_5334_, 2);
v_hasTrace_5336_ = lean_ctor_get_uint8(v_options_5335_, sizeof(void*)*1);
if (v_hasTrace_5336_ == 0)
{
v___y_5247_ = v___y_5281_;
v___y_5248_ = v___y_5282_;
v___y_5249_ = v___y_5284_;
v___y_5250_ = v___y_5285_;
v___y_5251_ = v___y_5286_;
goto v___jp_5246_;
}
else
{
lean_object* v_inheritedTraceOptions_5337_; uint8_t v___x_5338_; 
v_inheritedTraceOptions_5337_ = lean_ctor_get(v_toCold_5334_, 11);
v___x_5338_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_5337_, v_options_5335_, v___x_4841_);
if (v___x_5338_ == 0)
{
v___y_5247_ = v___y_5281_;
v___y_5248_ = v___y_5282_;
v___y_5249_ = v___y_5284_;
v___y_5250_ = v___y_5285_;
v___y_5251_ = v___y_5286_;
goto v___jp_5246_;
}
else
{
lean_object* v___x_5339_; lean_object* v___x_5340_; 
v___x_5339_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__7);
v___x_5340_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4615_, v___x_5339_, v___y_5285_, v___y_5286_);
if (lean_obj_tag(v___x_5340_) == 0)
{
lean_dec_ref_known(v___x_5340_, 1);
v___y_5247_ = v___y_5281_;
v___y_5248_ = v___y_5282_;
v___y_5249_ = v___y_5284_;
v___y_5250_ = v___y_5285_;
v___y_5251_ = v___y_5286_;
goto v___jp_5246_;
}
else
{
lean_dec(v___y_5284_);
lean_dec_ref(v___y_5282_);
lean_dec(v_decl_4438_);
return v___x_5340_;
}
}
}
}
}
}
v___jp_5341_:
{
lean_object* v___x_5348_; lean_object* v_env_5349_; uint8_t v___x_5350_; 
v___x_5348_ = lean_st_ref_get(v___y_5347_);
v_env_5349_ = lean_ctor_get(v___x_5348_, 0);
lean_inc_ref(v_env_5349_);
lean_dec(v___x_5348_);
v___x_5350_ = l_Lean_Environment_containsOnBranch(v_env_5349_, v_fst_5342_);
lean_dec_ref(v_env_5349_);
if (v___x_5350_ == 0)
{
v___y_5281_ = v_snd_5344_;
v___y_5282_ = v_fst_5343_;
v___y_5283_ = v_exportedInfo_x3f_5345_;
v___y_5284_ = v_fst_5342_;
v___y_5285_ = v___y_5346_;
v___y_5286_ = v___y_5347_;
goto v___jp_5280_;
}
else
{
lean_object* v___x_5351_; lean_object* v_env_5352_; lean_object* v___x_5353_; lean_object* v___x_5354_; lean_object* v___x_5355_; 
lean_dec(v_exportedInfo_x3f_5345_);
lean_dec_ref(v_fst_5343_);
lean_dec(v_decl_4438_);
v___x_5351_ = lean_st_ref_get(v___y_5347_);
v_env_5352_ = lean_ctor_get(v___x_5351_, 0);
lean_inc_ref(v_env_5352_);
lean_dec(v___x_5351_);
v___x_5353_ = lean_elab_environment_to_kernel_env(v_env_5352_);
lean_dec_ref(v_env_5352_);
v___x_5354_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5354_, 0, v___x_5353_);
lean_ctor_set(v___x_5354_, 1, v_fst_5342_);
v___x_5355_ = l_Lean_throwKernelException___at___00Lean_ofExceptKernelException___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__0_spec__0___redArg(v___x_5354_, v___y_5346_, v___y_5347_);
return v___x_5355_;
}
}
v___jp_5356_:
{
lean_object* v_toConstantVal_5361_; lean_object* v_name_5362_; lean_object* v___x_5363_; uint8_t v___x_5364_; 
v_toConstantVal_5361_ = lean_ctor_get(v___y_5357_, 0);
v_name_5362_ = lean_ctor_get(v_toConstantVal_5361_, 0);
lean_inc(v_name_5362_);
v___x_5363_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5363_, 0, v___y_5357_);
v___x_5364_ = 0;
v_fst_5342_ = v_name_5362_;
v_fst_5343_ = v___x_5363_;
v_snd_5344_ = v___x_5364_;
v_exportedInfo_x3f_5345_ = v_exportedInfo_x3f_5358_;
v___y_5346_ = v___y_5359_;
v___y_5347_ = v___y_5360_;
goto v___jp_5341_;
}
v___jp_5365_:
{
lean_object* v___x_5371_; lean_object* v___x_5372_; lean_object* v___x_5373_; 
v___x_5371_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5371_, 0, v___y_5367_);
lean_ctor_set_uint8(v___x_5371_, sizeof(void*)*1, v___y_5370_);
v___x_5372_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5372_, 0, v___x_5371_);
v___x_5373_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5373_, 0, v___x_5372_);
v___y_5357_ = v___y_5366_;
v_exportedInfo_x3f_5358_ = v___x_5373_;
v___y_5359_ = v___y_5369_;
v___y_5360_ = v___y_5368_;
goto v___jp_5356_;
}
v___jp_5374_:
{
uint8_t v___x_5381_; uint8_t v___x_5382_; 
v___x_5381_ = 1;
v___x_5382_ = l_Lean_instBEqDefinitionSafety_beq(v_safety_5377_, v___x_5381_);
if (v___x_5382_ == 0)
{
v___y_5366_ = v___y_5375_;
v___y_5367_ = v_toConstantVal_5376_;
v___y_5368_ = v___y_5380_;
v___y_5369_ = v___y_5379_;
v___y_5370_ = v___y_5378_;
goto v___jp_5365_;
}
else
{
v___y_5366_ = v___y_5375_;
v___y_5367_ = v_toConstantVal_5376_;
v___y_5368_ = v___y_5380_;
v___y_5369_ = v___y_5379_;
v___y_5370_ = v___x_5119_;
goto v___jp_5365_;
}
}
v___jp_5383_:
{
lean_object* v_toConstantVal_5388_; uint8_t v_safety_5389_; 
v_toConstantVal_5388_ = lean_ctor_get(v___y_5384_, 0);
lean_inc_ref(v_toConstantVal_5388_);
v_safety_5389_ = lean_ctor_get_uint8(v___y_5384_, sizeof(void*)*4);
v___y_5375_ = v___y_5384_;
v_toConstantVal_5376_ = v_toConstantVal_5388_;
v_safety_5377_ = v_safety_5389_;
v___y_5378_ = v___y_5385_;
v___y_5379_ = v___y_5386_;
v___y_5380_ = v___y_5387_;
goto v___jp_5374_;
}
v___jp_5390_:
{
lean_object* v___x_5394_; lean_object* v_env_5395_; lean_object* v___x_5396_; 
v___x_5394_ = lean_st_ref_get(v___y_5393_);
v_env_5395_ = lean_ctor_get(v___x_5394_, 0);
lean_inc_ref(v_env_5395_);
lean_dec(v___x_5394_);
v___x_5396_ = lean_st_ref_get(v___y_5393_);
if (v_forceExpose_4439_ == 0)
{
lean_object* v_env_5397_; lean_object* v___x_5398_; uint8_t v_isModule_5399_; 
v_env_5397_ = lean_ctor_get(v___x_5396_, 0);
lean_inc_ref(v_env_5397_);
lean_dec(v___x_5396_);
v___x_5398_ = l_Lean_Environment_header(v_env_5395_);
lean_dec_ref(v_env_5395_);
v_isModule_5399_ = lean_ctor_get_uint8(v___x_5398_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_5398_);
if (v_isModule_5399_ == 0)
{
lean_dec_ref(v_env_5397_);
v___y_5357_ = v_defn_5391_;
v_exportedInfo_x3f_5358_ = v___x_5279_;
v___y_5359_ = v___y_5392_;
v___y_5360_ = v___y_5393_;
goto v___jp_5356_;
}
else
{
uint8_t v_isExporting_5400_; 
v_isExporting_5400_ = lean_ctor_get_uint8(v_env_5397_, sizeof(void*)*13);
lean_dec_ref(v_env_5397_);
if (v_isExporting_5400_ == 0)
{
lean_object* v_toCold_5401_; lean_object* v_options_5402_; uint8_t v_hasTrace_5403_; 
v_toCold_5401_ = lean_ctor_get(v___y_5392_, 0);
v_options_5402_ = lean_ctor_get(v_toCold_5401_, 2);
v_hasTrace_5403_ = lean_ctor_get_uint8(v_options_5402_, sizeof(void*)*1);
if (v_hasTrace_5403_ == 0)
{
v___y_5384_ = v_defn_5391_;
v___y_5385_ = v_isModule_5399_;
v___y_5386_ = v___y_5392_;
v___y_5387_ = v___y_5393_;
goto v___jp_5383_;
}
else
{
lean_object* v_inheritedTraceOptions_5404_; uint8_t v___x_5405_; 
v_inheritedTraceOptions_5404_ = lean_ctor_get(v_toCold_5401_, 11);
v___x_5405_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_5404_, v_options_5402_, v___x_4841_);
if (v___x_5405_ == 0)
{
v___y_5384_ = v_defn_5391_;
v___y_5385_ = v_isModule_5399_;
v___y_5386_ = v___y_5392_;
v___y_5387_ = v___y_5393_;
goto v___jp_5383_;
}
else
{
lean_object* v_toConstantVal_5406_; uint8_t v_safety_5407_; lean_object* v_name_5408_; lean_object* v___x_5409_; lean_object* v___x_5410_; lean_object* v___x_5411_; lean_object* v___x_5412_; lean_object* v___x_5413_; lean_object* v___x_5414_; 
v_toConstantVal_5406_ = lean_ctor_get(v_defn_5391_, 0);
lean_inc_ref(v_toConstantVal_5406_);
v_safety_5407_ = lean_ctor_get_uint8(v_defn_5391_, sizeof(void*)*4);
v_name_5408_ = lean_ctor_get(v_toConstantVal_5406_, 0);
v___x_5409_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__1);
lean_inc(v_name_5408_);
v___x_5410_ = l_Lean_MessageData_ofName(v_name_5408_);
v___x_5411_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5411_, 0, v___x_5409_);
lean_ctor_set(v___x_5411_, 1, v___x_5410_);
v___x_5412_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3);
v___x_5413_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5413_, 0, v___x_5411_);
lean_ctor_set(v___x_5413_, 1, v___x_5412_);
v___x_5414_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4615_, v___x_5413_, v___y_5392_, v___y_5393_);
if (lean_obj_tag(v___x_5414_) == 0)
{
lean_dec_ref_known(v___x_5414_, 1);
v___y_5375_ = v_defn_5391_;
v_toConstantVal_5376_ = v_toConstantVal_5406_;
v_safety_5377_ = v_safety_5407_;
v___y_5378_ = v_isModule_5399_;
v___y_5379_ = v___y_5392_;
v___y_5380_ = v___y_5393_;
goto v___jp_5374_;
}
else
{
lean_dec_ref(v_toConstantVal_5406_);
lean_dec_ref(v_defn_5391_);
lean_dec(v_decl_4438_);
return v___x_5414_;
}
}
}
}
else
{
v___y_5357_ = v_defn_5391_;
v_exportedInfo_x3f_5358_ = v___x_5279_;
v___y_5359_ = v___y_5392_;
v___y_5360_ = v___y_5393_;
goto v___jp_5356_;
}
}
}
else
{
lean_dec(v___x_5396_);
lean_dec_ref(v_env_5395_);
v___y_5357_ = v_defn_5391_;
v_exportedInfo_x3f_5358_ = v___x_5279_;
v___y_5359_ = v___y_5392_;
v___y_5360_ = v___y_5393_;
goto v___jp_5356_;
}
}
}
}
}
else
{
goto v___jp_4934_;
}
v___jp_5120_:
{
lean_object* v___x_5132_; 
lean_inc_ref(v___y_5127_);
v___x_5132_ = l_Lean_Environment_AddConstAsyncResult_commitConst(v___y_5126_, v___y_5127_, v___y_5130_, v___y_5131_);
if (lean_obj_tag(v___x_5132_) == 0)
{
lean_object* v___x_5133_; lean_object* v___x_5135_; uint8_t v_isShared_5136_; uint8_t v_isSharedCheck_5188_; 
lean_dec_ref_known(v___x_5132_, 1);
lean_dec(v___y_5128_);
lean_inc_ref(v___y_5123_);
v___x_5133_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_5123_, v___y_5121_);
v_isSharedCheck_5188_ = !lean_is_exclusive(v___x_5133_);
if (v_isSharedCheck_5188_ == 0)
{
lean_object* v_unused_5189_; 
v_unused_5189_ = lean_ctor_get(v___x_5133_, 0);
lean_dec(v_unused_5189_);
v___x_5135_ = v___x_5133_;
v_isShared_5136_ = v_isSharedCheck_5188_;
goto v_resetjp_5134_;
}
else
{
lean_dec(v___x_5133_);
v___x_5135_ = lean_box(0);
v_isShared_5136_ = v_isSharedCheck_5188_;
goto v_resetjp_5134_;
}
v_resetjp_5134_:
{
lean_object* v___x_5137_; lean_object* v___x_5138_; uint8_t v___x_5139_; 
v___x_5137_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_5124_);
v___x_5138_ = l_Lean_Elab_async;
v___x_5139_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v___x_5137_, v___x_5138_);
lean_dec_ref(v___x_5137_);
if (v___x_5139_ == 0)
{
lean_object* v___x_5140_; lean_object* v_r_5141_; 
lean_del_object(v___x_5135_);
lean_dec_ref(v___y_5125_);
lean_dec_ref(v___y_5122_);
v___x_5140_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_5127_, v___y_5121_);
lean_dec_ref(v___x_5140_);
v_r_5141_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_4438_, v___y_5124_, v___y_5121_);
if (lean_obj_tag(v_r_5141_) == 0)
{
lean_object* v_a_5142_; lean_object* v___x_5144_; uint8_t v_isShared_5145_; uint8_t v_isSharedCheck_5160_; 
v_a_5142_ = lean_ctor_get(v_r_5141_, 0);
v_isSharedCheck_5160_ = !lean_is_exclusive(v_r_5141_);
if (v_isSharedCheck_5160_ == 0)
{
v___x_5144_ = v_r_5141_;
v_isShared_5145_ = v_isSharedCheck_5160_;
goto v_resetjp_5143_;
}
else
{
lean_inc(v_a_5142_);
lean_dec(v_r_5141_);
v___x_5144_ = lean_box(0);
v_isShared_5145_ = v_isSharedCheck_5160_;
goto v_resetjp_5143_;
}
v_resetjp_5143_:
{
lean_object* v___x_5147_; 
lean_inc(v_a_5142_);
if (v_isShared_5145_ == 0)
{
lean_ctor_set_tag(v___x_5144_, 1);
v___x_5147_ = v___x_5144_;
goto v_reusejp_5146_;
}
else
{
lean_object* v_reuseFailAlloc_5159_; 
v_reuseFailAlloc_5159_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5159_, 0, v_a_5142_);
v___x_5147_ = v_reuseFailAlloc_5159_;
goto v_reusejp_5146_;
}
v_reusejp_5146_:
{
lean_object* v___x_5148_; 
v___x_5148_ = lean_apply_2(v___y_5129_, v___x_5147_, lean_box(0));
if (lean_obj_tag(v___x_5148_) == 0)
{
lean_object* v___x_5149_; lean_object* v___x_5151_; uint8_t v_isShared_5152_; uint8_t v_isSharedCheck_5156_; 
lean_dec_ref_known(v___x_5148_, 1);
v___x_5149_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_5123_, v___y_5121_);
v_isSharedCheck_5156_ = !lean_is_exclusive(v___x_5149_);
if (v_isSharedCheck_5156_ == 0)
{
lean_object* v_unused_5157_; 
v_unused_5157_ = lean_ctor_get(v___x_5149_, 0);
lean_dec(v_unused_5157_);
v___x_5151_ = v___x_5149_;
v_isShared_5152_ = v_isSharedCheck_5156_;
goto v_resetjp_5150_;
}
else
{
lean_dec(v___x_5149_);
v___x_5151_ = lean_box(0);
v_isShared_5152_ = v_isSharedCheck_5156_;
goto v_resetjp_5150_;
}
v_resetjp_5150_:
{
lean_object* v___x_5154_; 
if (v_isShared_5152_ == 0)
{
lean_ctor_set(v___x_5151_, 0, v_a_5142_);
v___x_5154_ = v___x_5151_;
goto v_reusejp_5153_;
}
else
{
lean_object* v_reuseFailAlloc_5155_; 
v_reuseFailAlloc_5155_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5155_, 0, v_a_5142_);
v___x_5154_ = v_reuseFailAlloc_5155_;
goto v_reusejp_5153_;
}
v_reusejp_5153_:
{
return v___x_5154_;
}
}
}
else
{
lean_object* v_a_5158_; 
lean_dec(v_a_5142_);
v_a_5158_ = lean_ctor_get(v___x_5148_, 0);
lean_inc(v_a_5158_);
lean_dec_ref_known(v___x_5148_, 1);
v___y_4444_ = v___y_5121_;
v___y_4445_ = v___y_5123_;
v_a_4446_ = v_a_5158_;
goto v___jp_4443_;
}
}
}
}
else
{
lean_object* v_a_5161_; lean_object* v___x_5162_; lean_object* v___x_5163_; 
v_a_5161_ = lean_ctor_get(v_r_5141_, 0);
lean_inc(v_a_5161_);
lean_dec_ref_known(v_r_5141_, 1);
v___x_5162_ = lean_box(0);
v___x_5163_ = lean_apply_2(v___y_5129_, v___x_5162_, lean_box(0));
if (lean_obj_tag(v___x_5163_) == 0)
{
lean_dec_ref_known(v___x_5163_, 1);
v___y_4444_ = v___y_5121_;
v___y_4445_ = v___y_5123_;
v_a_4446_ = v_a_5161_;
goto v___jp_4443_;
}
else
{
lean_object* v_a_5164_; 
lean_dec(v_a_5161_);
v_a_5164_ = lean_ctor_get(v___x_5163_, 0);
lean_inc(v_a_5164_);
lean_dec_ref_known(v___x_5163_, 1);
v___y_4444_ = v___y_5121_;
v___y_4445_ = v___y_5123_;
v_a_4446_ = v_a_5164_;
goto v___jp_4443_;
}
}
}
else
{
lean_object* v___x_5165_; lean_object* v___x_5167_; 
lean_dec_ref(v___y_5129_);
lean_dec_ref(v___y_5127_);
lean_dec_ref(v___y_5123_);
lean_dec(v_decl_4438_);
v___x_5165_ = l_IO_CancelToken_new();
if (v_isShared_5136_ == 0)
{
lean_ctor_set_tag(v___x_5135_, 1);
lean_ctor_set(v___x_5135_, 0, v___x_5165_);
v___x_5167_ = v___x_5135_;
goto v_reusejp_5166_;
}
else
{
lean_object* v_reuseFailAlloc_5187_; 
v_reuseFailAlloc_5187_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5187_, 0, v___x_5165_);
v___x_5167_ = v_reuseFailAlloc_5187_;
goto v_reusejp_5166_;
}
v_reusejp_5166_:
{
lean_object* v___x_5168_; lean_object* v___x_5169_; lean_object* v___x_5170_; lean_object* v___x_5171_; 
v___x_5168_ = lean_unsigned_to_nat(0u);
v___x_5169_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__1));
v___x_5170_ = l_Lean_Name_toString(v___x_5169_, v_hasTrace_4472_);
lean_inc_ref(v___x_5167_);
v___x_5171_ = l_Lean_Core_wrapAsyncAsSnapshot___redArg(v___y_5125_, v___x_5167_, v___x_5170_, v___y_5124_, v___y_5121_);
if (lean_obj_tag(v___x_5171_) == 0)
{
lean_object* v_a_5172_; lean_object* v_checked_5173_; lean_object* v___x_5174_; lean_object* v___x_5175_; lean_object* v___x_5176_; lean_object* v___x_5177_; lean_object* v___x_5178_; 
v_a_5172_ = lean_ctor_get(v___x_5171_, 0);
lean_inc(v_a_5172_);
lean_dec_ref_known(v___x_5171_, 1);
v_checked_5173_ = lean_ctor_get(v___y_5122_, 2);
lean_inc_ref(v_checked_5173_);
lean_dec_ref(v___y_5122_);
v___x_5174_ = lean_io_map_task(v_a_5172_, v_checked_5173_, v___x_5168_, v___x_5119_);
v___x_5175_ = lean_box(0);
v___x_5176_ = lean_box(2);
v___x_5177_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_5177_, 0, v___x_5175_);
lean_ctor_set(v___x_5177_, 1, v___x_5176_);
lean_ctor_set(v___x_5177_, 2, v___x_5167_);
lean_ctor_set(v___x_5177_, 3, v___x_5174_);
v___x_5178_ = l_Lean_Core_logSnapshotTask___redArg(v___x_5177_, v___y_5121_);
return v___x_5178_;
}
else
{
lean_object* v_a_5179_; lean_object* v___x_5181_; uint8_t v_isShared_5182_; uint8_t v_isSharedCheck_5186_; 
lean_dec_ref(v___x_5167_);
lean_dec_ref(v___y_5122_);
v_a_5179_ = lean_ctor_get(v___x_5171_, 0);
v_isSharedCheck_5186_ = !lean_is_exclusive(v___x_5171_);
if (v_isSharedCheck_5186_ == 0)
{
v___x_5181_ = v___x_5171_;
v_isShared_5182_ = v_isSharedCheck_5186_;
goto v_resetjp_5180_;
}
else
{
lean_inc(v_a_5179_);
lean_dec(v___x_5171_);
v___x_5181_ = lean_box(0);
v_isShared_5182_ = v_isSharedCheck_5186_;
goto v_resetjp_5180_;
}
v_resetjp_5180_:
{
lean_object* v___x_5184_; 
if (v_isShared_5182_ == 0)
{
v___x_5184_ = v___x_5181_;
goto v_reusejp_5183_;
}
else
{
lean_object* v_reuseFailAlloc_5185_; 
v_reuseFailAlloc_5185_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5185_, 0, v_a_5179_);
v___x_5184_ = v_reuseFailAlloc_5185_;
goto v_reusejp_5183_;
}
v_reusejp_5183_:
{
return v___x_5184_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_5190_; lean_object* v___x_5192_; uint8_t v_isShared_5193_; uint8_t v_isSharedCheck_5201_; 
lean_dec_ref(v___y_5129_);
lean_dec_ref(v___y_5127_);
lean_dec_ref(v___y_5125_);
lean_dec_ref(v___y_5123_);
lean_dec_ref(v___y_5122_);
lean_dec(v_decl_4438_);
v_a_5190_ = lean_ctor_get(v___x_5132_, 0);
v_isSharedCheck_5201_ = !lean_is_exclusive(v___x_5132_);
if (v_isSharedCheck_5201_ == 0)
{
v___x_5192_ = v___x_5132_;
v_isShared_5193_ = v_isSharedCheck_5201_;
goto v_resetjp_5191_;
}
else
{
lean_inc(v_a_5190_);
lean_dec(v___x_5132_);
v___x_5192_ = lean_box(0);
v_isShared_5193_ = v_isSharedCheck_5201_;
goto v_resetjp_5191_;
}
v_resetjp_5191_:
{
lean_object* v___x_5194_; lean_object* v___x_5195_; lean_object* v___x_5196_; lean_object* v___x_5197_; lean_object* v___x_5199_; 
v___x_5194_ = lean_io_error_to_string(v_a_5190_);
v___x_5195_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_5195_, 0, v___x_5194_);
v___x_5196_ = l_Lean_MessageData_ofFormat(v___x_5195_);
v___x_5197_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5197_, 0, v___y_5128_);
lean_ctor_set(v___x_5197_, 1, v___x_5196_);
if (v_isShared_5193_ == 0)
{
lean_ctor_set(v___x_5192_, 0, v___x_5197_);
v___x_5199_ = v___x_5192_;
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
v___jp_5202_:
{
lean_object* v_ref_5211_; lean_object* v___x_5212_; 
v_ref_5211_ = lean_ctor_get(v___y_5205_, 2);
lean_inc_ref(v___y_5209_);
v___x_5212_ = l_Lean_Environment_addConstAsync(v___y_5209_, v___y_5203_, v___y_5207_, v___y_5210_, v___x_5119_, v_hasTrace_4472_);
if (lean_obj_tag(v___x_5212_) == 0)
{
lean_object* v_a_5213_; lean_object* v_mainEnv_5214_; lean_object* v_asyncEnv_5215_; lean_object* v___f_5216_; lean_object* v___f_5217_; lean_object* v___x_5218_; 
v_a_5213_ = lean_ctor_get(v___x_5212_, 0);
lean_inc_n(v_a_5213_, 3);
lean_dec_ref_known(v___x_5212_, 1);
v_mainEnv_5214_ = lean_ctor_get(v_a_5213_, 0);
lean_inc_ref(v_mainEnv_5214_);
v_asyncEnv_5215_ = lean_ctor_get(v_a_5213_, 1);
lean_inc_ref_n(v_asyncEnv_5215_, 2);
lean_inc(v_ref_5211_);
lean_inc(v___y_5204_);
v___f_5216_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__0___boxed), 5, 3);
lean_closure_set(v___f_5216_, 0, v___y_5204_);
lean_closure_set(v___f_5216_, 1, v_a_5213_);
lean_closure_set(v___f_5216_, 2, v_ref_5211_);
lean_inc(v_decl_4438_);
v___f_5217_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__2___boxed), 7, 3);
lean_closure_set(v___f_5217_, 0, v_a_5213_);
lean_closure_set(v___f_5217_, 1, v_asyncEnv_5215_);
lean_closure_set(v___f_5217_, 2, v_decl_4438_);
v___x_5218_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5218_, 0, v___y_5208_);
if (lean_obj_tag(v___y_5206_) == 0)
{
lean_inc_ref(v___x_5218_);
lean_inc(v_ref_5211_);
v___y_5121_ = v___y_5204_;
v___y_5122_ = v___y_5209_;
v___y_5123_ = v_mainEnv_5214_;
v___y_5124_ = v___y_5205_;
v___y_5125_ = v___f_5217_;
v___y_5126_ = v_a_5213_;
v___y_5127_ = v_asyncEnv_5215_;
v___y_5128_ = v_ref_5211_;
v___y_5129_ = v___f_5216_;
v___y_5130_ = v___x_5218_;
v___y_5131_ = v___x_5218_;
goto v___jp_5120_;
}
else
{
lean_inc(v_ref_5211_);
v___y_5121_ = v___y_5204_;
v___y_5122_ = v___y_5209_;
v___y_5123_ = v_mainEnv_5214_;
v___y_5124_ = v___y_5205_;
v___y_5125_ = v___f_5217_;
v___y_5126_ = v_a_5213_;
v___y_5127_ = v_asyncEnv_5215_;
v___y_5128_ = v_ref_5211_;
v___y_5129_ = v___f_5216_;
v___y_5130_ = v___x_5218_;
v___y_5131_ = v___y_5206_;
goto v___jp_5120_;
}
}
else
{
lean_object* v_a_5219_; lean_object* v___x_5221_; uint8_t v_isShared_5222_; uint8_t v_isSharedCheck_5230_; 
lean_dec_ref(v___y_5209_);
lean_dec_ref(v___y_5208_);
lean_dec(v___y_5206_);
lean_dec(v_decl_4438_);
v_a_5219_ = lean_ctor_get(v___x_5212_, 0);
v_isSharedCheck_5230_ = !lean_is_exclusive(v___x_5212_);
if (v_isSharedCheck_5230_ == 0)
{
v___x_5221_ = v___x_5212_;
v_isShared_5222_ = v_isSharedCheck_5230_;
goto v_resetjp_5220_;
}
else
{
lean_inc(v_a_5219_);
lean_dec(v___x_5212_);
v___x_5221_ = lean_box(0);
v_isShared_5222_ = v_isSharedCheck_5230_;
goto v_resetjp_5220_;
}
v_resetjp_5220_:
{
lean_object* v___x_5223_; lean_object* v___x_5224_; lean_object* v___x_5225_; lean_object* v___x_5226_; lean_object* v___x_5228_; 
v___x_5223_ = lean_io_error_to_string(v_a_5219_);
v___x_5224_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_5224_, 0, v___x_5223_);
v___x_5225_ = l_Lean_MessageData_ofFormat(v___x_5224_);
lean_inc(v_ref_5211_);
v___x_5226_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5226_, 0, v_ref_5211_);
lean_ctor_set(v___x_5226_, 1, v___x_5225_);
if (v_isShared_5222_ == 0)
{
lean_ctor_set(v___x_5221_, 0, v___x_5226_);
v___x_5228_ = v___x_5221_;
goto v_reusejp_5227_;
}
else
{
lean_object* v_reuseFailAlloc_5229_; 
v_reuseFailAlloc_5229_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5229_, 0, v___x_5226_);
v___x_5228_ = v_reuseFailAlloc_5229_;
goto v_reusejp_5227_;
}
v_reusejp_5227_:
{
return v___x_5228_;
}
}
}
}
v___jp_5231_:
{
lean_object* v___x_5238_; 
v___x_5238_ = lean_st_ref_get(v___y_5237_);
if (lean_obj_tag(v_exportedInfo_x3f_5235_) == 0)
{
lean_object* v_env_5239_; lean_object* v___x_5240_; 
v_env_5239_ = lean_ctor_get(v___x_5238_, 0);
lean_inc_ref(v_env_5239_);
lean_dec(v___x_5238_);
v___x_5240_ = lean_box(0);
v___y_5203_ = v___y_5234_;
v___y_5204_ = v___y_5237_;
v___y_5205_ = v___y_5236_;
v___y_5206_ = v_exportedInfo_x3f_5235_;
v___y_5207_ = v___y_5232_;
v___y_5208_ = v___y_5233_;
v___y_5209_ = v_env_5239_;
v___y_5210_ = v___x_5240_;
goto v___jp_5202_;
}
else
{
lean_object* v_env_5241_; lean_object* v_val_5242_; uint8_t v___x_5243_; lean_object* v___x_5244_; lean_object* v___x_5245_; 
v_env_5241_ = lean_ctor_get(v___x_5238_, 0);
lean_inc_ref(v_env_5241_);
lean_dec(v___x_5238_);
v_val_5242_ = lean_ctor_get(v_exportedInfo_x3f_5235_, 0);
v___x_5243_ = l_Lean_ConstantKind_ofConstantInfo(v_val_5242_);
v___x_5244_ = lean_box(v___x_5243_);
v___x_5245_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5245_, 0, v___x_5244_);
v___y_5203_ = v___y_5234_;
v___y_5204_ = v___y_5237_;
v___y_5205_ = v___y_5236_;
v___y_5206_ = v_exportedInfo_x3f_5235_;
v___y_5207_ = v___y_5232_;
v___y_5208_ = v___y_5233_;
v___y_5209_ = v_env_5241_;
v___y_5210_ = v___x_5245_;
goto v___jp_5202_;
}
}
v___jp_5246_:
{
lean_object* v___x_5252_; 
lean_inc_ref(v___y_5248_);
v___x_5252_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5252_, 0, v___y_5248_);
v___y_5232_ = v___y_5247_;
v___y_5233_ = v___y_5248_;
v___y_5234_ = v___y_5249_;
v_exportedInfo_x3f_5235_ = v___x_5252_;
v___y_5236_ = v___y_5250_;
v___y_5237_ = v___y_5251_;
goto v___jp_5231_;
}
v___jp_5253_:
{
lean_object* v___x_5259_; 
lean_inc_ref(v___y_5255_);
v___x_5259_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5259_, 0, v___y_5255_);
v___y_5232_ = v___y_5254_;
v___y_5233_ = v___y_5255_;
v___y_5234_ = v___y_5256_;
v_exportedInfo_x3f_5235_ = v___x_5259_;
v___y_5236_ = v___y_5257_;
v___y_5237_ = v___y_5258_;
goto v___jp_5231_;
}
}
else
{
goto v___jp_4934_;
}
v___jp_4843_:
{
lean_object* v___x_4847_; double v___x_4848_; double v___x_4849_; double v___x_4850_; double v___x_4851_; double v___x_4852_; lean_object* v___x_4853_; lean_object* v___x_4854_; lean_object* v___x_4855_; lean_object* v___x_4856_; lean_object* v___x_4857_; 
v___x_4847_ = lean_io_mono_nanos_now();
v___x_4848_ = lean_float_of_nat(v___y_4845_);
lean_dec(v___y_4845_);
v___x_4849_ = lean_float_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__1, &l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__1_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd___lam__1___closed__1);
v___x_4850_ = lean_float_div(v___x_4848_, v___x_4849_);
v___x_4851_ = lean_float_of_nat(v___x_4847_);
lean_dec(v___x_4847_);
v___x_4852_ = lean_float_div(v___x_4851_, v___x_4849_);
v___x_4853_ = lean_box_float(v___x_4850_);
v___x_4854_ = lean_box_float(v___x_4852_);
v___x_4855_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4855_, 0, v___x_4853_);
lean_ctor_set(v___x_4855_, 1, v___x_4854_);
v___x_4856_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4856_, 0, v_a_4846_);
lean_ctor_set(v___x_4856_, 1, v___x_4855_);
v___x_4857_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2(v_cls_4615_, v_hasTrace_4472_, v___x_4840_, v_options_4470_, v___x_4842_, v___y_4844_, v___f_4839_, v___x_4856_, v_a_4440_, v_a_4441_);
return v___x_4857_;
}
v___jp_4858_:
{
lean_object* v___x_4862_; 
v___x_4862_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4862_, 0, v_a_4861_);
v___y_4844_ = v___y_4859_;
v___y_4845_ = v___y_4860_;
v_a_4846_ = v___x_4862_;
goto v___jp_4843_;
}
v___jp_4863_:
{
if (lean_obj_tag(v___y_4866_) == 0)
{
lean_object* v_a_4867_; lean_object* v___x_4869_; uint8_t v_isShared_4870_; uint8_t v_isSharedCheck_4874_; 
v_a_4867_ = lean_ctor_get(v___y_4866_, 0);
v_isSharedCheck_4874_ = !lean_is_exclusive(v___y_4866_);
if (v_isSharedCheck_4874_ == 0)
{
v___x_4869_ = v___y_4866_;
v_isShared_4870_ = v_isSharedCheck_4874_;
goto v_resetjp_4868_;
}
else
{
lean_inc(v_a_4867_);
lean_dec(v___y_4866_);
v___x_4869_ = lean_box(0);
v_isShared_4870_ = v_isSharedCheck_4874_;
goto v_resetjp_4868_;
}
v_resetjp_4868_:
{
lean_object* v___x_4872_; 
if (v_isShared_4870_ == 0)
{
lean_ctor_set_tag(v___x_4869_, 1);
v___x_4872_ = v___x_4869_;
goto v_reusejp_4871_;
}
else
{
lean_object* v_reuseFailAlloc_4873_; 
v_reuseFailAlloc_4873_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4873_, 0, v_a_4867_);
v___x_4872_ = v_reuseFailAlloc_4873_;
goto v_reusejp_4871_;
}
v_reusejp_4871_:
{
v___y_4844_ = v___y_4864_;
v___y_4845_ = v___y_4865_;
v_a_4846_ = v___x_4872_;
goto v___jp_4843_;
}
}
}
else
{
lean_object* v_a_4875_; 
v_a_4875_ = lean_ctor_get(v___y_4866_, 0);
lean_inc(v_a_4875_);
lean_dec_ref_known(v___y_4866_, 1);
v___y_4859_ = v___y_4864_;
v___y_4860_ = v___y_4865_;
v_a_4861_ = v_a_4875_;
goto v___jp_4858_;
}
}
v___jp_4876_:
{
lean_object* v___x_4881_; lean_object* v___x_4882_; 
v___x_4881_ = lean_box(0);
lean_inc(v_a_4441_);
lean_inc_ref(v_a_4440_);
v___x_4882_ = lean_apply_5(v___y_4879_, v___x_4881_, v___y_4880_, v_a_4440_, v_a_4441_, lean_box(0));
v___y_4864_ = v___y_4877_;
v___y_4865_ = v___y_4878_;
v___y_4866_ = v___x_4882_;
goto v___jp_4863_;
}
v___jp_4883_:
{
lean_object* v___x_4888_; lean_object* v___x_4889_; 
v___x_4888_ = lean_box(0);
lean_inc(v_a_4441_);
lean_inc_ref(v_a_4440_);
v___x_4889_ = lean_apply_5(v___y_4886_, v___x_4888_, v___y_4887_, v_a_4440_, v_a_4441_, lean_box(0));
v___y_4864_ = v___y_4884_;
v___y_4865_ = v___y_4885_;
v___y_4866_ = v___x_4889_;
goto v___jp_4863_;
}
v___jp_4890_:
{
lean_object* v___x_4894_; double v___x_4895_; double v___x_4896_; lean_object* v___x_4897_; lean_object* v___x_4898_; lean_object* v___x_4899_; lean_object* v___x_4900_; lean_object* v___x_4901_; 
v___x_4894_ = lean_io_get_num_heartbeats();
v___x_4895_ = lean_float_of_nat(v___y_4892_);
lean_dec(v___y_4892_);
v___x_4896_ = lean_float_of_nat(v___x_4894_);
lean_dec(v___x_4894_);
v___x_4897_ = lean_box_float(v___x_4895_);
v___x_4898_ = lean_box_float(v___x_4896_);
v___x_4899_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4899_, 0, v___x_4897_);
lean_ctor_set(v___x_4899_, 1, v___x_4898_);
v___x_4900_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4900_, 0, v_a_4893_);
lean_ctor_set(v___x_4900_, 1, v___x_4899_);
v___x_4901_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__2(v_cls_4615_, v_hasTrace_4472_, v___x_4840_, v_options_4470_, v___x_4842_, v___y_4891_, v___f_4839_, v___x_4900_, v_a_4440_, v_a_4441_);
return v___x_4901_;
}
v___jp_4902_:
{
lean_object* v___x_4906_; 
v___x_4906_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4906_, 0, v_a_4905_);
v___y_4891_ = v___y_4904_;
v___y_4892_ = v___y_4903_;
v_a_4893_ = v___x_4906_;
goto v___jp_4890_;
}
v___jp_4907_:
{
if (lean_obj_tag(v___y_4910_) == 0)
{
lean_object* v_a_4911_; lean_object* v___x_4913_; uint8_t v_isShared_4914_; uint8_t v_isSharedCheck_4918_; 
v_a_4911_ = lean_ctor_get(v___y_4910_, 0);
v_isSharedCheck_4918_ = !lean_is_exclusive(v___y_4910_);
if (v_isSharedCheck_4918_ == 0)
{
v___x_4913_ = v___y_4910_;
v_isShared_4914_ = v_isSharedCheck_4918_;
goto v_resetjp_4912_;
}
else
{
lean_inc(v_a_4911_);
lean_dec(v___y_4910_);
v___x_4913_ = lean_box(0);
v_isShared_4914_ = v_isSharedCheck_4918_;
goto v_resetjp_4912_;
}
v_resetjp_4912_:
{
lean_object* v___x_4916_; 
if (v_isShared_4914_ == 0)
{
lean_ctor_set_tag(v___x_4913_, 1);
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
v___y_4891_ = v___y_4909_;
v___y_4892_ = v___y_4908_;
v_a_4893_ = v___x_4916_;
goto v___jp_4890_;
}
}
}
else
{
lean_object* v_a_4919_; 
v_a_4919_ = lean_ctor_get(v___y_4910_, 0);
lean_inc(v_a_4919_);
lean_dec_ref_known(v___y_4910_, 1);
v___y_4903_ = v___y_4908_;
v___y_4904_ = v___y_4909_;
v_a_4905_ = v_a_4919_;
goto v___jp_4902_;
}
}
v___jp_4920_:
{
lean_object* v___x_4925_; lean_object* v___x_4926_; 
v___x_4925_ = lean_box(0);
lean_inc(v_a_4441_);
lean_inc_ref(v_a_4440_);
v___x_4926_ = lean_apply_5(v___y_4923_, v___x_4925_, v___y_4924_, v_a_4440_, v_a_4441_, lean_box(0));
v___y_4908_ = v___y_4922_;
v___y_4909_ = v___y_4921_;
v___y_4910_ = v___x_4926_;
goto v___jp_4907_;
}
v___jp_4927_:
{
lean_object* v___x_4932_; lean_object* v___x_4933_; 
v___x_4932_ = lean_box(0);
lean_inc(v_a_4441_);
lean_inc_ref(v_a_4440_);
v___x_4933_ = lean_apply_5(v___y_4931_, v___x_4932_, v___y_4930_, v_a_4440_, v_a_4441_, lean_box(0));
v___y_4908_ = v___y_4929_;
v___y_4909_ = v___y_4928_;
v___y_4910_ = v___x_4933_;
goto v___jp_4907_;
}
v___jp_4934_:
{
lean_object* v___x_4935_; lean_object* v_a_4936_; lean_object* v___x_4938_; uint8_t v_isShared_4939_; uint8_t v_isSharedCheck_5117_; 
v___x_4935_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_doAdd_spec__1___redArg(v_a_4441_);
v_a_4936_ = lean_ctor_get(v___x_4935_, 0);
v_isSharedCheck_5117_ = !lean_is_exclusive(v___x_4935_);
if (v_isSharedCheck_5117_ == 0)
{
v___x_4938_ = v___x_4935_;
v_isShared_4939_ = v_isSharedCheck_5117_;
goto v_resetjp_4937_;
}
else
{
lean_inc(v_a_4936_);
lean_dec(v___x_4935_);
v___x_4938_ = lean_box(0);
v_isShared_4939_ = v_isSharedCheck_5117_;
goto v_resetjp_4937_;
}
v_resetjp_4937_:
{
lean_object* v___x_4940_; uint8_t v___x_4941_; 
v___x_4940_ = l_Lean_trace_profiler_useHeartbeats;
v___x_4941_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v_options_4470_, v___x_4940_);
if (v___x_4941_ == 0)
{
lean_object* v___x_4942_; lean_object* v___x_4943_; lean_object* v_env_4944_; lean_object* v_nextMacroScope_4945_; lean_object* v_ngen_4946_; lean_object* v_auxDeclNGen_4947_; lean_object* v_traceState_4948_; lean_object* v_recordedDeps_4949_; lean_object* v_messages_4950_; lean_object* v_infoState_4951_; lean_object* v_snapshotTasks_4952_; lean_object* v___x_4954_; uint8_t v_isShared_4955_; uint8_t v_isSharedCheck_5028_; 
v___x_4942_ = lean_io_mono_nanos_now();
v___x_4943_ = lean_st_ref_take(v_a_4441_);
v_env_4944_ = lean_ctor_get(v___x_4943_, 0);
v_nextMacroScope_4945_ = lean_ctor_get(v___x_4943_, 1);
v_ngen_4946_ = lean_ctor_get(v___x_4943_, 2);
v_auxDeclNGen_4947_ = lean_ctor_get(v___x_4943_, 3);
v_traceState_4948_ = lean_ctor_get(v___x_4943_, 4);
v_recordedDeps_4949_ = lean_ctor_get(v___x_4943_, 6);
v_messages_4950_ = lean_ctor_get(v___x_4943_, 7);
v_infoState_4951_ = lean_ctor_get(v___x_4943_, 8);
v_snapshotTasks_4952_ = lean_ctor_get(v___x_4943_, 9);
v_isSharedCheck_5028_ = !lean_is_exclusive(v___x_4943_);
if (v_isSharedCheck_5028_ == 0)
{
lean_object* v_unused_5029_; 
v_unused_5029_ = lean_ctor_get(v___x_4943_, 5);
lean_dec(v_unused_5029_);
v___x_4954_ = v___x_4943_;
v_isShared_4955_ = v_isSharedCheck_5028_;
goto v_resetjp_4953_;
}
else
{
lean_inc(v_snapshotTasks_4952_);
lean_inc(v_infoState_4951_);
lean_inc(v_messages_4950_);
lean_inc(v_recordedDeps_4949_);
lean_inc(v_traceState_4948_);
lean_inc(v_auxDeclNGen_4947_);
lean_inc(v_ngen_4946_);
lean_inc(v_nextMacroScope_4945_);
lean_inc(v_env_4944_);
lean_dec(v___x_4943_);
v___x_4954_ = lean_box(0);
v_isShared_4955_ = v_isSharedCheck_5028_;
goto v_resetjp_4953_;
}
v_resetjp_4953_:
{
lean_object* v___x_4956_; lean_object* v___x_4957_; lean_object* v___x_4958_; lean_object* v___x_4960_; 
lean_inc(v_decl_4438_);
v___x_4956_ = l_Lean_Declaration_getNames(v_decl_4438_);
v___x_4957_ = l_List_foldl___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__1(v_env_4944_, v___x_4956_);
v___x_4958_ = lean_obj_once(&l_Lean_snapshotEnvLinterOptions___closed__2, &l_Lean_snapshotEnvLinterOptions___closed__2_once, _init_l_Lean_snapshotEnvLinterOptions___closed__2);
if (v_isShared_4955_ == 0)
{
lean_ctor_set(v___x_4954_, 5, v___x_4958_);
lean_ctor_set(v___x_4954_, 0, v___x_4957_);
v___x_4960_ = v___x_4954_;
goto v_reusejp_4959_;
}
else
{
lean_object* v_reuseFailAlloc_5027_; 
v_reuseFailAlloc_5027_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_5027_, 0, v___x_4957_);
lean_ctor_set(v_reuseFailAlloc_5027_, 1, v_nextMacroScope_4945_);
lean_ctor_set(v_reuseFailAlloc_5027_, 2, v_ngen_4946_);
lean_ctor_set(v_reuseFailAlloc_5027_, 3, v_auxDeclNGen_4947_);
lean_ctor_set(v_reuseFailAlloc_5027_, 4, v_traceState_4948_);
lean_ctor_set(v_reuseFailAlloc_5027_, 5, v___x_4958_);
lean_ctor_set(v_reuseFailAlloc_5027_, 6, v_recordedDeps_4949_);
lean_ctor_set(v_reuseFailAlloc_5027_, 7, v_messages_4950_);
lean_ctor_set(v_reuseFailAlloc_5027_, 8, v_infoState_4951_);
lean_ctor_set(v_reuseFailAlloc_5027_, 9, v_snapshotTasks_4952_);
v___x_4960_ = v_reuseFailAlloc_5027_;
goto v_reusejp_4959_;
}
v_reusejp_4959_:
{
lean_object* v___x_4961_; lean_object* v___x_4962_; lean_object* v___x_4963_; lean_object* v___x_4964_; lean_object* v___f_4965_; 
v___x_4961_ = lean_st_ref_put(v_a_4441_, v___x_4960_);
v___x_4962_ = lean_box(0);
v___x_4963_ = lean_box(v_hasTrace_4472_);
v___x_4964_ = lean_box(v___x_4941_);
lean_inc(v_decl_4438_);
v___f_4965_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___boxed), 11, 6);
lean_closure_set(v___f_4965_, 0, v_decl_4438_);
lean_closure_set(v___f_4965_, 1, v___x_4963_);
lean_closure_set(v___f_4965_, 2, v___x_4964_);
lean_closure_set(v___f_4965_, 3, v_cls_4615_);
lean_closure_set(v___f_4965_, 4, v___x_4958_);
lean_closure_set(v___f_4965_, 5, v___x_4962_);
switch(lean_obj_tag(v_decl_4438_))
{
case 2:
{
lean_object* v_val_4966_; lean_object* v___f_4967_; lean_object* v___x_4968_; 
lean_del_object(v___x_4938_);
v_val_4966_ = lean_ctor_get(v_decl_4438_, 0);
lean_inc_ref_n(v_val_4966_, 2);
lean_dec_ref_known(v_decl_4438_, 1);
v___f_4967_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__6___boxed), 7, 2);
lean_closure_set(v___f_4967_, 0, v_val_4966_);
lean_closure_set(v___f_4967_, 1, v___f_4965_);
v___x_4968_ = lean_st_ref_get(v_a_4441_);
if (v_forceExpose_4439_ == 0)
{
lean_object* v_env_4969_; lean_object* v___x_4970_; uint8_t v_isModule_4971_; 
v_env_4969_ = lean_ctor_get(v___x_4968_, 0);
lean_inc_ref(v_env_4969_);
lean_dec(v___x_4968_);
v___x_4970_ = l_Lean_Environment_header(v_env_4969_);
lean_dec_ref(v_env_4969_);
v_isModule_4971_ = lean_ctor_get_uint8(v___x_4970_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_4970_);
if (v_isModule_4971_ == 0)
{
lean_dec_ref(v_val_4966_);
v___y_4877_ = v_a_4936_;
v___y_4878_ = v___x_4942_;
v___y_4879_ = v___f_4967_;
v___y_4880_ = v___x_4962_;
goto v___jp_4876_;
}
else
{
if (v___x_4842_ == 0)
{
lean_object* v___x_4972_; lean_object* v___x_4973_; 
v___x_4972_ = lean_box(0);
v___x_4973_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__7(v_val_4966_, v___x_4941_, v___f_4967_, v___x_4972_, v_a_4440_, v_a_4441_);
lean_dec_ref(v_val_4966_);
v___y_4864_ = v_a_4936_;
v___y_4865_ = v___x_4942_;
v___y_4866_ = v___x_4973_;
goto v___jp_4863_;
}
else
{
lean_object* v_toConstantVal_4974_; lean_object* v_name_4975_; lean_object* v___x_4976_; lean_object* v___x_4977_; lean_object* v___x_4978_; lean_object* v___x_4979_; lean_object* v___x_4980_; lean_object* v___x_4981_; 
v_toConstantVal_4974_ = lean_ctor_get(v_val_4966_, 0);
v_name_4975_ = lean_ctor_get(v_toConstantVal_4974_, 0);
v___x_4976_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__2, &l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__2_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__2);
lean_inc(v_name_4975_);
v___x_4977_ = l_Lean_MessageData_ofName(v_name_4975_);
v___x_4978_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4978_, 0, v___x_4976_);
lean_ctor_set(v___x_4978_, 1, v___x_4977_);
v___x_4979_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3);
v___x_4980_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4980_, 0, v___x_4978_);
lean_ctor_set(v___x_4980_, 1, v___x_4979_);
v___x_4981_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4615_, v___x_4980_, v_a_4440_, v_a_4441_);
if (lean_obj_tag(v___x_4981_) == 0)
{
lean_object* v_a_4982_; lean_object* v___x_4983_; 
v_a_4982_ = lean_ctor_get(v___x_4981_, 0);
lean_inc(v_a_4982_);
lean_dec_ref_known(v___x_4981_, 1);
v___x_4983_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__7(v_val_4966_, v___x_4941_, v___f_4967_, v_a_4982_, v_a_4440_, v_a_4441_);
lean_dec_ref(v_val_4966_);
v___y_4864_ = v_a_4936_;
v___y_4865_ = v___x_4942_;
v___y_4866_ = v___x_4983_;
goto v___jp_4863_;
}
else
{
lean_object* v_a_4984_; 
lean_dec_ref(v___f_4967_);
lean_dec_ref(v_val_4966_);
v_a_4984_ = lean_ctor_get(v___x_4981_, 0);
lean_inc(v_a_4984_);
lean_dec_ref_known(v___x_4981_, 1);
v___y_4859_ = v_a_4936_;
v___y_4860_ = v___x_4942_;
v_a_4861_ = v_a_4984_;
goto v___jp_4858_;
}
}
}
}
else
{
lean_dec(v___x_4968_);
lean_dec_ref(v_val_4966_);
v___y_4877_ = v_a_4936_;
v___y_4878_ = v___x_4942_;
v___y_4879_ = v___f_4967_;
v___y_4880_ = v___x_4962_;
goto v___jp_4876_;
}
}
case 1:
{
lean_object* v_val_4985_; lean_object* v___x_4986_; 
lean_del_object(v___x_4938_);
v_val_4985_ = lean_ctor_get(v_decl_4438_, 0);
lean_inc_ref(v_val_4985_);
lean_dec_ref_known(v_decl_4438_, 1);
v___x_4986_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5(v___f_4965_, v___x_4941_, v_forceExpose_4439_, v___x_4962_, v_cls_4615_, v_val_4985_, v_a_4440_, v_a_4441_);
v___y_4864_ = v_a_4936_;
v___y_4865_ = v___x_4942_;
v___y_4866_ = v___x_4986_;
goto v___jp_4863_;
}
case 5:
{
lean_object* v_defns_4987_; 
lean_del_object(v___x_4938_);
v_defns_4987_ = lean_ctor_get(v_decl_4438_, 0);
if (lean_obj_tag(v_defns_4987_) == 1)
{
lean_object* v_tail_4988_; 
v_tail_4988_ = lean_ctor_get(v_defns_4987_, 1);
if (lean_obj_tag(v_tail_4988_) == 0)
{
lean_object* v_head_4989_; lean_object* v___x_4990_; 
lean_inc_ref(v_defns_4987_);
lean_dec_ref_known(v_decl_4438_, 1);
v_head_4989_ = lean_ctor_get(v_defns_4987_, 0);
lean_inc(v_head_4989_);
lean_dec_ref_known(v_defns_4987_, 2);
v___x_4990_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5(v___f_4965_, v___x_4941_, v_forceExpose_4439_, v___x_4962_, v_cls_4615_, v_head_4989_, v_a_4440_, v_a_4441_);
v___y_4864_ = v_a_4936_;
v___y_4865_ = v___x_4942_;
v___y_4866_ = v___x_4990_;
goto v___jp_4863_;
}
else
{
lean_object* v___x_4991_; 
lean_dec_ref(v___f_4965_);
lean_inc_ref(v_decl_4438_);
v___x_4991_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4(v_decl_4438_, v_cls_4615_, v_decl_4438_, v_a_4440_, v_a_4441_);
lean_dec_ref_known(v_decl_4438_, 1);
v___y_4864_ = v_a_4936_;
v___y_4865_ = v___x_4942_;
v___y_4866_ = v___x_4991_;
goto v___jp_4863_;
}
}
else
{
lean_object* v___x_4992_; 
lean_dec_ref(v___f_4965_);
lean_inc_ref(v_decl_4438_);
v___x_4992_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4(v_decl_4438_, v_cls_4615_, v_decl_4438_, v_a_4440_, v_a_4441_);
lean_dec_ref_known(v_decl_4438_, 1);
v___y_4864_ = v_a_4936_;
v___y_4865_ = v___x_4942_;
v___y_4866_ = v___x_4992_;
goto v___jp_4863_;
}
}
case 3:
{
lean_object* v_val_4993_; lean_object* v___f_4994_; lean_object* v___x_4995_; lean_object* v_env_4996_; lean_object* v___x_4997_; 
lean_del_object(v___x_4938_);
v_val_4993_ = lean_ctor_get(v_decl_4438_, 0);
lean_inc_ref_n(v_val_4993_, 2);
lean_dec_ref_known(v_decl_4438_, 1);
v___f_4994_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__8___boxed), 7, 2);
lean_closure_set(v___f_4994_, 0, v_val_4993_);
lean_closure_set(v___f_4994_, 1, v___f_4965_);
v___x_4995_ = lean_st_ref_get(v_a_4441_);
v_env_4996_ = lean_ctor_get(v___x_4995_, 0);
lean_inc_ref(v_env_4996_);
lean_dec(v___x_4995_);
v___x_4997_ = lean_st_ref_get(v_a_4441_);
if (v_forceExpose_4439_ == 0)
{
lean_object* v_env_4998_; lean_object* v___x_4999_; uint8_t v_isModule_5000_; 
v_env_4998_ = lean_ctor_get(v___x_4997_, 0);
lean_inc_ref(v_env_4998_);
lean_dec(v___x_4997_);
v___x_4999_ = l_Lean_Environment_header(v_env_4996_);
lean_dec_ref(v_env_4996_);
v_isModule_5000_ = lean_ctor_get_uint8(v___x_4999_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_4999_);
if (v_isModule_5000_ == 0)
{
lean_dec_ref(v_env_4998_);
lean_dec_ref(v_val_4993_);
v___y_4884_ = v_a_4936_;
v___y_4885_ = v___x_4942_;
v___y_4886_ = v___f_4994_;
v___y_4887_ = v___x_4962_;
goto v___jp_4883_;
}
else
{
uint8_t v_isExporting_5001_; 
v_isExporting_5001_ = lean_ctor_get_uint8(v_env_4998_, sizeof(void*)*13);
lean_dec_ref(v_env_4998_);
if (v_isExporting_5001_ == 0)
{
if (v___x_4842_ == 0)
{
lean_object* v___x_5002_; lean_object* v___x_5003_; 
v___x_5002_ = lean_box(0);
v___x_5003_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__10(v_val_4993_, v___f_4994_, v___x_5002_, v_a_4440_, v_a_4441_);
lean_dec_ref(v_val_4993_);
v___y_4864_ = v_a_4936_;
v___y_4865_ = v___x_4942_;
v___y_4866_ = v___x_5003_;
goto v___jp_4863_;
}
else
{
lean_object* v_toConstantVal_5004_; lean_object* v_name_5005_; lean_object* v___x_5006_; lean_object* v___x_5007_; lean_object* v___x_5008_; lean_object* v___x_5009_; lean_object* v___x_5010_; lean_object* v___x_5011_; 
v_toConstantVal_5004_ = lean_ctor_get(v_val_4993_, 0);
v_name_5005_ = lean_ctor_get(v_toConstantVal_5004_, 0);
v___x_5006_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__4, &l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__4_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__4);
lean_inc(v_name_5005_);
v___x_5007_ = l_Lean_MessageData_ofName(v_name_5005_);
v___x_5008_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5008_, 0, v___x_5006_);
lean_ctor_set(v___x_5008_, 1, v___x_5007_);
v___x_5009_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3);
v___x_5010_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5010_, 0, v___x_5008_);
lean_ctor_set(v___x_5010_, 1, v___x_5009_);
v___x_5011_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4615_, v___x_5010_, v_a_4440_, v_a_4441_);
if (lean_obj_tag(v___x_5011_) == 0)
{
lean_object* v_a_5012_; lean_object* v___x_5013_; 
v_a_5012_ = lean_ctor_get(v___x_5011_, 0);
lean_inc(v_a_5012_);
lean_dec_ref_known(v___x_5011_, 1);
v___x_5013_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__10(v_val_4993_, v___f_4994_, v_a_5012_, v_a_4440_, v_a_4441_);
lean_dec_ref(v_val_4993_);
v___y_4864_ = v_a_4936_;
v___y_4865_ = v___x_4942_;
v___y_4866_ = v___x_5013_;
goto v___jp_4863_;
}
else
{
lean_object* v_a_5014_; 
lean_dec_ref(v___f_4994_);
lean_dec_ref(v_val_4993_);
v_a_5014_ = lean_ctor_get(v___x_5011_, 0);
lean_inc(v_a_5014_);
lean_dec_ref_known(v___x_5011_, 1);
v___y_4859_ = v_a_4936_;
v___y_4860_ = v___x_4942_;
v_a_4861_ = v_a_5014_;
goto v___jp_4858_;
}
}
}
else
{
lean_dec_ref(v_val_4993_);
v___y_4884_ = v_a_4936_;
v___y_4885_ = v___x_4942_;
v___y_4886_ = v___f_4994_;
v___y_4887_ = v___x_4962_;
goto v___jp_4883_;
}
}
}
else
{
lean_dec(v___x_4997_);
lean_dec_ref(v_env_4996_);
lean_dec_ref(v_val_4993_);
v___y_4884_ = v_a_4936_;
v___y_4885_ = v___x_4942_;
v___y_4886_ = v___f_4994_;
v___y_4887_ = v___x_4962_;
goto v___jp_4883_;
}
}
case 0:
{
lean_object* v_val_5015_; lean_object* v_toConstantVal_5016_; lean_object* v_name_5017_; lean_object* v___x_5019_; 
lean_dec_ref(v___f_4965_);
v_val_5015_ = lean_ctor_get(v_decl_4438_, 0);
v_toConstantVal_5016_ = lean_ctor_get(v_val_5015_, 0);
v_name_5017_ = lean_ctor_get(v_toConstantVal_5016_, 0);
lean_inc_ref(v_val_5015_);
if (v_isShared_4939_ == 0)
{
lean_ctor_set(v___x_4938_, 0, v_val_5015_);
v___x_5019_ = v___x_4938_;
goto v_reusejp_5018_;
}
else
{
lean_object* v_reuseFailAlloc_5025_; 
v_reuseFailAlloc_5025_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5025_, 0, v_val_5015_);
v___x_5019_ = v_reuseFailAlloc_5025_;
goto v_reusejp_5018_;
}
v_reusejp_5018_:
{
uint8_t v___x_5020_; lean_object* v___x_5021_; lean_object* v___x_5022_; lean_object* v___x_5023_; lean_object* v___x_5024_; 
v___x_5020_ = 2;
v___x_5021_ = lean_box(v___x_5020_);
v___x_5022_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5022_, 0, v___x_5019_);
lean_ctor_set(v___x_5022_, 1, v___x_5021_);
lean_inc(v_name_5017_);
v___x_5023_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5023_, 0, v_name_5017_);
lean_ctor_set(v___x_5023_, 1, v___x_5022_);
v___x_5024_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9(v_decl_4438_, v_hasTrace_4472_, v___x_4941_, v_cls_4615_, v___x_4958_, v___x_4962_, v___x_5023_, v___x_4962_, v_a_4440_, v_a_4441_);
v___y_4864_ = v_a_4936_;
v___y_4865_ = v___x_4942_;
v___y_4866_ = v___x_5024_;
goto v___jp_4863_;
}
}
default: 
{
lean_object* v___x_5026_; 
lean_dec_ref(v___f_4965_);
lean_del_object(v___x_4938_);
lean_inc(v_decl_4438_);
v___x_5026_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4(v_decl_4438_, v_cls_4615_, v_decl_4438_, v_a_4440_, v_a_4441_);
lean_dec(v_decl_4438_);
v___y_4864_ = v_a_4936_;
v___y_4865_ = v___x_4942_;
v___y_4866_ = v___x_5026_;
goto v___jp_4863_;
}
}
}
}
}
else
{
lean_object* v___x_5030_; lean_object* v___x_5031_; lean_object* v_env_5032_; lean_object* v_nextMacroScope_5033_; lean_object* v_ngen_5034_; lean_object* v_auxDeclNGen_5035_; lean_object* v_traceState_5036_; lean_object* v_recordedDeps_5037_; lean_object* v_messages_5038_; lean_object* v_infoState_5039_; lean_object* v_snapshotTasks_5040_; lean_object* v___x_5042_; uint8_t v_isShared_5043_; uint8_t v_isSharedCheck_5115_; 
v___x_5030_ = lean_io_get_num_heartbeats();
v___x_5031_ = lean_st_ref_take(v_a_4441_);
v_env_5032_ = lean_ctor_get(v___x_5031_, 0);
v_nextMacroScope_5033_ = lean_ctor_get(v___x_5031_, 1);
v_ngen_5034_ = lean_ctor_get(v___x_5031_, 2);
v_auxDeclNGen_5035_ = lean_ctor_get(v___x_5031_, 3);
v_traceState_5036_ = lean_ctor_get(v___x_5031_, 4);
v_recordedDeps_5037_ = lean_ctor_get(v___x_5031_, 6);
v_messages_5038_ = lean_ctor_get(v___x_5031_, 7);
v_infoState_5039_ = lean_ctor_get(v___x_5031_, 8);
v_snapshotTasks_5040_ = lean_ctor_get(v___x_5031_, 9);
v_isSharedCheck_5115_ = !lean_is_exclusive(v___x_5031_);
if (v_isSharedCheck_5115_ == 0)
{
lean_object* v_unused_5116_; 
v_unused_5116_ = lean_ctor_get(v___x_5031_, 5);
lean_dec(v_unused_5116_);
v___x_5042_ = v___x_5031_;
v_isShared_5043_ = v_isSharedCheck_5115_;
goto v_resetjp_5041_;
}
else
{
lean_inc(v_snapshotTasks_5040_);
lean_inc(v_infoState_5039_);
lean_inc(v_messages_5038_);
lean_inc(v_recordedDeps_5037_);
lean_inc(v_traceState_5036_);
lean_inc(v_auxDeclNGen_5035_);
lean_inc(v_ngen_5034_);
lean_inc(v_nextMacroScope_5033_);
lean_inc(v_env_5032_);
lean_dec(v___x_5031_);
v___x_5042_ = lean_box(0);
v_isShared_5043_ = v_isSharedCheck_5115_;
goto v_resetjp_5041_;
}
v_resetjp_5041_:
{
lean_object* v___x_5044_; lean_object* v___x_5045_; lean_object* v___x_5046_; lean_object* v___x_5048_; 
lean_inc(v_decl_4438_);
v___x_5044_ = l_Lean_Declaration_getNames(v_decl_4438_);
v___x_5045_ = l_List_foldl___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__1(v_env_5032_, v___x_5044_);
v___x_5046_ = lean_obj_once(&l_Lean_snapshotEnvLinterOptions___closed__2, &l_Lean_snapshotEnvLinterOptions___closed__2_once, _init_l_Lean_snapshotEnvLinterOptions___closed__2);
if (v_isShared_5043_ == 0)
{
lean_ctor_set(v___x_5042_, 5, v___x_5046_);
lean_ctor_set(v___x_5042_, 0, v___x_5045_);
v___x_5048_ = v___x_5042_;
goto v_reusejp_5047_;
}
else
{
lean_object* v_reuseFailAlloc_5114_; 
v_reuseFailAlloc_5114_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_5114_, 0, v___x_5045_);
lean_ctor_set(v_reuseFailAlloc_5114_, 1, v_nextMacroScope_5033_);
lean_ctor_set(v_reuseFailAlloc_5114_, 2, v_ngen_5034_);
lean_ctor_set(v_reuseFailAlloc_5114_, 3, v_auxDeclNGen_5035_);
lean_ctor_set(v_reuseFailAlloc_5114_, 4, v_traceState_5036_);
lean_ctor_set(v_reuseFailAlloc_5114_, 5, v___x_5046_);
lean_ctor_set(v_reuseFailAlloc_5114_, 6, v_recordedDeps_5037_);
lean_ctor_set(v_reuseFailAlloc_5114_, 7, v_messages_5038_);
lean_ctor_set(v_reuseFailAlloc_5114_, 8, v_infoState_5039_);
lean_ctor_set(v_reuseFailAlloc_5114_, 9, v_snapshotTasks_5040_);
v___x_5048_ = v_reuseFailAlloc_5114_;
goto v_reusejp_5047_;
}
v_reusejp_5047_:
{
lean_object* v___x_5049_; lean_object* v___x_5050_; lean_object* v___x_5051_; lean_object* v___f_5052_; 
v___x_5049_ = lean_st_ref_put(v_a_4441_, v___x_5048_);
v___x_5050_ = lean_box(0);
v___x_5051_ = lean_box(v___x_4941_);
lean_inc(v_decl_4438_);
v___f_5052_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__14___boxed), 10, 5);
lean_closure_set(v___f_5052_, 0, v_decl_4438_);
lean_closure_set(v___f_5052_, 1, v___x_5051_);
lean_closure_set(v___f_5052_, 2, v_cls_4615_);
lean_closure_set(v___f_5052_, 3, v___x_5046_);
lean_closure_set(v___f_5052_, 4, v___x_5050_);
switch(lean_obj_tag(v_decl_4438_))
{
case 2:
{
lean_object* v_val_5053_; lean_object* v___f_5054_; lean_object* v___x_5055_; 
lean_del_object(v___x_4938_);
v_val_5053_ = lean_ctor_get(v_decl_4438_, 0);
lean_inc_ref_n(v_val_5053_, 2);
lean_dec_ref_known(v_decl_4438_, 1);
v___f_5054_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__6___boxed), 7, 2);
lean_closure_set(v___f_5054_, 0, v_val_5053_);
lean_closure_set(v___f_5054_, 1, v___f_5052_);
v___x_5055_ = lean_st_ref_get(v_a_4441_);
if (v_forceExpose_4439_ == 0)
{
lean_object* v_env_5056_; lean_object* v___x_5057_; uint8_t v_isModule_5058_; 
v_env_5056_ = lean_ctor_get(v___x_5055_, 0);
lean_inc_ref(v_env_5056_);
lean_dec(v___x_5055_);
v___x_5057_ = l_Lean_Environment_header(v_env_5056_);
lean_dec_ref(v_env_5056_);
v_isModule_5058_ = lean_ctor_get_uint8(v___x_5057_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_5057_);
if (v_isModule_5058_ == 0)
{
lean_dec_ref(v_val_5053_);
v___y_4928_ = v_a_4936_;
v___y_4929_ = v___x_5030_;
v___y_4930_ = v___x_5050_;
v___y_4931_ = v___f_5054_;
goto v___jp_4927_;
}
else
{
if (v___x_4842_ == 0)
{
lean_object* v___x_5059_; lean_object* v___x_5060_; 
v___x_5059_ = lean_box(0);
v___x_5060_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__13(v_val_5053_, v___f_5054_, v___x_5059_, v_a_4440_, v_a_4441_);
lean_dec_ref(v_val_5053_);
v___y_4908_ = v___x_5030_;
v___y_4909_ = v_a_4936_;
v___y_4910_ = v___x_5060_;
goto v___jp_4907_;
}
else
{
lean_object* v_toConstantVal_5061_; lean_object* v_name_5062_; lean_object* v___x_5063_; lean_object* v___x_5064_; lean_object* v___x_5065_; lean_object* v___x_5066_; lean_object* v___x_5067_; lean_object* v___x_5068_; 
v_toConstantVal_5061_ = lean_ctor_get(v_val_5053_, 0);
v_name_5062_ = lean_ctor_get(v_toConstantVal_5061_, 0);
v___x_5063_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__2, &l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__2_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__2);
lean_inc(v_name_5062_);
v___x_5064_ = l_Lean_MessageData_ofName(v_name_5062_);
v___x_5065_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5065_, 0, v___x_5063_);
lean_ctor_set(v___x_5065_, 1, v___x_5064_);
v___x_5066_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3);
v___x_5067_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5067_, 0, v___x_5065_);
lean_ctor_set(v___x_5067_, 1, v___x_5066_);
v___x_5068_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4615_, v___x_5067_, v_a_4440_, v_a_4441_);
if (lean_obj_tag(v___x_5068_) == 0)
{
lean_object* v_a_5069_; lean_object* v___x_5070_; 
v_a_5069_ = lean_ctor_get(v___x_5068_, 0);
lean_inc(v_a_5069_);
lean_dec_ref_known(v___x_5068_, 1);
v___x_5070_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__13(v_val_5053_, v___f_5054_, v_a_5069_, v_a_4440_, v_a_4441_);
lean_dec_ref(v_val_5053_);
v___y_4908_ = v___x_5030_;
v___y_4909_ = v_a_4936_;
v___y_4910_ = v___x_5070_;
goto v___jp_4907_;
}
else
{
lean_object* v_a_5071_; 
lean_dec_ref(v___f_5054_);
lean_dec_ref(v_val_5053_);
v_a_5071_ = lean_ctor_get(v___x_5068_, 0);
lean_inc(v_a_5071_);
lean_dec_ref_known(v___x_5068_, 1);
v___y_4903_ = v___x_5030_;
v___y_4904_ = v_a_4936_;
v_a_4905_ = v_a_5071_;
goto v___jp_4902_;
}
}
}
}
else
{
lean_dec(v___x_5055_);
lean_dec_ref(v_val_5053_);
v___y_4928_ = v_a_4936_;
v___y_4929_ = v___x_5030_;
v___y_4930_ = v___x_5050_;
v___y_4931_ = v___f_5054_;
goto v___jp_4927_;
}
}
case 1:
{
lean_object* v_val_5072_; lean_object* v___x_5073_; 
lean_del_object(v___x_4938_);
v_val_5072_ = lean_ctor_get(v_decl_4438_, 0);
lean_inc_ref(v_val_5072_);
lean_dec_ref_known(v_decl_4438_, 1);
v___x_5073_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__11(v___f_5052_, v_forceExpose_4439_, v___x_5050_, v_cls_4615_, v_val_5072_, v_a_4440_, v_a_4441_);
v___y_4908_ = v___x_5030_;
v___y_4909_ = v_a_4936_;
v___y_4910_ = v___x_5073_;
goto v___jp_4907_;
}
case 5:
{
lean_object* v_defns_5074_; 
lean_del_object(v___x_4938_);
v_defns_5074_ = lean_ctor_get(v_decl_4438_, 0);
if (lean_obj_tag(v_defns_5074_) == 1)
{
lean_object* v_tail_5075_; 
v_tail_5075_ = lean_ctor_get(v_defns_5074_, 1);
if (lean_obj_tag(v_tail_5075_) == 0)
{
lean_object* v_head_5076_; lean_object* v___x_5077_; 
lean_inc_ref(v_defns_5074_);
lean_dec_ref_known(v_decl_4438_, 1);
v_head_5076_ = lean_ctor_get(v_defns_5074_, 0);
lean_inc(v_head_5076_);
lean_dec_ref_known(v_defns_5074_, 2);
v___x_5077_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__11(v___f_5052_, v_forceExpose_4439_, v___x_5050_, v_cls_4615_, v_head_5076_, v_a_4440_, v_a_4441_);
v___y_4908_ = v___x_5030_;
v___y_4909_ = v_a_4936_;
v___y_4910_ = v___x_5077_;
goto v___jp_4907_;
}
else
{
lean_object* v___x_5078_; 
lean_dec_ref(v___f_5052_);
lean_inc_ref(v_decl_4438_);
v___x_5078_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4(v_decl_4438_, v_cls_4615_, v_decl_4438_, v_a_4440_, v_a_4441_);
lean_dec_ref_known(v_decl_4438_, 1);
v___y_4908_ = v___x_5030_;
v___y_4909_ = v_a_4936_;
v___y_4910_ = v___x_5078_;
goto v___jp_4907_;
}
}
else
{
lean_object* v___x_5079_; 
lean_dec_ref(v___f_5052_);
lean_inc_ref(v_decl_4438_);
v___x_5079_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4(v_decl_4438_, v_cls_4615_, v_decl_4438_, v_a_4440_, v_a_4441_);
lean_dec_ref_known(v_decl_4438_, 1);
v___y_4908_ = v___x_5030_;
v___y_4909_ = v_a_4936_;
v___y_4910_ = v___x_5079_;
goto v___jp_4907_;
}
}
case 3:
{
lean_object* v_val_5080_; lean_object* v___f_5081_; lean_object* v___x_5082_; lean_object* v_env_5083_; lean_object* v___x_5084_; 
lean_del_object(v___x_4938_);
v_val_5080_ = lean_ctor_get(v_decl_4438_, 0);
lean_inc_ref_n(v_val_5080_, 2);
lean_dec_ref_known(v_decl_4438_, 1);
v___f_5081_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__8___boxed), 7, 2);
lean_closure_set(v___f_5081_, 0, v_val_5080_);
lean_closure_set(v___f_5081_, 1, v___f_5052_);
v___x_5082_ = lean_st_ref_get(v_a_4441_);
v_env_5083_ = lean_ctor_get(v___x_5082_, 0);
lean_inc_ref(v_env_5083_);
lean_dec(v___x_5082_);
v___x_5084_ = lean_st_ref_get(v_a_4441_);
if (v_forceExpose_4439_ == 0)
{
lean_object* v_env_5085_; lean_object* v___x_5086_; uint8_t v_isModule_5087_; 
v_env_5085_ = lean_ctor_get(v___x_5084_, 0);
lean_inc_ref(v_env_5085_);
lean_dec(v___x_5084_);
v___x_5086_ = l_Lean_Environment_header(v_env_5083_);
lean_dec_ref(v_env_5083_);
v_isModule_5087_ = lean_ctor_get_uint8(v___x_5086_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_5086_);
if (v_isModule_5087_ == 0)
{
lean_dec_ref(v_env_5085_);
lean_dec_ref(v_val_5080_);
v___y_4921_ = v_a_4936_;
v___y_4922_ = v___x_5030_;
v___y_4923_ = v___f_5081_;
v___y_4924_ = v___x_5050_;
goto v___jp_4920_;
}
else
{
uint8_t v_isExporting_5088_; 
v_isExporting_5088_ = lean_ctor_get_uint8(v_env_5085_, sizeof(void*)*13);
lean_dec_ref(v_env_5085_);
if (v_isExporting_5088_ == 0)
{
if (v___x_4842_ == 0)
{
lean_object* v___x_5089_; lean_object* v___x_5090_; 
v___x_5089_ = lean_box(0);
v___x_5090_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__10(v_val_5080_, v___f_5081_, v___x_5089_, v_a_4440_, v_a_4441_);
lean_dec_ref(v_val_5080_);
v___y_4908_ = v___x_5030_;
v___y_4909_ = v_a_4936_;
v___y_4910_ = v___x_5090_;
goto v___jp_4907_;
}
else
{
lean_object* v_toConstantVal_5091_; lean_object* v_name_5092_; lean_object* v___x_5093_; lean_object* v___x_5094_; lean_object* v___x_5095_; lean_object* v___x_5096_; lean_object* v___x_5097_; lean_object* v___x_5098_; 
v_toConstantVal_5091_ = lean_ctor_get(v_val_5080_, 0);
v_name_5092_ = lean_ctor_get(v_toConstantVal_5091_, 0);
v___x_5093_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__4, &l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__4_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__4);
lean_inc(v_name_5092_);
v___x_5094_ = l_Lean_MessageData_ofName(v_name_5092_);
v___x_5095_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5095_, 0, v___x_5093_);
lean_ctor_set(v___x_5095_, 1, v___x_5094_);
v___x_5096_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__5___closed__3);
v___x_5097_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5097_, 0, v___x_5095_);
lean_ctor_set(v___x_5097_, 1, v___x_5096_);
v___x_5098_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4615_, v___x_5097_, v_a_4440_, v_a_4441_);
if (lean_obj_tag(v___x_5098_) == 0)
{
lean_object* v_a_5099_; lean_object* v___x_5100_; 
v_a_5099_ = lean_ctor_get(v___x_5098_, 0);
lean_inc(v_a_5099_);
lean_dec_ref_known(v___x_5098_, 1);
v___x_5100_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__10(v_val_5080_, v___f_5081_, v_a_5099_, v_a_4440_, v_a_4441_);
lean_dec_ref(v_val_5080_);
v___y_4908_ = v___x_5030_;
v___y_4909_ = v_a_4936_;
v___y_4910_ = v___x_5100_;
goto v___jp_4907_;
}
else
{
lean_object* v_a_5101_; 
lean_dec_ref(v___f_5081_);
lean_dec_ref(v_val_5080_);
v_a_5101_ = lean_ctor_get(v___x_5098_, 0);
lean_inc(v_a_5101_);
lean_dec_ref_known(v___x_5098_, 1);
v___y_4903_ = v___x_5030_;
v___y_4904_ = v_a_4936_;
v_a_4905_ = v_a_5101_;
goto v___jp_4902_;
}
}
}
else
{
lean_dec_ref(v_val_5080_);
v___y_4921_ = v_a_4936_;
v___y_4922_ = v___x_5030_;
v___y_4923_ = v___f_5081_;
v___y_4924_ = v___x_5050_;
goto v___jp_4920_;
}
}
}
else
{
lean_dec(v___x_5084_);
lean_dec_ref(v_env_5083_);
lean_dec_ref(v_val_5080_);
v___y_4921_ = v_a_4936_;
v___y_4922_ = v___x_5030_;
v___y_4923_ = v___f_5081_;
v___y_4924_ = v___x_5050_;
goto v___jp_4920_;
}
}
case 0:
{
lean_object* v_val_5102_; lean_object* v_toConstantVal_5103_; lean_object* v_name_5104_; lean_object* v___x_5106_; 
lean_dec_ref(v___f_5052_);
v_val_5102_ = lean_ctor_get(v_decl_4438_, 0);
v_toConstantVal_5103_ = lean_ctor_get(v_val_5102_, 0);
v_name_5104_ = lean_ctor_get(v_toConstantVal_5103_, 0);
lean_inc_ref(v_val_5102_);
if (v_isShared_4939_ == 0)
{
lean_ctor_set(v___x_4938_, 0, v_val_5102_);
v___x_5106_ = v___x_4938_;
goto v_reusejp_5105_;
}
else
{
lean_object* v_reuseFailAlloc_5112_; 
v_reuseFailAlloc_5112_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5112_, 0, v_val_5102_);
v___x_5106_ = v_reuseFailAlloc_5112_;
goto v_reusejp_5105_;
}
v_reusejp_5105_:
{
uint8_t v___x_5107_; lean_object* v___x_5108_; lean_object* v___x_5109_; lean_object* v___x_5110_; lean_object* v___x_5111_; 
v___x_5107_ = 2;
v___x_5108_ = lean_box(v___x_5107_);
v___x_5109_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5109_, 0, v___x_5106_);
lean_ctor_set(v___x_5109_, 1, v___x_5108_);
lean_inc(v_name_5104_);
v___x_5110_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5110_, 0, v_name_5104_);
lean_ctor_set(v___x_5110_, 1, v___x_5109_);
v___x_5111_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__14(v_decl_4438_, v___x_4941_, v_cls_4615_, v___x_5046_, v___x_5050_, v___x_5110_, v___x_5050_, v_a_4440_, v_a_4441_);
v___y_4908_ = v___x_5030_;
v___y_4909_ = v_a_4936_;
v___y_4910_ = v___x_5111_;
goto v___jp_4907_;
}
}
default: 
{
lean_object* v___x_5113_; 
lean_dec_ref(v___f_5052_);
lean_del_object(v___x_4938_);
lean_inc(v_decl_4438_);
v___x_5113_ = l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4(v_decl_4438_, v_cls_4615_, v_decl_4438_, v_a_4440_, v_a_4441_);
lean_dec(v_decl_4438_);
v___y_4908_ = v___x_5030_;
v___y_4909_ = v_a_4936_;
v___y_4910_ = v___x_5113_;
goto v___jp_4907_;
}
}
}
}
}
}
}
}
v___jp_4443_:
{
lean_object* v___x_4447_; lean_object* v___x_4449_; uint8_t v_isShared_4450_; uint8_t v_isSharedCheck_4454_; 
v___x_4447_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_4445_, v___y_4444_);
v_isSharedCheck_4454_ = !lean_is_exclusive(v___x_4447_);
if (v_isSharedCheck_4454_ == 0)
{
lean_object* v_unused_4455_; 
v_unused_4455_ = lean_ctor_get(v___x_4447_, 0);
lean_dec(v_unused_4455_);
v___x_4449_ = v___x_4447_;
v_isShared_4450_ = v_isSharedCheck_4454_;
goto v_resetjp_4448_;
}
else
{
lean_dec(v___x_4447_);
v___x_4449_ = lean_box(0);
v_isShared_4450_ = v_isSharedCheck_4454_;
goto v_resetjp_4448_;
}
v_resetjp_4448_:
{
lean_object* v___x_4452_; 
if (v_isShared_4450_ == 0)
{
lean_ctor_set_tag(v___x_4449_, 1);
lean_ctor_set(v___x_4449_, 0, v_a_4446_);
v___x_4452_ = v___x_4449_;
goto v_reusejp_4451_;
}
else
{
lean_object* v_reuseFailAlloc_4453_; 
v_reuseFailAlloc_4453_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4453_, 0, v_a_4446_);
v___x_4452_ = v_reuseFailAlloc_4453_;
goto v_reusejp_4451_;
}
v_reusejp_4451_:
{
return v___x_4452_;
}
}
}
v___jp_4456_:
{
lean_object* v___x_4460_; lean_object* v___x_4462_; uint8_t v_isShared_4463_; uint8_t v_isSharedCheck_4467_; 
v___x_4460_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_4458_, v___y_4457_);
v_isSharedCheck_4467_ = !lean_is_exclusive(v___x_4460_);
if (v_isSharedCheck_4467_ == 0)
{
lean_object* v_unused_4468_; 
v_unused_4468_ = lean_ctor_get(v___x_4460_, 0);
lean_dec(v_unused_4468_);
v___x_4462_ = v___x_4460_;
v_isShared_4463_ = v_isSharedCheck_4467_;
goto v_resetjp_4461_;
}
else
{
lean_dec(v___x_4460_);
v___x_4462_ = lean_box(0);
v_isShared_4463_ = v_isSharedCheck_4467_;
goto v_resetjp_4461_;
}
v_resetjp_4461_:
{
lean_object* v___x_4465_; 
if (v_isShared_4463_ == 0)
{
lean_ctor_set_tag(v___x_4462_, 1);
lean_ctor_set(v___x_4462_, 0, v_a_4459_);
v___x_4465_ = v___x_4462_;
goto v_reusejp_4464_;
}
else
{
lean_object* v_reuseFailAlloc_4466_; 
v_reuseFailAlloc_4466_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4466_, 0, v_a_4459_);
v___x_4465_ = v_reuseFailAlloc_4466_;
goto v_reusejp_4464_;
}
v_reusejp_4464_:
{
return v___x_4465_;
}
}
}
v___jp_4473_:
{
lean_object* v___x_4486_; 
lean_inc_ref(v___y_4484_);
v___x_4486_ = l_Lean_Environment_AddConstAsyncResult_commitConst(v___y_4483_, v___y_4484_, v___y_4482_, v___y_4485_);
if (lean_obj_tag(v___x_4486_) == 0)
{
lean_object* v___x_4487_; lean_object* v___x_4489_; uint8_t v_isShared_4490_; uint8_t v_isSharedCheck_4542_; 
lean_dec_ref_known(v___x_4486_, 1);
lean_dec(v___y_4477_);
lean_inc_ref(v___y_4480_);
v___x_4487_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_4480_, v___y_4475_);
v_isSharedCheck_4542_ = !lean_is_exclusive(v___x_4487_);
if (v_isSharedCheck_4542_ == 0)
{
lean_object* v_unused_4543_; 
v_unused_4543_ = lean_ctor_get(v___x_4487_, 0);
lean_dec(v_unused_4543_);
v___x_4489_ = v___x_4487_;
v_isShared_4490_ = v_isSharedCheck_4542_;
goto v_resetjp_4488_;
}
else
{
lean_dec(v___x_4487_);
v___x_4489_ = lean_box(0);
v_isShared_4490_ = v_isSharedCheck_4542_;
goto v_resetjp_4488_;
}
v_resetjp_4488_:
{
lean_object* v___x_4491_; lean_object* v___x_4492_; uint8_t v___x_4493_; 
v___x_4491_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_4481_);
v___x_4492_ = l_Lean_Elab_async;
v___x_4493_ = l_Lean_Option_get___at___00Lean_Kernel_Environment_addDecl_spec__0(v___x_4491_, v___x_4492_);
lean_dec_ref(v___x_4491_);
if (v___x_4493_ == 0)
{
lean_object* v___x_4494_; lean_object* v_r_4495_; 
lean_del_object(v___x_4489_);
lean_dec_ref(v___y_4479_);
lean_dec_ref(v___y_4474_);
v___x_4494_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_4484_, v___y_4475_);
lean_dec_ref(v___x_4494_);
v_r_4495_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_4438_, v___y_4481_, v___y_4475_);
if (lean_obj_tag(v_r_4495_) == 0)
{
lean_object* v_a_4496_; lean_object* v___x_4498_; uint8_t v_isShared_4499_; uint8_t v_isSharedCheck_4514_; 
v_a_4496_ = lean_ctor_get(v_r_4495_, 0);
v_isSharedCheck_4514_ = !lean_is_exclusive(v_r_4495_);
if (v_isSharedCheck_4514_ == 0)
{
v___x_4498_ = v_r_4495_;
v_isShared_4499_ = v_isSharedCheck_4514_;
goto v_resetjp_4497_;
}
else
{
lean_inc(v_a_4496_);
lean_dec(v_r_4495_);
v___x_4498_ = lean_box(0);
v_isShared_4499_ = v_isSharedCheck_4514_;
goto v_resetjp_4497_;
}
v_resetjp_4497_:
{
lean_object* v___x_4501_; 
lean_inc(v_a_4496_);
if (v_isShared_4499_ == 0)
{
lean_ctor_set_tag(v___x_4498_, 1);
v___x_4501_ = v___x_4498_;
goto v_reusejp_4500_;
}
else
{
lean_object* v_reuseFailAlloc_4513_; 
v_reuseFailAlloc_4513_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4513_, 0, v_a_4496_);
v___x_4501_ = v_reuseFailAlloc_4513_;
goto v_reusejp_4500_;
}
v_reusejp_4500_:
{
lean_object* v___x_4502_; 
v___x_4502_ = lean_apply_2(v___y_4476_, v___x_4501_, lean_box(0));
if (lean_obj_tag(v___x_4502_) == 0)
{
lean_object* v___x_4503_; lean_object* v___x_4505_; uint8_t v_isShared_4506_; uint8_t v_isSharedCheck_4510_; 
lean_dec_ref_known(v___x_4502_, 1);
v___x_4503_ = l_Lean_setEnv___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_addAsAxiom_spec__1___redArg(v___y_4480_, v___y_4475_);
v_isSharedCheck_4510_ = !lean_is_exclusive(v___x_4503_);
if (v_isSharedCheck_4510_ == 0)
{
lean_object* v_unused_4511_; 
v_unused_4511_ = lean_ctor_get(v___x_4503_, 0);
lean_dec(v_unused_4511_);
v___x_4505_ = v___x_4503_;
v_isShared_4506_ = v_isSharedCheck_4510_;
goto v_resetjp_4504_;
}
else
{
lean_dec(v___x_4503_);
v___x_4505_ = lean_box(0);
v_isShared_4506_ = v_isSharedCheck_4510_;
goto v_resetjp_4504_;
}
v_resetjp_4504_:
{
lean_object* v___x_4508_; 
if (v_isShared_4506_ == 0)
{
lean_ctor_set(v___x_4505_, 0, v_a_4496_);
v___x_4508_ = v___x_4505_;
goto v_reusejp_4507_;
}
else
{
lean_object* v_reuseFailAlloc_4509_; 
v_reuseFailAlloc_4509_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4509_, 0, v_a_4496_);
v___x_4508_ = v_reuseFailAlloc_4509_;
goto v_reusejp_4507_;
}
v_reusejp_4507_:
{
return v___x_4508_;
}
}
}
else
{
lean_object* v_a_4512_; 
lean_dec(v_a_4496_);
v_a_4512_ = lean_ctor_get(v___x_4502_, 0);
lean_inc(v_a_4512_);
lean_dec_ref_known(v___x_4502_, 1);
v___y_4457_ = v___y_4475_;
v___y_4458_ = v___y_4480_;
v_a_4459_ = v_a_4512_;
goto v___jp_4456_;
}
}
}
}
else
{
lean_object* v_a_4515_; lean_object* v___x_4516_; lean_object* v___x_4517_; 
v_a_4515_ = lean_ctor_get(v_r_4495_, 0);
lean_inc(v_a_4515_);
lean_dec_ref_known(v_r_4495_, 1);
v___x_4516_ = lean_box(0);
v___x_4517_ = lean_apply_2(v___y_4476_, v___x_4516_, lean_box(0));
if (lean_obj_tag(v___x_4517_) == 0)
{
lean_dec_ref_known(v___x_4517_, 1);
v___y_4457_ = v___y_4475_;
v___y_4458_ = v___y_4480_;
v_a_4459_ = v_a_4515_;
goto v___jp_4456_;
}
else
{
lean_object* v_a_4518_; 
lean_dec(v_a_4515_);
v_a_4518_ = lean_ctor_get(v___x_4517_, 0);
lean_inc(v_a_4518_);
lean_dec_ref_known(v___x_4517_, 1);
v___y_4457_ = v___y_4475_;
v___y_4458_ = v___y_4480_;
v_a_4459_ = v_a_4518_;
goto v___jp_4456_;
}
}
}
else
{
lean_object* v___x_4519_; lean_object* v___x_4521_; 
lean_dec_ref(v___y_4484_);
lean_dec_ref(v___y_4480_);
lean_dec_ref(v___y_4476_);
lean_dec(v_decl_4438_);
v___x_4519_ = l_IO_CancelToken_new();
if (v_isShared_4490_ == 0)
{
lean_ctor_set_tag(v___x_4489_, 1);
lean_ctor_set(v___x_4489_, 0, v___x_4519_);
v___x_4521_ = v___x_4489_;
goto v_reusejp_4520_;
}
else
{
lean_object* v_reuseFailAlloc_4541_; 
v_reuseFailAlloc_4541_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4541_, 0, v___x_4519_);
v___x_4521_ = v_reuseFailAlloc_4541_;
goto v_reusejp_4520_;
}
v_reusejp_4520_:
{
lean_object* v___x_4522_; lean_object* v___x_4523_; lean_object* v___x_4524_; lean_object* v___x_4525_; 
v___x_4522_ = lean_unsigned_to_nat(0u);
v___x_4523_ = ((lean_object*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__9___closed__1));
v___x_4524_ = l_Lean_Name_toString(v___x_4523_, v___y_4478_);
lean_inc_ref(v___x_4521_);
v___x_4525_ = l_Lean_Core_wrapAsyncAsSnapshot___redArg(v___y_4474_, v___x_4521_, v___x_4524_, v___y_4481_, v___y_4475_);
if (lean_obj_tag(v___x_4525_) == 0)
{
lean_object* v_a_4526_; lean_object* v_checked_4527_; lean_object* v___x_4528_; lean_object* v___x_4529_; lean_object* v___x_4530_; lean_object* v___x_4531_; lean_object* v___x_4532_; 
v_a_4526_ = lean_ctor_get(v___x_4525_, 0);
lean_inc(v_a_4526_);
lean_dec_ref_known(v___x_4525_, 1);
v_checked_4527_ = lean_ctor_get(v___y_4479_, 2);
lean_inc_ref(v_checked_4527_);
lean_dec_ref(v___y_4479_);
v___x_4528_ = lean_io_map_task(v_a_4526_, v_checked_4527_, v___x_4522_, v_hasTrace_4472_);
v___x_4529_ = lean_box(0);
v___x_4530_ = lean_box(2);
v___x_4531_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_4531_, 0, v___x_4529_);
lean_ctor_set(v___x_4531_, 1, v___x_4530_);
lean_ctor_set(v___x_4531_, 2, v___x_4521_);
lean_ctor_set(v___x_4531_, 3, v___x_4528_);
v___x_4532_ = l_Lean_Core_logSnapshotTask___redArg(v___x_4531_, v___y_4475_);
return v___x_4532_;
}
else
{
lean_object* v_a_4533_; lean_object* v___x_4535_; uint8_t v_isShared_4536_; uint8_t v_isSharedCheck_4540_; 
lean_dec_ref(v___x_4521_);
lean_dec_ref(v___y_4479_);
v_a_4533_ = lean_ctor_get(v___x_4525_, 0);
v_isSharedCheck_4540_ = !lean_is_exclusive(v___x_4525_);
if (v_isSharedCheck_4540_ == 0)
{
v___x_4535_ = v___x_4525_;
v_isShared_4536_ = v_isSharedCheck_4540_;
goto v_resetjp_4534_;
}
else
{
lean_inc(v_a_4533_);
lean_dec(v___x_4525_);
v___x_4535_ = lean_box(0);
v_isShared_4536_ = v_isSharedCheck_4540_;
goto v_resetjp_4534_;
}
v_resetjp_4534_:
{
lean_object* v___x_4538_; 
if (v_isShared_4536_ == 0)
{
v___x_4538_ = v___x_4535_;
goto v_reusejp_4537_;
}
else
{
lean_object* v_reuseFailAlloc_4539_; 
v_reuseFailAlloc_4539_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4539_, 0, v_a_4533_);
v___x_4538_ = v_reuseFailAlloc_4539_;
goto v_reusejp_4537_;
}
v_reusejp_4537_:
{
return v___x_4538_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_4544_; lean_object* v___x_4546_; uint8_t v_isShared_4547_; uint8_t v_isSharedCheck_4555_; 
lean_dec_ref(v___y_4484_);
lean_dec_ref(v___y_4480_);
lean_dec_ref(v___y_4479_);
lean_dec_ref(v___y_4476_);
lean_dec_ref(v___y_4474_);
lean_dec(v_decl_4438_);
v_a_4544_ = lean_ctor_get(v___x_4486_, 0);
v_isSharedCheck_4555_ = !lean_is_exclusive(v___x_4486_);
if (v_isSharedCheck_4555_ == 0)
{
v___x_4546_ = v___x_4486_;
v_isShared_4547_ = v_isSharedCheck_4555_;
goto v_resetjp_4545_;
}
else
{
lean_inc(v_a_4544_);
lean_dec(v___x_4486_);
v___x_4546_ = lean_box(0);
v_isShared_4547_ = v_isSharedCheck_4555_;
goto v_resetjp_4545_;
}
v_resetjp_4545_:
{
lean_object* v___x_4548_; lean_object* v___x_4549_; lean_object* v___x_4550_; lean_object* v___x_4551_; lean_object* v___x_4553_; 
v___x_4548_ = lean_io_error_to_string(v_a_4544_);
v___x_4549_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4549_, 0, v___x_4548_);
v___x_4550_ = l_Lean_MessageData_ofFormat(v___x_4549_);
v___x_4551_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4551_, 0, v___y_4477_);
lean_ctor_set(v___x_4551_, 1, v___x_4550_);
if (v_isShared_4547_ == 0)
{
lean_ctor_set(v___x_4546_, 0, v___x_4551_);
v___x_4553_ = v___x_4546_;
goto v_reusejp_4552_;
}
else
{
lean_object* v_reuseFailAlloc_4554_; 
v_reuseFailAlloc_4554_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4554_, 0, v___x_4551_);
v___x_4553_ = v_reuseFailAlloc_4554_;
goto v_reusejp_4552_;
}
v_reusejp_4552_:
{
return v___x_4553_;
}
}
}
}
v___jp_4556_:
{
lean_object* v_ref_4565_; uint8_t v___x_4566_; lean_object* v___x_4567_; 
v_ref_4565_ = lean_ctor_get(v___y_4562_, 2);
v___x_4566_ = 1;
lean_inc_ref(v___y_4563_);
v___x_4567_ = l_Lean_Environment_addConstAsync(v___y_4563_, v___y_4561_, v___y_4560_, v___y_4564_, v_hasTrace_4472_, v___x_4566_);
if (lean_obj_tag(v___x_4567_) == 0)
{
lean_object* v_a_4568_; lean_object* v_mainEnv_4569_; lean_object* v_asyncEnv_4570_; lean_object* v___f_4571_; lean_object* v___f_4572_; lean_object* v___x_4573_; 
v_a_4568_ = lean_ctor_get(v___x_4567_, 0);
lean_inc_n(v_a_4568_, 3);
lean_dec_ref_known(v___x_4567_, 1);
v_mainEnv_4569_ = lean_ctor_get(v_a_4568_, 0);
lean_inc_ref(v_mainEnv_4569_);
v_asyncEnv_4570_ = lean_ctor_get(v_a_4568_, 1);
lean_inc_ref_n(v_asyncEnv_4570_, 2);
lean_inc(v_ref_4565_);
lean_inc(v___y_4557_);
v___f_4571_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__0___boxed), 5, 3);
lean_closure_set(v___f_4571_, 0, v___y_4557_);
lean_closure_set(v___f_4571_, 1, v_a_4568_);
lean_closure_set(v___f_4571_, 2, v_ref_4565_);
lean_inc(v_decl_4438_);
v___f_4572_ = lean_alloc_closure((void*)(l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__2___boxed), 7, 3);
lean_closure_set(v___f_4572_, 0, v_a_4568_);
lean_closure_set(v___f_4572_, 1, v_asyncEnv_4570_);
lean_closure_set(v___f_4572_, 2, v_decl_4438_);
v___x_4573_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4573_, 0, v___y_4559_);
if (lean_obj_tag(v___y_4558_) == 0)
{
lean_inc_ref(v___x_4573_);
lean_inc(v_ref_4565_);
v___y_4474_ = v___f_4572_;
v___y_4475_ = v___y_4557_;
v___y_4476_ = v___f_4571_;
v___y_4477_ = v_ref_4565_;
v___y_4478_ = v___x_4566_;
v___y_4479_ = v___y_4563_;
v___y_4480_ = v_mainEnv_4569_;
v___y_4481_ = v___y_4562_;
v___y_4482_ = v___x_4573_;
v___y_4483_ = v_a_4568_;
v___y_4484_ = v_asyncEnv_4570_;
v___y_4485_ = v___x_4573_;
goto v___jp_4473_;
}
else
{
lean_inc(v_ref_4565_);
v___y_4474_ = v___f_4572_;
v___y_4475_ = v___y_4557_;
v___y_4476_ = v___f_4571_;
v___y_4477_ = v_ref_4565_;
v___y_4478_ = v___x_4566_;
v___y_4479_ = v___y_4563_;
v___y_4480_ = v_mainEnv_4569_;
v___y_4481_ = v___y_4562_;
v___y_4482_ = v___x_4573_;
v___y_4483_ = v_a_4568_;
v___y_4484_ = v_asyncEnv_4570_;
v___y_4485_ = v___y_4558_;
goto v___jp_4473_;
}
}
else
{
lean_object* v_a_4574_; lean_object* v___x_4576_; uint8_t v_isShared_4577_; uint8_t v_isSharedCheck_4585_; 
lean_dec_ref(v___y_4563_);
lean_dec_ref(v___y_4559_);
lean_dec(v___y_4558_);
lean_dec(v_decl_4438_);
v_a_4574_ = lean_ctor_get(v___x_4567_, 0);
v_isSharedCheck_4585_ = !lean_is_exclusive(v___x_4567_);
if (v_isSharedCheck_4585_ == 0)
{
v___x_4576_ = v___x_4567_;
v_isShared_4577_ = v_isSharedCheck_4585_;
goto v_resetjp_4575_;
}
else
{
lean_inc(v_a_4574_);
lean_dec(v___x_4567_);
v___x_4576_ = lean_box(0);
v_isShared_4577_ = v_isSharedCheck_4585_;
goto v_resetjp_4575_;
}
v_resetjp_4575_:
{
lean_object* v___x_4578_; lean_object* v___x_4579_; lean_object* v___x_4580_; lean_object* v___x_4581_; lean_object* v___x_4583_; 
v___x_4578_ = lean_io_error_to_string(v_a_4574_);
v___x_4579_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4579_, 0, v___x_4578_);
v___x_4580_ = l_Lean_MessageData_ofFormat(v___x_4579_);
lean_inc(v_ref_4565_);
v___x_4581_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4581_, 0, v_ref_4565_);
lean_ctor_set(v___x_4581_, 1, v___x_4580_);
if (v_isShared_4577_ == 0)
{
lean_ctor_set(v___x_4576_, 0, v___x_4581_);
v___x_4583_ = v___x_4576_;
goto v_reusejp_4582_;
}
else
{
lean_object* v_reuseFailAlloc_4584_; 
v_reuseFailAlloc_4584_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4584_, 0, v___x_4581_);
v___x_4583_ = v_reuseFailAlloc_4584_;
goto v_reusejp_4582_;
}
v_reusejp_4582_:
{
return v___x_4583_;
}
}
}
}
v___jp_4586_:
{
lean_object* v___x_4593_; 
v___x_4593_ = lean_st_ref_get(v___y_4592_);
if (lean_obj_tag(v_exportedInfo_x3f_4590_) == 0)
{
lean_object* v_env_4594_; lean_object* v___x_4595_; 
v_env_4594_ = lean_ctor_get(v___x_4593_, 0);
lean_inc_ref(v_env_4594_);
lean_dec(v___x_4593_);
v___x_4595_ = lean_box(0);
v___y_4557_ = v___y_4592_;
v___y_4558_ = v_exportedInfo_x3f_4590_;
v___y_4559_ = v___y_4588_;
v___y_4560_ = v___y_4587_;
v___y_4561_ = v___y_4589_;
v___y_4562_ = v___y_4591_;
v___y_4563_ = v_env_4594_;
v___y_4564_ = v___x_4595_;
goto v___jp_4556_;
}
else
{
lean_object* v_env_4596_; lean_object* v_val_4597_; uint8_t v___x_4598_; lean_object* v___x_4599_; lean_object* v___x_4600_; 
v_env_4596_ = lean_ctor_get(v___x_4593_, 0);
lean_inc_ref(v_env_4596_);
lean_dec(v___x_4593_);
v_val_4597_ = lean_ctor_get(v_exportedInfo_x3f_4590_, 0);
v___x_4598_ = l_Lean_ConstantKind_ofConstantInfo(v_val_4597_);
v___x_4599_ = lean_box(v___x_4598_);
v___x_4600_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4600_, 0, v___x_4599_);
v___y_4557_ = v___y_4592_;
v___y_4558_ = v_exportedInfo_x3f_4590_;
v___y_4559_ = v___y_4588_;
v___y_4560_ = v___y_4587_;
v___y_4561_ = v___y_4589_;
v___y_4562_ = v___y_4591_;
v___y_4563_ = v_env_4596_;
v___y_4564_ = v___x_4600_;
goto v___jp_4556_;
}
}
v___jp_4601_:
{
lean_object* v___x_4607_; 
lean_inc_ref(v___y_4603_);
v___x_4607_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4607_, 0, v___y_4603_);
v___y_4587_ = v___y_4602_;
v___y_4588_ = v___y_4603_;
v___y_4589_ = v___y_4604_;
v_exportedInfo_x3f_4590_ = v___x_4607_;
v___y_4591_ = v___y_4605_;
v___y_4592_ = v___y_4606_;
goto v___jp_4586_;
}
v___jp_4608_:
{
lean_object* v___x_4614_; 
lean_inc_ref(v___y_4610_);
v___x_4614_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4614_, 0, v___y_4610_);
v___y_4587_ = v___y_4609_;
v___y_4588_ = v___y_4610_;
v___y_4589_ = v___y_4611_;
v_exportedInfo_x3f_4590_ = v___x_4614_;
v___y_4591_ = v___y_4612_;
v___y_4592_ = v___y_4613_;
goto v___jp_4586_;
}
v___jp_4616_:
{
lean_object* v___x_4621_; uint8_t v___x_4622_; 
v___x_4621_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0, &l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___closed__0);
v___x_4622_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4619_, v_options_4618_, v___x_4621_);
if (v___x_4622_ == 0)
{
lean_object* v___x_4623_; 
v___x_4623_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_4438_, v___y_4617_, v___y_4620_);
return v___x_4623_;
}
else
{
lean_object* v___x_4624_; lean_object* v___x_4625_; 
v___x_4624_ = lean_obj_once(&l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4___closed__1, &l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4___closed__1_once, _init_l___private_Lean_AddDecl_0__Lean_addDeclCore___lam__4___closed__1);
v___x_4625_ = l_Lean_addTrace___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__0(v_cls_4615_, v___x_4624_, v___y_4617_, v___y_4620_);
if (lean_obj_tag(v___x_4625_) == 0)
{
lean_object* v___x_4626_; 
lean_dec_ref_known(v___x_4625_, 1);
v___x_4626_ = l___private_Lean_AddDecl_0__Lean_addDeclCore_doAdd(v_decl_4438_, v___y_4617_, v___y_4620_);
return v___x_4626_;
}
else
{
lean_dec(v_decl_4438_);
return v___x_4625_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_AddDecl_0__Lean_addDeclCore___boxed(lean_object* v_decl_5487_, lean_object* v_forceExpose_5488_, lean_object* v_a_5489_, lean_object* v_a_5490_, lean_object* v_a_5491_){
_start:
{
uint8_t v_forceExpose_boxed_5492_; lean_object* v_res_5493_; 
v_forceExpose_boxed_5492_ = lean_unbox(v_forceExpose_5488_);
v_res_5493_ = l___private_Lean_AddDecl_0__Lean_addDeclCore(v_decl_5487_, v_forceExpose_boxed_5492_, v_a_5489_, v_a_5490_);
lean_dec(v_a_5490_);
lean_dec_ref(v_a_5489_);
return v_res_5493_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3(lean_object* v_opt_5494_, lean_object* v___y_5495_, lean_object* v___y_5496_){
_start:
{
lean_object* v___x_5498_; 
v___x_5498_ = l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3___redArg(v_opt_5494_, v___y_5495_);
return v___x_5498_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3___boxed(lean_object* v_opt_5499_, lean_object* v___y_5500_, lean_object* v___y_5501_, lean_object* v___y_5502_){
_start:
{
lean_object* v_res_5503_; 
v_res_5503_ = l_Lean_Option_getM___at___00__private_Lean_AddDecl_0__Lean_addDeclCore_spec__3(v_opt_5499_, v___y_5500_, v___y_5501_);
lean_dec(v___y_5501_);
lean_dec_ref(v___y_5500_);
lean_dec_ref(v_opt_5499_);
return v_res_5503_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_addDecl_spec__0(lean_object* v_x_5504_, lean_object* v_x_5505_, lean_object* v___y_5506_, lean_object* v___y_5507_){
_start:
{
if (lean_obj_tag(v_x_5504_) == 0)
{
lean_object* v___x_5509_; lean_object* v___x_5510_; 
v___x_5509_ = l_List_reverse___redArg(v_x_5505_);
v___x_5510_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5510_, 0, v___x_5509_);
return v___x_5510_;
}
else
{
lean_object* v_head_5511_; lean_object* v_tail_5512_; lean_object* v___x_5514_; uint8_t v_isShared_5515_; uint8_t v_isSharedCheck_5530_; 
v_head_5511_ = lean_ctor_get(v_x_5504_, 0);
v_tail_5512_ = lean_ctor_get(v_x_5504_, 1);
v_isSharedCheck_5530_ = !lean_is_exclusive(v_x_5504_);
if (v_isSharedCheck_5530_ == 0)
{
v___x_5514_ = v_x_5504_;
v_isShared_5515_ = v_isSharedCheck_5530_;
goto v_resetjp_5513_;
}
else
{
lean_inc(v_tail_5512_);
lean_inc(v_head_5511_);
lean_dec(v_x_5504_);
v___x_5514_ = lean_box(0);
v_isShared_5515_ = v_isSharedCheck_5530_;
goto v_resetjp_5513_;
}
v_resetjp_5513_:
{
lean_object* v___x_5516_; 
v___x_5516_ = l_Lean_snapshotEnvLinterOptions(v_head_5511_, v___y_5506_, v___y_5507_);
if (lean_obj_tag(v___x_5516_) == 0)
{
lean_object* v_a_5517_; lean_object* v___x_5519_; 
v_a_5517_ = lean_ctor_get(v___x_5516_, 0);
lean_inc(v_a_5517_);
lean_dec_ref_known(v___x_5516_, 1);
if (v_isShared_5515_ == 0)
{
lean_ctor_set(v___x_5514_, 1, v_x_5505_);
lean_ctor_set(v___x_5514_, 0, v_a_5517_);
v___x_5519_ = v___x_5514_;
goto v_reusejp_5518_;
}
else
{
lean_object* v_reuseFailAlloc_5521_; 
v_reuseFailAlloc_5521_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5521_, 0, v_a_5517_);
lean_ctor_set(v_reuseFailAlloc_5521_, 1, v_x_5505_);
v___x_5519_ = v_reuseFailAlloc_5521_;
goto v_reusejp_5518_;
}
v_reusejp_5518_:
{
v_x_5504_ = v_tail_5512_;
v_x_5505_ = v___x_5519_;
goto _start;
}
}
else
{
lean_object* v_a_5522_; lean_object* v___x_5524_; uint8_t v_isShared_5525_; uint8_t v_isSharedCheck_5529_; 
lean_del_object(v___x_5514_);
lean_dec(v_tail_5512_);
lean_dec(v_x_5505_);
v_a_5522_ = lean_ctor_get(v___x_5516_, 0);
v_isSharedCheck_5529_ = !lean_is_exclusive(v___x_5516_);
if (v_isSharedCheck_5529_ == 0)
{
v___x_5524_ = v___x_5516_;
v_isShared_5525_ = v_isSharedCheck_5529_;
goto v_resetjp_5523_;
}
else
{
lean_inc(v_a_5522_);
lean_dec(v___x_5516_);
v___x_5524_ = lean_box(0);
v_isShared_5525_ = v_isSharedCheck_5529_;
goto v_resetjp_5523_;
}
v_resetjp_5523_:
{
lean_object* v___x_5527_; 
if (v_isShared_5525_ == 0)
{
v___x_5527_ = v___x_5524_;
goto v_reusejp_5526_;
}
else
{
lean_object* v_reuseFailAlloc_5528_; 
v_reuseFailAlloc_5528_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5528_, 0, v_a_5522_);
v___x_5527_ = v_reuseFailAlloc_5528_;
goto v_reusejp_5526_;
}
v_reusejp_5526_:
{
return v___x_5527_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_addDecl_spec__0___boxed(lean_object* v_x_5531_, lean_object* v_x_5532_, lean_object* v___y_5533_, lean_object* v___y_5534_, lean_object* v___y_5535_){
_start:
{
lean_object* v_res_5536_; 
v_res_5536_ = l_List_mapM_loop___at___00Lean_addDecl_spec__0(v_x_5531_, v_x_5532_, v___y_5533_, v___y_5534_);
lean_dec(v___y_5534_);
lean_dec_ref(v___y_5533_);
return v_res_5536_;
}
}
LEAN_EXPORT lean_object* l_Lean_addDecl(lean_object* v_decl_5537_, uint8_t v_forceExpose_5538_, lean_object* v_a_5539_, lean_object* v_a_5540_){
_start:
{
lean_object* v___x_5542_; 
lean_inc(v_decl_5537_);
v___x_5542_ = l___private_Lean_AddDecl_0__Lean_addDeclCore(v_decl_5537_, v_forceExpose_5538_, v_a_5539_, v_a_5540_);
if (lean_obj_tag(v___x_5542_) == 0)
{
lean_object* v___x_5543_; lean_object* v___x_5544_; lean_object* v___x_5545_; lean_object* v___x_5546_; 
lean_dec_ref_known(v___x_5542_, 1);
v___x_5543_ = l_Lean_Declaration_getTopLevelNames(v_decl_5537_);
v___x_5544_ = lean_box(0);
v___x_5545_ = lean_box(0);
v___x_5546_ = l_List_mapM_loop___at___00Lean_addDecl_spec__0(v___x_5543_, v___x_5544_, v_a_5539_, v_a_5540_);
if (lean_obj_tag(v___x_5546_) == 0)
{
lean_object* v___x_5548_; uint8_t v_isShared_5549_; uint8_t v_isSharedCheck_5553_; 
v_isSharedCheck_5553_ = !lean_is_exclusive(v___x_5546_);
if (v_isSharedCheck_5553_ == 0)
{
lean_object* v_unused_5554_; 
v_unused_5554_ = lean_ctor_get(v___x_5546_, 0);
lean_dec(v_unused_5554_);
v___x_5548_ = v___x_5546_;
v_isShared_5549_ = v_isSharedCheck_5553_;
goto v_resetjp_5547_;
}
else
{
lean_dec(v___x_5546_);
v___x_5548_ = lean_box(0);
v_isShared_5549_ = v_isSharedCheck_5553_;
goto v_resetjp_5547_;
}
v_resetjp_5547_:
{
lean_object* v___x_5551_; 
if (v_isShared_5549_ == 0)
{
lean_ctor_set(v___x_5548_, 0, v___x_5545_);
v___x_5551_ = v___x_5548_;
goto v_reusejp_5550_;
}
else
{
lean_object* v_reuseFailAlloc_5552_; 
v_reuseFailAlloc_5552_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5552_, 0, v___x_5545_);
v___x_5551_ = v_reuseFailAlloc_5552_;
goto v_reusejp_5550_;
}
v_reusejp_5550_:
{
return v___x_5551_;
}
}
}
else
{
lean_object* v_a_5555_; lean_object* v___x_5557_; uint8_t v_isShared_5558_; uint8_t v_isSharedCheck_5562_; 
v_a_5555_ = lean_ctor_get(v___x_5546_, 0);
v_isSharedCheck_5562_ = !lean_is_exclusive(v___x_5546_);
if (v_isSharedCheck_5562_ == 0)
{
v___x_5557_ = v___x_5546_;
v_isShared_5558_ = v_isSharedCheck_5562_;
goto v_resetjp_5556_;
}
else
{
lean_inc(v_a_5555_);
lean_dec(v___x_5546_);
v___x_5557_ = lean_box(0);
v_isShared_5558_ = v_isSharedCheck_5562_;
goto v_resetjp_5556_;
}
v_resetjp_5556_:
{
lean_object* v___x_5560_; 
if (v_isShared_5558_ == 0)
{
v___x_5560_ = v___x_5557_;
goto v_reusejp_5559_;
}
else
{
lean_object* v_reuseFailAlloc_5561_; 
v_reuseFailAlloc_5561_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5561_, 0, v_a_5555_);
v___x_5560_ = v_reuseFailAlloc_5561_;
goto v_reusejp_5559_;
}
v_reusejp_5559_:
{
return v___x_5560_;
}
}
}
}
else
{
lean_dec(v_decl_5537_);
return v___x_5542_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_addDecl___boxed(lean_object* v_decl_5563_, lean_object* v_forceExpose_5564_, lean_object* v_a_5565_, lean_object* v_a_5566_, lean_object* v_a_5567_){
_start:
{
uint8_t v_forceExpose_boxed_5568_; lean_object* v_res_5569_; 
v_forceExpose_boxed_5568_ = lean_unbox(v_forceExpose_5564_);
v_res_5569_ = l_Lean_addDecl(v_decl_5563_, v_forceExpose_boxed_5568_, v_a_5565_, v_a_5566_);
lean_dec(v_a_5566_);
lean_dec_ref(v_a_5565_);
return v_res_5569_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_addAndCompile_spec__0___redArg(lean_object* v_as_x27_5570_, lean_object* v_b_5571_, lean_object* v___y_5572_){
_start:
{
if (lean_obj_tag(v_as_x27_5570_) == 0)
{
lean_object* v___x_5574_; 
v___x_5574_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5574_, 0, v_b_5571_);
return v___x_5574_;
}
else
{
lean_object* v_head_5575_; lean_object* v_tail_5576_; lean_object* v___x_5577_; lean_object* v___x_5578_; lean_object* v_env_5579_; lean_object* v_nextMacroScope_5580_; lean_object* v_ngen_5581_; lean_object* v_auxDeclNGen_5582_; lean_object* v_traceState_5583_; lean_object* v_recordedDeps_5584_; lean_object* v_messages_5585_; lean_object* v_infoState_5586_; lean_object* v_snapshotTasks_5587_; lean_object* v___x_5589_; uint8_t v_isShared_5590_; uint8_t v_isSharedCheck_5598_; 
v_head_5575_ = lean_ctor_get(v_as_x27_5570_, 0);
v_tail_5576_ = lean_ctor_get(v_as_x27_5570_, 1);
v___x_5577_ = lean_box(0);
v___x_5578_ = lean_st_ref_take(v___y_5572_);
v_env_5579_ = lean_ctor_get(v___x_5578_, 0);
v_nextMacroScope_5580_ = lean_ctor_get(v___x_5578_, 1);
v_ngen_5581_ = lean_ctor_get(v___x_5578_, 2);
v_auxDeclNGen_5582_ = lean_ctor_get(v___x_5578_, 3);
v_traceState_5583_ = lean_ctor_get(v___x_5578_, 4);
v_recordedDeps_5584_ = lean_ctor_get(v___x_5578_, 6);
v_messages_5585_ = lean_ctor_get(v___x_5578_, 7);
v_infoState_5586_ = lean_ctor_get(v___x_5578_, 8);
v_snapshotTasks_5587_ = lean_ctor_get(v___x_5578_, 9);
v_isSharedCheck_5598_ = !lean_is_exclusive(v___x_5578_);
if (v_isSharedCheck_5598_ == 0)
{
lean_object* v_unused_5599_; 
v_unused_5599_ = lean_ctor_get(v___x_5578_, 5);
lean_dec(v_unused_5599_);
v___x_5589_ = v___x_5578_;
v_isShared_5590_ = v_isSharedCheck_5598_;
goto v_resetjp_5588_;
}
else
{
lean_inc(v_snapshotTasks_5587_);
lean_inc(v_infoState_5586_);
lean_inc(v_messages_5585_);
lean_inc(v_recordedDeps_5584_);
lean_inc(v_traceState_5583_);
lean_inc(v_auxDeclNGen_5582_);
lean_inc(v_ngen_5581_);
lean_inc(v_nextMacroScope_5580_);
lean_inc(v_env_5579_);
lean_dec(v___x_5578_);
v___x_5589_ = lean_box(0);
v_isShared_5590_ = v_isSharedCheck_5598_;
goto v_resetjp_5588_;
}
v_resetjp_5588_:
{
lean_object* v___x_5591_; lean_object* v___x_5592_; lean_object* v___x_5594_; 
lean_inc(v_head_5575_);
v___x_5591_ = l_Lean_markMeta(v_env_5579_, v_head_5575_);
v___x_5592_ = lean_obj_once(&l_Lean_snapshotEnvLinterOptions___closed__2, &l_Lean_snapshotEnvLinterOptions___closed__2_once, _init_l_Lean_snapshotEnvLinterOptions___closed__2);
if (v_isShared_5590_ == 0)
{
lean_ctor_set(v___x_5589_, 5, v___x_5592_);
lean_ctor_set(v___x_5589_, 0, v___x_5591_);
v___x_5594_ = v___x_5589_;
goto v_reusejp_5593_;
}
else
{
lean_object* v_reuseFailAlloc_5597_; 
v_reuseFailAlloc_5597_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_5597_, 0, v___x_5591_);
lean_ctor_set(v_reuseFailAlloc_5597_, 1, v_nextMacroScope_5580_);
lean_ctor_set(v_reuseFailAlloc_5597_, 2, v_ngen_5581_);
lean_ctor_set(v_reuseFailAlloc_5597_, 3, v_auxDeclNGen_5582_);
lean_ctor_set(v_reuseFailAlloc_5597_, 4, v_traceState_5583_);
lean_ctor_set(v_reuseFailAlloc_5597_, 5, v___x_5592_);
lean_ctor_set(v_reuseFailAlloc_5597_, 6, v_recordedDeps_5584_);
lean_ctor_set(v_reuseFailAlloc_5597_, 7, v_messages_5585_);
lean_ctor_set(v_reuseFailAlloc_5597_, 8, v_infoState_5586_);
lean_ctor_set(v_reuseFailAlloc_5597_, 9, v_snapshotTasks_5587_);
v___x_5594_ = v_reuseFailAlloc_5597_;
goto v_reusejp_5593_;
}
v_reusejp_5593_:
{
lean_object* v___x_5595_; 
v___x_5595_ = lean_st_ref_put(v___y_5572_, v___x_5594_);
v_as_x27_5570_ = v_tail_5576_;
v_b_5571_ = v___x_5577_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_addAndCompile_spec__0___redArg___boxed(lean_object* v_as_x27_5600_, lean_object* v_b_5601_, lean_object* v___y_5602_, lean_object* v___y_5603_){
_start:
{
lean_object* v_res_5604_; 
v_res_5604_ = l_List_forIn_x27_loop___at___00Lean_addAndCompile_spec__0___redArg(v_as_x27_5600_, v_b_5601_, v___y_5602_);
lean_dec(v___y_5602_);
lean_dec(v_as_x27_5600_);
return v_res_5604_;
}
}
LEAN_EXPORT lean_object* l_Lean_addAndCompile(lean_object* v_decl_5605_, uint8_t v_logCompileErrors_5606_, uint8_t v_markMeta_5607_, lean_object* v_a_5608_, lean_object* v_a_5609_){
_start:
{
uint8_t v___x_5611_; lean_object* v___x_5612_; 
v___x_5611_ = 0;
lean_inc(v_decl_5605_);
v___x_5612_ = l_Lean_addDecl(v_decl_5605_, v___x_5611_, v_a_5608_, v_a_5609_);
if (lean_obj_tag(v___x_5612_) == 0)
{
lean_dec_ref_known(v___x_5612_, 1);
if (v_markMeta_5607_ == 0)
{
lean_object* v___x_5613_; 
v___x_5613_ = l_Lean_compileDecl(v_decl_5605_, v_logCompileErrors_5606_, v_a_5608_, v_a_5609_);
return v___x_5613_;
}
else
{
lean_object* v___x_5614_; lean_object* v___x_5615_; lean_object* v___x_5616_; lean_object* v___x_5617_; 
lean_inc(v_decl_5605_);
v___x_5614_ = l_Lean_Declaration_getNames(v_decl_5605_);
v___x_5615_ = lean_box(0);
v___x_5616_ = l_List_forIn_x27_loop___at___00Lean_addAndCompile_spec__0___redArg(v___x_5614_, v___x_5615_, v_a_5609_);
lean_dec(v___x_5614_);
lean_dec_ref(v___x_5616_);
v___x_5617_ = l_Lean_compileDecl(v_decl_5605_, v_logCompileErrors_5606_, v_a_5608_, v_a_5609_);
return v___x_5617_;
}
}
else
{
lean_dec(v_decl_5605_);
return v___x_5612_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_addAndCompile___boxed(lean_object* v_decl_5618_, lean_object* v_logCompileErrors_5619_, lean_object* v_markMeta_5620_, lean_object* v_a_5621_, lean_object* v_a_5622_, lean_object* v_a_5623_){
_start:
{
uint8_t v_logCompileErrors_boxed_5624_; uint8_t v_markMeta_boxed_5625_; lean_object* v_res_5626_; 
v_logCompileErrors_boxed_5624_ = lean_unbox(v_logCompileErrors_5619_);
v_markMeta_boxed_5625_ = lean_unbox(v_markMeta_5620_);
v_res_5626_ = l_Lean_addAndCompile(v_decl_5618_, v_logCompileErrors_boxed_5624_, v_markMeta_boxed_5625_, v_a_5621_, v_a_5622_);
lean_dec(v_a_5622_);
lean_dec_ref(v_a_5621_);
return v_res_5626_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_addAndCompile_spec__0(lean_object* v_as_5627_, lean_object* v_as_x27_5628_, lean_object* v_b_5629_, lean_object* v_a_5630_, lean_object* v___y_5631_, lean_object* v___y_5632_){
_start:
{
lean_object* v___x_5634_; 
v___x_5634_ = l_List_forIn_x27_loop___at___00Lean_addAndCompile_spec__0___redArg(v_as_x27_5628_, v_b_5629_, v___y_5632_);
return v___x_5634_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_addAndCompile_spec__0___boxed(lean_object* v_as_5635_, lean_object* v_as_x27_5636_, lean_object* v_b_5637_, lean_object* v_a_5638_, lean_object* v___y_5639_, lean_object* v___y_5640_, lean_object* v___y_5641_){
_start:
{
lean_object* v_res_5642_; 
v_res_5642_ = l_List_forIn_x27_loop___at___00Lean_addAndCompile_spec__0(v_as_5635_, v_as_x27_5636_, v_b_5637_, v_a_5638_, v___y_5639_, v___y_5640_);
lean_dec(v___y_5640_);
lean_dec_ref(v___y_5639_);
lean_dec(v_as_x27_5636_);
lean_dec(v_as_5635_);
return v_res_5642_;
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
