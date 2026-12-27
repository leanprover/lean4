// Lean compiler output
// Module: Lean.Compiler.IR.CompilerM
// Imports: public import Lean.Compiler.IR.Format public import Lean.Compiler.ExportAttr public import Lean.Compiler.LCNF.PublicDeclsExt import Lean.Compiler.InitAttr import all Lean.Compiler.ModPkgExt import Init.Data.Format.Macro import Lean.Compiler.LCNF.Basic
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
lean_object* l_Lean_PersistentHashMap_instInhabited___redArg();
lean_object* lean_thunk_pure(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_IR_Decl_name(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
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
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_SimplePersistentEnvExtension_replayOfFilter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_getExportNameFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_isDeclMeta(lean_object*, lean_object*);
uint8_t l_Lean_Compiler_LCNF_isDeclPublic(lean_object*, lean_object*);
uint8_t l_Lean_Compiler_LCNF_isBoxedName(lean_object*);
lean_object* l_Lean_Name_getPrefix(lean_object*);
uint8_t l_Lean_isExtern(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fswap(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Name_quickLt(lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_mk(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_registerSimplePersistentEnvExtension___redArg(lean_object*);
lean_object* l_Lean_instInhabitedPersistentEnvExtensionState___redArg(lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_thunk_get_own(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(lean_object*, lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
lean_object* lean_string_length(lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_Lean_IR_formatDecl(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
size_t lean_array_size(lean_object*);
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_PersistentEnvExtension_getModuleEntries___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_PersistentEnvExtension_getModuleIREntries___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_regularInitAttr;
lean_object* l_Lean_getInitFnNameForCore_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_Lean_getSymbolStem(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_SimplePersistentEnvExtension_getEntries___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_exportAttr;
lean_object* l_Lean_ParametricAttribute_getParam_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Environment_mainModule(lean_object*);
lean_object* l_Lean_Environment_getModuleIdx_x3f(lean_object*, lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_id___boxed(lean_object*, lean_object*);
lean_object* l_Array_binSearchAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Std_Format_defWidth;
lean_object* l_Std_Format_pretty(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_builtinInitAttr;
lean_object* l_Lean_Compiler_LCNF_mkBoxedName(lean_object*);
extern lean_object* l___private_Lean_Compiler_ModPkgExt_0__Lean_modPkgExt;
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_LogEntry_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_LogEntry_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_LogEntry_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_LogEntry_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_LogEntry_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_LogEntry_step_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_LogEntry_step_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_LogEntry_message_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_LogEntry_message_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_IR_LogEntry_fmt_spec__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_LogEntry_fmt_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_LogEntry_fmt_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_IR_LogEntry_fmt___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* l_Lean_IR_LogEntry_fmt___closed__0 = (const lean_object*)&l_Lean_IR_LogEntry_fmt___closed__0_value;
static const lean_string_object l_Lean_IR_LogEntry_fmt___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l_Lean_IR_LogEntry_fmt___closed__1 = (const lean_object*)&l_Lean_IR_LogEntry_fmt___closed__1_value;
static lean_once_cell_t l_Lean_IR_LogEntry_fmt___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IR_LogEntry_fmt___closed__2;
static lean_once_cell_t l_Lean_IR_LogEntry_fmt___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IR_LogEntry_fmt___closed__3;
static const lean_ctor_object l_Lean_IR_LogEntry_fmt___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_IR_LogEntry_fmt___closed__0_value)}};
static const lean_object* l_Lean_IR_LogEntry_fmt___closed__4 = (const lean_object*)&l_Lean_IR_LogEntry_fmt___closed__4_value;
static const lean_ctor_object l_Lean_IR_LogEntry_fmt___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_IR_LogEntry_fmt___closed__1_value)}};
static const lean_object* l_Lean_IR_LogEntry_fmt___closed__5 = (const lean_object*)&l_Lean_IR_LogEntry_fmt___closed__5_value;
LEAN_EXPORT lean_object* l_Lean_IR_LogEntry_fmt(lean_object*);
static const lean_closure_object l_Lean_IR_LogEntry_instToFormat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_IR_LogEntry_fmt, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_IR_LogEntry_instToFormat___closed__0 = (const lean_object*)&l_Lean_IR_LogEntry_instToFormat___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_IR_LogEntry_instToFormat = (const lean_object*)&l_Lean_IR_LogEntry_instToFormat___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Log_format_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Log_format_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Log_format(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Log_format___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Log_toString(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Log_toString___boxed(lean_object*);
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__0;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__1;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__2;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__3;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__4;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__5;
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00Lean_IR_log_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_IR_log_spec__0___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_IR_log_spec__0___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00Lean_IR_log_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_IR_log_spec__0___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00Lean_IR_log_spec__0___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_IR_log_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_IR_log_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_IR_log___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Compiler"};
static const lean_object* l_Lean_IR_log___closed__0 = (const lean_object*)&l_Lean_IR_log___closed__0_value;
static const lean_string_object l_Lean_IR_log___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "IR"};
static const lean_object* l_Lean_IR_log___closed__1 = (const lean_object*)&l_Lean_IR_log___closed__1_value;
static const lean_ctor_object l_Lean_IR_log___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_IR_log___closed__0_value),LEAN_SCALAR_PTR_LITERAL(253, 55, 142, 128, 91, 63, 88, 28)}};
static const lean_ctor_object l_Lean_IR_log___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_IR_log___closed__2_value_aux_0),((lean_object*)&l_Lean_IR_log___closed__1_value),LEAN_SCALAR_PTR_LITERAL(158, 183, 71, 31, 86, 224, 207, 192)}};
static const lean_object* l_Lean_IR_log___closed__2 = (const lean_object*)&l_Lean_IR_log___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_IR_log(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_log___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_IR_tracePrefixOptionName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_IR_tracePrefixOptionName___closed__0 = (const lean_object*)&l_Lean_IR_tracePrefixOptionName___closed__0_value;
static const lean_string_object l_Lean_IR_tracePrefixOptionName___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "compiler"};
static const lean_object* l_Lean_IR_tracePrefixOptionName___closed__1 = (const lean_object*)&l_Lean_IR_tracePrefixOptionName___closed__1_value;
static const lean_string_object l_Lean_IR_tracePrefixOptionName___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "ir"};
static const lean_object* l_Lean_IR_tracePrefixOptionName___closed__2 = (const lean_object*)&l_Lean_IR_tracePrefixOptionName___closed__2_value;
static const lean_ctor_object l_Lean_IR_tracePrefixOptionName___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_IR_tracePrefixOptionName___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_ctor_object l_Lean_IR_tracePrefixOptionName___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_IR_tracePrefixOptionName___closed__3_value_aux_0),((lean_object*)&l_Lean_IR_tracePrefixOptionName___closed__1_value),LEAN_SCALAR_PTR_LITERAL(34, 121, 176, 5, 201, 231, 94, 72)}};
static const lean_ctor_object l_Lean_IR_tracePrefixOptionName___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_IR_tracePrefixOptionName___closed__3_value_aux_1),((lean_object*)&l_Lean_IR_tracePrefixOptionName___closed__2_value),LEAN_SCALAR_PTR_LITERAL(48, 180, 88, 7, 84, 16, 192, 27)}};
static const lean_object* l_Lean_IR_tracePrefixOptionName___closed__3 = (const lean_object*)&l_Lean_IR_tracePrefixOptionName___closed__3_value;
LEAN_EXPORT const lean_object* l_Lean_IR_tracePrefixOptionName = (const lean_object*)&l_Lean_IR_tracePrefixOptionName___closed__3_value;
LEAN_EXPORT uint8_t l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_isLogEnabledFor(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_isLogEnabledFor___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_logDeclsAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_logDeclsAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_logDecls(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_logDecls___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_logMessageIfAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_logMessageIfAux___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_logMessageIfAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_logMessageIfAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_logMessageIf___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_logMessageIf___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_logMessageIf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_logMessageIf___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_logMessage___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_logMessage___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_logMessage(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_logMessage___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_declLt(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_declLt___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_sortDecls___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_declLt___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_sortDecls___closed__0 = (const lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_sortDecls___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_sortDecls(lean_object*);
static const lean_array_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findAtSorted_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findAtSorted_x3f___closed__0 = (const lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findAtSorted_x3f___closed__0_value;
static const lean_closure_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findAtSorted_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_id___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findAtSorted_x3f___closed__1 = (const lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findAtSorted_x3f___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findAtSorted_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findAtSorted_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0_spec__0___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "all"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0_spec__0___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0_spec__0___closed__1_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0_spec__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(135, 186, 94, 176, 136, 38, 52, 11)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0_spec__0___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0_spec__0___closed__2_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0___closed__0 = (const lean_object*)&l_Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0___closed__0_value;
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__0_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__0_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__1_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__5_spec__6___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__5_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__5___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__2_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__2_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2____boxed(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3___closed__0_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3___closed__0_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7_spec__9_spec__10___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7_spec__9___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7_spec__10___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__4_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__0_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__0_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2____boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__0_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__0_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__1_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__1_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__1_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__1_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__2_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__2_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2____boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__2_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__2_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__3_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2____boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__3_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__3_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__4_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__4_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__4_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__4_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__5_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__5_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__5_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__6_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "declMapExt"};
static const lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__6_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__6_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__7_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__5_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__7_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__7_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value_aux_0),((lean_object*)&l_Lean_IR_log___closed__1_value),LEAN_SCALAR_PTR_LITERAL(225, 220, 115, 150, 240, 139, 111, 12)}};
static const lean_ctor_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__7_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__7_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value_aux_1),((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__6_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(176, 236, 150, 45, 29, 146, 124, 106)}};
static const lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__7_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__7_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__8_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__0_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value)}};
static const lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__8_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__8_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__9_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*4, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_SimplePersistentEnvExtension_replayOfFilter___boxed, .m_arity = 7, .m_num_fixed = 4, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__2_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__4_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value)} };
static const lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__9_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__9_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__10_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__9_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value)}};
static const lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__10_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__10_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__11_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*7 + 8, .m_other = 7, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__7_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__4_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__3_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__1_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__8_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__10_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__11_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__11_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__5(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__5_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__5_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7_spec__9(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7_spec__10(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7_spec__9_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_declMapExt;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__0_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__1_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__1_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__2_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3___closed__0_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3___closed__0_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3___closed__0_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3___closed__1_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3___closed__0_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3___closed__0_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3___closed__0_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value)}};
static const lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3___closed__1_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3___closed__1_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__4_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__4_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2____boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__0_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__0_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__0_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__0_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__1_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__1_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2____boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__1_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__1_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__2_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__2_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__2_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__2_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__3_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2____boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__3_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__3_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__4_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__4_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2____boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__4_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__4_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__5_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "sorryDepExt"};
static const lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__5_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__5_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__6_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__5_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__6_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__6_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value_aux_0),((lean_object*)&l_Lean_IR_log___closed__1_value),LEAN_SCALAR_PTR_LITERAL(225, 220, 115, 150, 240, 139, 111, 12)}};
static const lean_ctor_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__6_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__6_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value_aux_1),((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__5_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(66, 157, 135, 25, 110, 99, 180, 249)}};
static const lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__6_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__6_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__7_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__3_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value)}};
static const lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__7_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__7_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__8_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*4, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_SimplePersistentEnvExtension_replayOfFilter___boxed, .m_arity = 7, .m_num_fixed = 4, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__4_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__0_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value)} };
static const lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__8_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__8_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__9_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__8_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value)}};
static const lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__9_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__9_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__10_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*7 + 8, .m_other = 7, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__6_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__0_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__1_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__2_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__7_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__9_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__10_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__10_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_sorryDepExt;
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_IR_findRecordedSorryDep_x3f_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_IR_findRecordedSorryDep_x3f_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_IR_findRecordedSorryDep_x3f_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_IR_findRecordedSorryDep_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_findRecordedSorryDep_x3f___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_findRecordedSorryDep_x3f___lam__0___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_IR_findRecordedSorryDep_x3f___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IR_findRecordedSorryDep_x3f___closed__0;
static lean_once_cell_t l_Lean_IR_findRecordedSorryDep_x3f___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IR_findRecordedSorryDep_x3f___closed__1;
static lean_once_cell_t l_Lean_IR_findRecordedSorryDep_x3f___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IR_findRecordedSorryDep_x3f___closed__2;
LEAN_EXPORT lean_object* l_Lean_IR_findRecordedSorryDep_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_findRecordedSorryDep_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_IR_findRecordedSorryDep_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_IR_findRecordedSorryDep_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries_unsafe__1(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries_unsafe__4(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries_unsafe__4___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries_unsafe__7(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries_unsafe__7___boxed(lean_object*);
static lean_once_cell_t l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0;
static const lean_ctor_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__1 = (const lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__1_value;
static lean_once_cell_t l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__2;
static lean_once_cell_t l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__3;
LEAN_EXPORT lean_object* lean_ir_export_entries(lean_object*);
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_IR_findEnvDecl_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_IR_findEnvDecl_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0___redArg___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_IR_findEnvDecl___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IR_findEnvDecl___closed__0;
static lean_once_cell_t l_Lean_IR_findEnvDecl___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IR_findEnvDecl___closed__1;
static lean_once_cell_t l_Lean_IR_findEnvDecl___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IR_findEnvDecl___closed__2;
LEAN_EXPORT lean_object* l_Lean_IR_findEnvDecl(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_findEnvDecl___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_IR_findEnvDecl_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_IR_findEnvDecl_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_decodeModIdx(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_decodeModIdx___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findInterpDeclAt(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findInterpDeclAt___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_ir_find_env_decl(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findInterpDecl___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_ir_find_env_decl_in(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findInterpDeclIn___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_ir_find_env_decl_boxed_at(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findInterpDeclBoxedAt___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_ir_get_symbol_stem_at(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getInterpSymbolStemAt___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_ir_get_module_name_at(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getModuleNameAt___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_ir_get_regular_init_fn_name_at(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getInterpRegularInitFnNameAt___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_ir_get_init_fn_name_at(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getInterpInitFnNameAt___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_ir_get_export_name_at(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getInterpExportNameAt___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_ir_get_sorry_dep_at(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getInterpSorryDepAt___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lean_has_compile_error(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_hasCompileError___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_findDecl___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_findDecl___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_findDecl(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_findDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_containsDecl___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_containsDecl___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_containsDecl(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_containsDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_IR_getDecl_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_IR_getDecl_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_IR_getDecl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "unknown declaration `"};
static const lean_object* l_Lean_IR_getDecl___closed__0 = (const lean_object*)&l_Lean_IR_getDecl___closed__0_value;
static const lean_string_object l_Lean_IR_getDecl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_IR_getDecl___closed__1 = (const lean_object*)&l_Lean_IR_getDecl___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_IR_getDecl(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_getDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_IR_getDecl_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_IR_getDecl_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_findLocalDecl___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_findLocalDecl___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_findLocalDecl(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_findLocalDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_getDecls(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_getDecls___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_addDecl___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_addDecl___redArg___lam__1(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_IR_addDecl___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IR_addDecl___redArg___closed__0;
static lean_once_cell_t l_Lean_IR_addDecl___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IR_addDecl___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_IR_addDecl___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_addDecl___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_addDecl(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_addDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_addDecls_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_addDecls_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_addDecls(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_addDecls___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_addDecls_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_addDecls_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_IR_findEnvDecl_x27_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_IR_findEnvDecl_x27_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_IR_findEnvDecl_x27_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_IR_findEnvDecl_x27_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_IR_findEnvDecl_x27_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_findEnvDecl_x27(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_findEnvDecl_x27___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_findDecl_x27___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_findDecl_x27___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_findDecl_x27(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_findDecl_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_IR_containsDecl_x27_spec__0(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_IR_containsDecl_x27_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_containsDecl_x27___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_containsDecl_x27___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_containsDecl_x27(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_containsDecl_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_getDecl_x27(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_getDecl_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_decl_get_sorry_dep(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_getSorryDep___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getIRExtraConstNames_spec__1(uint8_t, lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getIRExtraConstNames_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getIRExtraConstNames_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getIRExtraConstNames_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getIRExtraConstNames___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getIRExtraConstNames___closed__0 = (const lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getIRExtraConstNames___closed__0_value;
LEAN_EXPORT lean_object* lean_get_ir_extra_const_names(lean_object*, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getIRExtraConstNames___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_LogEntry_ctorIdx___impl(lean_object* v_x_1_){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_obj_tag_nat(v_x_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LogEntry_ctorIdx___impl___boxed(lean_object* v_x_3_){
_start:
{
lean_object* v_res_4_; 
v_res_4_ = l_Lean_IR_LogEntry_ctorIdx___impl(v_x_3_);
lean_dec_ref(v_x_3_);
return v_res_4_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LogEntry_ctorElim___redArg(lean_object* v_t_5_, lean_object* v_k_6_){
_start:
{
if (lean_ptr_tag(v_t_5_) == 0)
{
lean_object* v_cls_7_; lean_object* v_decls_8_; lean_object* v___x_9_; 
v_cls_7_ = lean_ctor_get(v_t_5_, 0);
lean_inc(v_cls_7_);
v_decls_8_ = lean_ctor_get(v_t_5_, 1);
lean_inc_ref(v_decls_8_);
lean_dec_ref_known(v_t_5_, 2);
v___x_9_ = lean_apply_2(v_k_6_, v_cls_7_, v_decls_8_);
return v___x_9_;
}
else
{
lean_object* v_msg_10_; lean_object* v___x_11_; 
v_msg_10_ = lean_ctor_get(v_t_5_, 0);
lean_inc(v_msg_10_);
lean_dec_ref_known(v_t_5_, 1);
v___x_11_ = lean_apply_1(v_k_6_, v_msg_10_);
return v___x_11_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LogEntry_ctorElim(lean_object* v_motive_12_, lean_object* v_ctorIdx_13_, lean_object* v_t_14_, lean_object* v_h_15_, lean_object* v_k_16_){
_start:
{
lean_object* v___x_17_; 
v___x_17_ = l_Lean_IR_LogEntry_ctorElim___redArg(v_t_14_, v_k_16_);
return v___x_17_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LogEntry_ctorElim___boxed(lean_object* v_motive_18_, lean_object* v_ctorIdx_19_, lean_object* v_t_20_, lean_object* v_h_21_, lean_object* v_k_22_){
_start:
{
lean_object* v_res_23_; 
v_res_23_ = l_Lean_IR_LogEntry_ctorElim(v_motive_18_, v_ctorIdx_19_, v_t_20_, v_h_21_, v_k_22_);
lean_dec(v_ctorIdx_19_);
return v_res_23_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LogEntry_step_elim___redArg(lean_object* v_t_24_, lean_object* v_step_25_){
_start:
{
lean_object* v___x_26_; 
v___x_26_ = l_Lean_IR_LogEntry_ctorElim___redArg(v_t_24_, v_step_25_);
return v___x_26_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LogEntry_step_elim(lean_object* v_motive_27_, lean_object* v_t_28_, lean_object* v_h_29_, lean_object* v_step_30_){
_start:
{
lean_object* v___x_31_; 
v___x_31_ = l_Lean_IR_LogEntry_ctorElim___redArg(v_t_28_, v_step_30_);
return v___x_31_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LogEntry_message_elim___redArg(lean_object* v_t_32_, lean_object* v_message_33_){
_start:
{
lean_object* v___x_34_; 
v___x_34_ = l_Lean_IR_LogEntry_ctorElim___redArg(v_t_32_, v_message_33_);
return v___x_34_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LogEntry_message_elim(lean_object* v_motive_35_, lean_object* v_t_36_, lean_object* v_h_37_, lean_object* v_message_38_){
_start:
{
lean_object* v___x_39_; 
v___x_39_ = l_Lean_IR_LogEntry_ctorElim___redArg(v_t_36_, v_message_38_);
return v___x_39_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_IR_LogEntry_fmt_spec__0(lean_object* v_a_40_){
_start:
{
lean_object* v___x_41_; 
v___x_41_ = lean_nat_to_int(v_a_40_);
return v___x_41_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_LogEntry_fmt_spec__1(lean_object* v_as_42_, size_t v_i_43_, size_t v_stop_44_, lean_object* v_b_45_){
_start:
{
uint8_t v___x_46_; 
v___x_46_ = lean_usize_dec_eq(v_i_43_, v_stop_44_);
if (v___x_46_ == 0)
{
lean_object* v___x_47_; lean_object* v___x_48_; lean_object* v___x_49_; lean_object* v___x_50_; lean_object* v___x_51_; lean_object* v___x_52_; size_t v___x_53_; size_t v___x_54_; 
v___x_47_ = lean_array_uget_borrowed(v_as_42_, v_i_43_);
v___x_48_ = lean_box(1);
v___x_49_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_49_, 0, v_b_45_);
lean_ctor_set(v___x_49_, 1, v___x_48_);
v___x_50_ = lean_unsigned_to_nat(2u);
lean_inc(v___x_47_);
v___x_51_ = l_Lean_IR_formatDecl(v___x_47_, v___x_50_);
v___x_52_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_52_, 0, v___x_49_);
lean_ctor_set(v___x_52_, 1, v___x_51_);
v___x_53_ = ((size_t)1ULL);
v___x_54_ = lean_usize_add(v_i_43_, v___x_53_);
v_i_43_ = v___x_54_;
v_b_45_ = v___x_52_;
goto _start;
}
else
{
return v_b_45_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_LogEntry_fmt_spec__1___boxed(lean_object* v_as_56_, lean_object* v_i_57_, lean_object* v_stop_58_, lean_object* v_b_59_){
_start:
{
size_t v_i_boxed_60_; size_t v_stop_boxed_61_; lean_object* v_res_62_; 
v_i_boxed_60_ = lean_unbox_usize(v_i_57_);
lean_dec(v_i_57_);
v_stop_boxed_61_ = lean_unbox_usize(v_stop_58_);
lean_dec(v_stop_58_);
v_res_62_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_LogEntry_fmt_spec__1(v_as_56_, v_i_boxed_60_, v_stop_boxed_61_, v_b_59_);
lean_dec_ref(v_as_56_);
return v_res_62_;
}
}
static lean_object* _init_l_Lean_IR_LogEntry_fmt___closed__2(void){
_start:
{
lean_object* v___x_65_; lean_object* v___x_66_; 
v___x_65_ = ((lean_object*)(l_Lean_IR_LogEntry_fmt___closed__0));
v___x_66_ = lean_string_length(v___x_65_);
return v___x_66_;
}
}
static lean_object* _init_l_Lean_IR_LogEntry_fmt___closed__3(void){
_start:
{
lean_object* v___x_67_; lean_object* v___x_68_; 
v___x_67_ = lean_obj_once(&l_Lean_IR_LogEntry_fmt___closed__2, &l_Lean_IR_LogEntry_fmt___closed__2_once, _init_l_Lean_IR_LogEntry_fmt___closed__2);
v___x_68_ = lean_nat_to_int(v___x_67_);
return v___x_68_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_LogEntry_fmt(lean_object* v_x_73_){
_start:
{
if (lean_ptr_tag(v_x_73_) == 0)
{
lean_object* v_cls_74_; lean_object* v_decls_75_; lean_object* v___x_77_; uint8_t v_isShared_78_; uint8_t v_isSharedCheck_101_; 
v_cls_74_ = lean_ctor_get(v_x_73_, 0);
v_decls_75_ = lean_ctor_get(v_x_73_, 1);
v_isSharedCheck_101_ = !lean_is_exclusive(v_x_73_);
if (v_isSharedCheck_101_ == 0)
{
v___x_77_ = v_x_73_;
v_isShared_78_ = v_isSharedCheck_101_;
goto v_resetjp_76_;
}
else
{
lean_inc(v_decls_75_);
lean_inc(v_cls_74_);
lean_dec(v_x_73_);
v___x_77_ = lean_box(0);
v_isShared_78_ = v_isSharedCheck_101_;
goto v_resetjp_76_;
}
v_resetjp_76_:
{
uint8_t v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; lean_object* v___x_82_; lean_object* v___x_83_; lean_object* v___x_85_; 
v___x_79_ = 1;
v___x_80_ = l_Lean_Name_toString(v_cls_74_, v___x_79_);
v___x_81_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_81_, 0, v___x_80_);
v___x_82_ = lean_obj_once(&l_Lean_IR_LogEntry_fmt___closed__3, &l_Lean_IR_LogEntry_fmt___closed__3_once, _init_l_Lean_IR_LogEntry_fmt___closed__3);
v___x_83_ = ((lean_object*)(l_Lean_IR_LogEntry_fmt___closed__4));
if (v_isShared_78_ == 0)
{
lean_ctor_set_tag(v___x_77_, 5);
lean_ctor_set(v___x_77_, 1, v___x_81_);
lean_ctor_set(v___x_77_, 0, v___x_83_);
v___x_85_ = v___x_77_;
goto v_reusejp_84_;
}
else
{
lean_object* v_reuseFailAlloc_100_; 
v_reuseFailAlloc_100_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_100_, 0, v___x_83_);
lean_ctor_set(v_reuseFailAlloc_100_, 1, v___x_81_);
v___x_85_ = v_reuseFailAlloc_100_;
goto v_reusejp_84_;
}
v_reusejp_84_:
{
lean_object* v___x_86_; lean_object* v___x_87_; lean_object* v___x_88_; uint8_t v___x_89_; lean_object* v___x_90_; lean_object* v___x_91_; lean_object* v___x_92_; lean_object* v___x_93_; uint8_t v___x_94_; 
v___x_86_ = ((lean_object*)(l_Lean_IR_LogEntry_fmt___closed__5));
v___x_87_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_87_, 0, v___x_85_);
lean_ctor_set(v___x_87_, 1, v___x_86_);
v___x_88_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_88_, 0, v___x_82_);
lean_ctor_set(v___x_88_, 1, v___x_87_);
v___x_89_ = 0;
v___x_90_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_90_, 0, v___x_88_);
lean_ctor_set_uint8(v___x_90_, sizeof(void*)*1, v___x_89_);
v___x_91_ = lean_box(0);
v___x_92_ = lean_unsigned_to_nat(0u);
v___x_93_ = lean_array_get_size(v_decls_75_);
v___x_94_ = lean_nat_dec_lt(v___x_92_, v___x_93_);
if (v___x_94_ == 0)
{
lean_object* v___x_95_; 
lean_dec_ref(v_decls_75_);
v___x_95_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_95_, 0, v___x_90_);
lean_ctor_set(v___x_95_, 1, v___x_91_);
return v___x_95_;
}
else
{
size_t v___x_96_; size_t v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; 
v___x_96_ = ((size_t)0ULL);
v___x_97_ = lean_usize_of_nat(v___x_93_);
v___x_98_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_LogEntry_fmt_spec__1(v_decls_75_, v___x_96_, v___x_97_, v___x_91_);
lean_dec_ref(v_decls_75_);
v___x_99_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_99_, 0, v___x_90_);
lean_ctor_set(v___x_99_, 1, v___x_98_);
return v___x_99_;
}
}
}
}
else
{
lean_object* v_msg_102_; 
v_msg_102_ = lean_ctor_get(v_x_73_, 0);
lean_inc(v_msg_102_);
lean_dec_ref_known(v_x_73_, 1);
return v_msg_102_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Log_format_spec__0(lean_object* v_as_105_, size_t v_i_106_, size_t v_stop_107_, lean_object* v_b_108_){
_start:
{
uint8_t v___x_109_; 
v___x_109_ = lean_usize_dec_eq(v_i_106_, v_stop_107_);
if (v___x_109_ == 0)
{
lean_object* v___x_110_; lean_object* v___x_111_; lean_object* v___x_112_; lean_object* v___x_113_; lean_object* v___x_114_; size_t v___x_115_; size_t v___x_116_; 
v___x_110_ = lean_array_uget_borrowed(v_as_105_, v_i_106_);
v___x_111_ = lean_box(1);
v___x_112_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_112_, 0, v_b_108_);
lean_ctor_set(v___x_112_, 1, v___x_111_);
lean_inc(v___x_110_);
v___x_113_ = l_Lean_IR_LogEntry_fmt(v___x_110_);
v___x_114_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_114_, 0, v___x_112_);
lean_ctor_set(v___x_114_, 1, v___x_113_);
v___x_115_ = ((size_t)1ULL);
v___x_116_ = lean_usize_add(v_i_106_, v___x_115_);
v_i_106_ = v___x_116_;
v_b_108_ = v___x_114_;
goto _start;
}
else
{
return v_b_108_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Log_format_spec__0___boxed(lean_object* v_as_118_, lean_object* v_i_119_, lean_object* v_stop_120_, lean_object* v_b_121_){
_start:
{
size_t v_i_boxed_122_; size_t v_stop_boxed_123_; lean_object* v_res_124_; 
v_i_boxed_122_ = lean_unbox_usize(v_i_119_);
lean_dec(v_i_119_);
v_stop_boxed_123_ = lean_unbox_usize(v_stop_120_);
lean_dec(v_stop_120_);
v_res_124_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Log_format_spec__0(v_as_118_, v_i_boxed_122_, v_stop_boxed_123_, v_b_121_);
lean_dec_ref(v_as_118_);
return v_res_124_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Log_format(lean_object* v_log_125_){
_start:
{
lean_object* v___x_126_; lean_object* v___x_127_; lean_object* v___x_128_; uint8_t v___x_129_; 
v___x_126_ = lean_box(0);
v___x_127_ = lean_unsigned_to_nat(0u);
v___x_128_ = lean_array_get_size(v_log_125_);
v___x_129_ = lean_nat_dec_lt(v___x_127_, v___x_128_);
if (v___x_129_ == 0)
{
return v___x_126_;
}
else
{
size_t v___x_130_; size_t v___x_131_; lean_object* v___x_132_; 
v___x_130_ = ((size_t)0ULL);
v___x_131_ = lean_usize_of_nat(v___x_128_);
v___x_132_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Log_format_spec__0(v_log_125_, v___x_130_, v___x_131_, v___x_126_);
return v___x_132_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Log_format___boxed(lean_object* v_log_133_){
_start:
{
lean_object* v_res_134_; 
v_res_134_ = l_Lean_IR_Log_format(v_log_133_);
lean_dec_ref(v_log_133_);
return v_res_134_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Log_toString(lean_object* v_log_135_){
_start:
{
lean_object* v___x_136_; lean_object* v___x_137_; lean_object* v___x_138_; lean_object* v___x_139_; 
v___x_136_ = l_Lean_IR_Log_format(v_log_135_);
v___x_137_ = l_Std_Format_defWidth;
v___x_138_ = lean_unsigned_to_nat(0u);
v___x_139_ = l_Std_Format_pretty(v___x_136_, v___x_137_, v___x_138_, v___x_138_);
return v___x_139_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Log_toString___boxed(lean_object* v_log_140_){
_start:
{
lean_object* v_res_141_; 
v_res_141_ = l_Lean_IR_Log_toString(v_log_140_);
lean_dec_ref(v_log_140_);
return v_res_141_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__0(void){
_start:
{
lean_object* v___x_142_; 
v___x_142_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_142_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__1(void){
_start:
{
lean_object* v___x_143_; lean_object* v___x_144_; 
v___x_143_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__0);
v___x_144_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_144_, 0, v___x_143_);
return v___x_144_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__2(void){
_start:
{
lean_object* v___x_145_; lean_object* v___x_146_; lean_object* v___x_147_; 
v___x_145_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__1);
v___x_146_ = lean_unsigned_to_nat(0u);
v___x_147_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_147_, 0, v___x_146_);
lean_ctor_set(v___x_147_, 1, v___x_146_);
lean_ctor_set(v___x_147_, 2, v___x_146_);
lean_ctor_set(v___x_147_, 3, v___x_146_);
lean_ctor_set(v___x_147_, 4, v___x_145_);
lean_ctor_set(v___x_147_, 5, v___x_145_);
lean_ctor_set(v___x_147_, 6, v___x_145_);
lean_ctor_set(v___x_147_, 7, v___x_145_);
lean_ctor_set(v___x_147_, 8, v___x_145_);
lean_ctor_set(v___x_147_, 9, v___x_145_);
lean_ctor_set(v___x_147_, 10, v___x_145_);
return v___x_147_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__3(void){
_start:
{
lean_object* v___x_148_; lean_object* v___x_149_; lean_object* v___x_150_; 
v___x_148_ = lean_unsigned_to_nat(32u);
v___x_149_ = lean_mk_empty_array_with_capacity(v___x_148_);
v___x_150_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_150_, 0, v___x_149_);
return v___x_150_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__4(void){
_start:
{
size_t v___x_151_; lean_object* v___x_152_; lean_object* v___x_153_; lean_object* v___x_154_; lean_object* v___x_155_; lean_object* v___x_156_; 
v___x_151_ = ((size_t)5ULL);
v___x_152_ = lean_unsigned_to_nat(0u);
v___x_153_ = lean_unsigned_to_nat(32u);
v___x_154_ = lean_mk_empty_array_with_capacity(v___x_153_);
v___x_155_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__3);
v___x_156_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_156_, 0, v___x_155_);
lean_ctor_set(v___x_156_, 1, v___x_154_);
lean_ctor_set(v___x_156_, 2, v___x_152_);
lean_ctor_set(v___x_156_, 3, v___x_152_);
lean_ctor_set_usize(v___x_156_, 4, v___x_151_);
return v___x_156_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__5(void){
_start:
{
lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v___x_159_; lean_object* v___x_160_; 
v___x_157_ = lean_box(1);
v___x_158_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__4);
v___x_159_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__1);
v___x_160_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_160_, 0, v___x_159_);
lean_ctor_set(v___x_160_, 1, v___x_158_);
lean_ctor_set(v___x_160_, 2, v___x_157_);
return v___x_160_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0(lean_object* v_msgData_161_, lean_object* v___y_162_, lean_object* v___y_163_){
_start:
{
lean_object* v___x_165_; lean_object* v_toCold_166_; lean_object* v_env_167_; lean_object* v_options_168_; uint8_t v___x_169_; lean_object* v_env_170_; lean_object* v___x_171_; lean_object* v___x_172_; lean_object* v___x_173_; lean_object* v___x_174_; lean_object* v___x_175_; 
v___x_165_ = lean_st_ref_get(v___y_163_);
v_toCold_166_ = lean_ctor_get(v___y_162_, 0);
v_env_167_ = lean_ctor_get(v___x_165_, 0);
lean_inc_ref(v_env_167_);
lean_dec(v___x_165_);
v_options_168_ = lean_ctor_get(v_toCold_166_, 2);
v___x_169_ = 0;
v_env_170_ = l_Lean_Environment_setRecordingDeps(v_env_167_, v___x_169_);
v___x_171_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__2);
v___x_172_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__5, &l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__5_once, _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__5);
lean_inc_ref(v_options_168_);
v___x_173_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_173_, 0, v_env_170_);
lean_ctor_set(v___x_173_, 1, v___x_171_);
lean_ctor_set(v___x_173_, 2, v___x_172_);
lean_ctor_set(v___x_173_, 3, v_options_168_);
v___x_174_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_174_, 0, v___x_173_);
lean_ctor_set(v___x_174_, 1, v_msgData_161_);
v___x_175_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_175_, 0, v___x_174_);
return v___x_175_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___boxed(lean_object* v_msgData_176_, lean_object* v___y_177_, lean_object* v___y_178_, lean_object* v___y_179_){
_start:
{
lean_object* v_res_180_; 
v_res_180_ = l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0(v_msgData_176_, v___y_177_, v___y_178_);
lean_dec(v___y_178_);
lean_dec_ref(v___y_177_);
return v_res_180_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_IR_log_spec__0(lean_object* v_cls_184_, lean_object* v_msg_185_, lean_object* v___y_186_, lean_object* v___y_187_){
_start:
{
lean_object* v_ref_189_; lean_object* v___x_190_; lean_object* v_a_191_; lean_object* v___x_193_; uint8_t v_isShared_194_; uint8_t v_isSharedCheck_236_; 
v_ref_189_ = lean_ctor_get(v___y_186_, 2);
v___x_190_ = l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0(v_msg_185_, v___y_186_, v___y_187_);
v_a_191_ = lean_ctor_get(v___x_190_, 0);
v_isSharedCheck_236_ = !lean_is_exclusive(v___x_190_);
if (v_isSharedCheck_236_ == 0)
{
v___x_193_ = v___x_190_;
v_isShared_194_ = v_isSharedCheck_236_;
goto v_resetjp_192_;
}
else
{
lean_inc(v_a_191_);
lean_dec(v___x_190_);
v___x_193_ = lean_box(0);
v_isShared_194_ = v_isSharedCheck_236_;
goto v_resetjp_192_;
}
v_resetjp_192_:
{
lean_object* v___x_195_; lean_object* v_traceState_196_; lean_object* v_env_197_; lean_object* v_nextMacroScope_198_; lean_object* v_ngen_199_; lean_object* v_auxDeclNGen_200_; lean_object* v_cache_201_; lean_object* v_recordedDeps_202_; lean_object* v_messages_203_; lean_object* v_infoState_204_; lean_object* v_snapshotTasks_205_; lean_object* v___x_207_; uint8_t v_isShared_208_; uint8_t v_isSharedCheck_235_; 
v___x_195_ = lean_st_ref_take(v___y_187_);
v_traceState_196_ = lean_ctor_get(v___x_195_, 4);
v_env_197_ = lean_ctor_get(v___x_195_, 0);
v_nextMacroScope_198_ = lean_ctor_get(v___x_195_, 1);
v_ngen_199_ = lean_ctor_get(v___x_195_, 2);
v_auxDeclNGen_200_ = lean_ctor_get(v___x_195_, 3);
v_cache_201_ = lean_ctor_get(v___x_195_, 5);
v_recordedDeps_202_ = lean_ctor_get(v___x_195_, 6);
v_messages_203_ = lean_ctor_get(v___x_195_, 7);
v_infoState_204_ = lean_ctor_get(v___x_195_, 8);
v_snapshotTasks_205_ = lean_ctor_get(v___x_195_, 9);
v_isSharedCheck_235_ = !lean_is_exclusive(v___x_195_);
if (v_isSharedCheck_235_ == 0)
{
v___x_207_ = v___x_195_;
v_isShared_208_ = v_isSharedCheck_235_;
goto v_resetjp_206_;
}
else
{
lean_inc(v_snapshotTasks_205_);
lean_inc(v_infoState_204_);
lean_inc(v_messages_203_);
lean_inc(v_recordedDeps_202_);
lean_inc(v_cache_201_);
lean_inc(v_traceState_196_);
lean_inc(v_auxDeclNGen_200_);
lean_inc(v_ngen_199_);
lean_inc(v_nextMacroScope_198_);
lean_inc(v_env_197_);
lean_dec(v___x_195_);
v___x_207_ = lean_box(0);
v_isShared_208_ = v_isSharedCheck_235_;
goto v_resetjp_206_;
}
v_resetjp_206_:
{
uint64_t v_tid_209_; lean_object* v_traces_210_; lean_object* v___x_212_; uint8_t v_isShared_213_; uint8_t v_isSharedCheck_234_; 
v_tid_209_ = lean_ctor_get_uint64(v_traceState_196_, sizeof(void*)*1);
v_traces_210_ = lean_ctor_get(v_traceState_196_, 0);
v_isSharedCheck_234_ = !lean_is_exclusive(v_traceState_196_);
if (v_isSharedCheck_234_ == 0)
{
v___x_212_ = v_traceState_196_;
v_isShared_213_ = v_isSharedCheck_234_;
goto v_resetjp_211_;
}
else
{
lean_inc(v_traces_210_);
lean_dec(v_traceState_196_);
v___x_212_ = lean_box(0);
v_isShared_213_ = v_isSharedCheck_234_;
goto v_resetjp_211_;
}
v_resetjp_211_:
{
lean_object* v___x_214_; lean_object* v___x_215_; double v___x_216_; uint8_t v___x_217_; lean_object* v___x_218_; lean_object* v___x_219_; lean_object* v___x_220_; lean_object* v___x_221_; lean_object* v___x_222_; lean_object* v___x_223_; lean_object* v___x_225_; 
v___x_214_ = lean_box(0);
v___x_215_ = lean_box(0);
v___x_216_ = lean_float_of_bits(0ULL);
v___x_217_ = 0;
v___x_218_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_IR_log_spec__0___closed__0));
v___x_219_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_219_, 0, v_cls_184_);
lean_ctor_set(v___x_219_, 1, v___x_215_);
lean_ctor_set(v___x_219_, 2, v___x_218_);
lean_ctor_set_float(v___x_219_, sizeof(void*)*3, v___x_216_);
lean_ctor_set_float(v___x_219_, sizeof(void*)*3 + 8, v___x_216_);
lean_ctor_set_uint8(v___x_219_, sizeof(void*)*3 + 16, v___x_217_);
v___x_220_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_IR_log_spec__0___closed__1));
v___x_221_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v___x_221_, 0, v___x_219_);
lean_ctor_set(v___x_221_, 1, v_a_191_);
lean_ctor_set(v___x_221_, 2, v___x_220_);
lean_inc(v_ref_189_);
v___x_222_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_222_, 0, v_ref_189_);
lean_ctor_set(v___x_222_, 1, v___x_221_);
v___x_223_ = l_Lean_PersistentArray_push___redArg(v_traces_210_, v___x_222_);
if (v_isShared_213_ == 0)
{
lean_ctor_set(v___x_212_, 0, v___x_223_);
v___x_225_ = v___x_212_;
goto v_reusejp_224_;
}
else
{
lean_object* v_reuseFailAlloc_233_; 
v_reuseFailAlloc_233_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_233_, 0, v___x_223_);
lean_ctor_set_uint64(v_reuseFailAlloc_233_, sizeof(void*)*1, v_tid_209_);
v___x_225_ = v_reuseFailAlloc_233_;
goto v_reusejp_224_;
}
v_reusejp_224_:
{
lean_object* v___x_227_; 
if (v_isShared_208_ == 0)
{
lean_ctor_set(v___x_207_, 4, v___x_225_);
v___x_227_ = v___x_207_;
goto v_reusejp_226_;
}
else
{
lean_object* v_reuseFailAlloc_232_; 
v_reuseFailAlloc_232_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_232_, 0, v_env_197_);
lean_ctor_set(v_reuseFailAlloc_232_, 1, v_nextMacroScope_198_);
lean_ctor_set(v_reuseFailAlloc_232_, 2, v_ngen_199_);
lean_ctor_set(v_reuseFailAlloc_232_, 3, v_auxDeclNGen_200_);
lean_ctor_set(v_reuseFailAlloc_232_, 4, v___x_225_);
lean_ctor_set(v_reuseFailAlloc_232_, 5, v_cache_201_);
lean_ctor_set(v_reuseFailAlloc_232_, 6, v_recordedDeps_202_);
lean_ctor_set(v_reuseFailAlloc_232_, 7, v_messages_203_);
lean_ctor_set(v_reuseFailAlloc_232_, 8, v_infoState_204_);
lean_ctor_set(v_reuseFailAlloc_232_, 9, v_snapshotTasks_205_);
v___x_227_ = v_reuseFailAlloc_232_;
goto v_reusejp_226_;
}
v_reusejp_226_:
{
lean_object* v___x_228_; lean_object* v___x_230_; 
v___x_228_ = lean_st_ref_put(v___y_187_, v___x_227_);
if (v_isShared_194_ == 0)
{
lean_ctor_set(v___x_193_, 0, v___x_214_);
v___x_230_ = v___x_193_;
goto v_reusejp_229_;
}
else
{
lean_object* v_reuseFailAlloc_231_; 
v_reuseFailAlloc_231_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_231_, 0, v___x_214_);
v___x_230_ = v_reuseFailAlloc_231_;
goto v_reusejp_229_;
}
v_reusejp_229_:
{
return v___x_230_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_IR_log_spec__0___boxed(lean_object* v_cls_237_, lean_object* v_msg_238_, lean_object* v___y_239_, lean_object* v___y_240_, lean_object* v___y_241_){
_start:
{
lean_object* v_res_242_; 
v_res_242_ = l_Lean_addTrace___at___00Lean_IR_log_spec__0(v_cls_237_, v_msg_238_, v___y_239_, v___y_240_);
lean_dec(v___y_240_);
lean_dec_ref(v___y_239_);
return v_res_242_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_log(lean_object* v_entry_248_, lean_object* v_a_249_, lean_object* v_a_250_){
_start:
{
lean_object* v___x_252_; lean_object* v___x_253_; lean_object* v___x_254_; lean_object* v___x_255_; 
v___x_252_ = ((lean_object*)(l_Lean_IR_log___closed__2));
v___x_253_ = l_Lean_IR_LogEntry_fmt(v_entry_248_);
v___x_254_ = l_Lean_MessageData_ofFormat(v___x_253_);
v___x_255_ = l_Lean_addTrace___at___00Lean_IR_log_spec__0(v___x_252_, v___x_254_, v_a_249_, v_a_250_);
return v___x_255_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_log___boxed(lean_object* v_entry_256_, lean_object* v_a_257_, lean_object* v_a_258_, lean_object* v_a_259_){
_start:
{
lean_object* v_res_260_; 
v_res_260_ = l_Lean_IR_log(v_entry_256_, v_a_257_, v_a_258_);
lean_dec(v_a_258_);
lean_dec_ref(v_a_257_);
return v_res_260_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_isLogEnabledFor(lean_object* v_opts_269_, lean_object* v_optName_270_){
_start:
{
lean_object* v_map_271_; lean_object* v___x_278_; 
v_map_271_ = lean_ctor_get(v_opts_269_, 0);
v___x_278_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_271_, v_optName_270_);
if (lean_obj_tag(v___x_278_) == 1)
{
lean_object* v_val_279_; 
v_val_279_ = lean_ctor_get(v___x_278_, 0);
lean_inc(v_val_279_);
lean_dec_ref_known(v___x_278_, 1);
if (lean_obj_tag(v_val_279_) == 1)
{
uint8_t v_v_280_; 
v_v_280_ = lean_ctor_get_uint8(v_val_279_, 0);
lean_dec_ref_known(v_val_279_, 0);
return v_v_280_;
}
else
{
lean_dec(v_val_279_);
goto v___jp_272_;
}
}
else
{
lean_dec(v___x_278_);
goto v___jp_272_;
}
v___jp_272_:
{
lean_object* v___x_273_; uint8_t v___x_274_; lean_object* v___x_275_; 
v___x_273_ = ((lean_object*)(l_Lean_IR_tracePrefixOptionName));
v___x_274_ = 0;
v___x_275_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_271_, v___x_273_);
if (!lean_is_scalar(v___x_275_))
{
lean_object* v_val_276_; 
v_val_276_ = lean_ctor_get(v___x_275_, 0);
lean_inc(v_val_276_);
lean_dec_ref_known(v___x_275_, 1);
if (lean_obj_tag(v_val_276_) == 1)
{
uint8_t v_v_277_; 
v_v_277_ = lean_ctor_get_uint8(v_val_276_, 0);
lean_dec_ref_known(v_val_276_, 0);
return v_v_277_;
}
else
{
lean_dec(v_val_276_);
return v___x_274_;
}
}
else
{
return v___x_274_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_isLogEnabledFor___boxed(lean_object* v_opts_281_, lean_object* v_optName_282_){
_start:
{
uint8_t v_res_283_; lean_object* v_r_284_; 
v_res_283_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_isLogEnabledFor(v_opts_281_, v_optName_282_);
lean_dec(v_optName_282_);
lean_dec_ref(v_opts_281_);
v_r_284_ = lean_box(v_res_283_);
return v_r_284_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_logDeclsAux(lean_object* v_optName_285_, lean_object* v_cls_286_, lean_object* v_decls_287_, lean_object* v_a_288_, lean_object* v_a_289_){
_start:
{
lean_object* v___x_291_; uint8_t v___x_292_; 
v___x_291_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_288_);
v___x_292_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_isLogEnabledFor(v___x_291_, v_optName_285_);
lean_dec_ref(v___x_291_);
if (v___x_292_ == 0)
{
lean_object* v___x_293_; lean_object* v___x_294_; 
lean_dec_ref(v_decls_287_);
lean_dec(v_cls_286_);
v___x_293_ = lean_box(0);
v___x_294_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_294_, 0, v___x_293_);
return v___x_294_;
}
else
{
lean_object* v___x_295_; lean_object* v___x_296_; 
v___x_295_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_295_, 0, v_cls_286_);
lean_ctor_set(v___x_295_, 1, v_decls_287_);
v___x_296_ = l_Lean_IR_log(v___x_295_, v_a_288_, v_a_289_);
return v___x_296_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_logDeclsAux___boxed(lean_object* v_optName_297_, lean_object* v_cls_298_, lean_object* v_decls_299_, lean_object* v_a_300_, lean_object* v_a_301_, lean_object* v_a_302_){
_start:
{
lean_object* v_res_303_; 
v_res_303_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_logDeclsAux(v_optName_297_, v_cls_298_, v_decls_299_, v_a_300_, v_a_301_);
lean_dec(v_a_301_);
lean_dec_ref(v_a_300_);
lean_dec(v_optName_297_);
return v_res_303_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_logDecls(lean_object* v_cls_304_, lean_object* v_decl_305_, lean_object* v_a_306_, lean_object* v_a_307_){
_start:
{
lean_object* v___x_309_; lean_object* v___x_310_; lean_object* v___x_311_; 
v___x_309_ = ((lean_object*)(l_Lean_IR_tracePrefixOptionName));
lean_inc(v_cls_304_);
v___x_310_ = l_Lean_Name_append(v___x_309_, v_cls_304_);
v___x_311_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_logDeclsAux(v___x_310_, v_cls_304_, v_decl_305_, v_a_306_, v_a_307_);
lean_dec(v___x_310_);
return v___x_311_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_logDecls___boxed(lean_object* v_cls_312_, lean_object* v_decl_313_, lean_object* v_a_314_, lean_object* v_a_315_, lean_object* v_a_316_){
_start:
{
lean_object* v_res_317_; 
v_res_317_ = l_Lean_IR_logDecls(v_cls_312_, v_decl_313_, v_a_314_, v_a_315_);
lean_dec(v_a_315_);
lean_dec_ref(v_a_314_);
return v_res_317_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_logMessageIfAux___redArg(lean_object* v_inst_318_, lean_object* v_optName_319_, lean_object* v_a_320_, lean_object* v_a_321_, lean_object* v_a_322_){
_start:
{
lean_object* v___x_324_; uint8_t v___x_325_; 
v___x_324_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_321_);
v___x_325_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_isLogEnabledFor(v___x_324_, v_optName_319_);
lean_dec_ref(v___x_324_);
if (v___x_325_ == 0)
{
lean_object* v___x_326_; lean_object* v___x_327_; 
lean_dec(v_a_320_);
lean_dec_ref(v_inst_318_);
v___x_326_ = lean_box(0);
v___x_327_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_327_, 0, v___x_326_);
return v___x_327_;
}
else
{
lean_object* v___x_328_; lean_object* v___x_329_; lean_object* v___x_330_; 
v___x_328_ = lean_apply_1(v_inst_318_, v_a_320_);
v___x_329_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_329_, 0, v___x_328_);
v___x_330_ = l_Lean_IR_log(v___x_329_, v_a_321_, v_a_322_);
return v___x_330_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_logMessageIfAux___redArg___boxed(lean_object* v_inst_331_, lean_object* v_optName_332_, lean_object* v_a_333_, lean_object* v_a_334_, lean_object* v_a_335_, lean_object* v_a_336_){
_start:
{
lean_object* v_res_337_; 
v_res_337_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_logMessageIfAux___redArg(v_inst_331_, v_optName_332_, v_a_333_, v_a_334_, v_a_335_);
lean_dec(v_a_335_);
lean_dec_ref(v_a_334_);
lean_dec(v_optName_332_);
return v_res_337_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_logMessageIfAux(lean_object* v_00_u03b1_338_, lean_object* v_inst_339_, lean_object* v_optName_340_, lean_object* v_a_341_, lean_object* v_a_342_, lean_object* v_a_343_){
_start:
{
lean_object* v___x_345_; 
v___x_345_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_logMessageIfAux___redArg(v_inst_339_, v_optName_340_, v_a_341_, v_a_342_, v_a_343_);
return v___x_345_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_logMessageIfAux___boxed(lean_object* v_00_u03b1_346_, lean_object* v_inst_347_, lean_object* v_optName_348_, lean_object* v_a_349_, lean_object* v_a_350_, lean_object* v_a_351_, lean_object* v_a_352_){
_start:
{
lean_object* v_res_353_; 
v_res_353_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_logMessageIfAux(v_00_u03b1_346_, v_inst_347_, v_optName_348_, v_a_349_, v_a_350_, v_a_351_);
lean_dec(v_a_351_);
lean_dec_ref(v_a_350_);
lean_dec(v_optName_348_);
return v_res_353_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_logMessageIf___redArg(lean_object* v_inst_354_, lean_object* v_cls_355_, lean_object* v_a_356_, lean_object* v_a_357_, lean_object* v_a_358_){
_start:
{
lean_object* v___x_360_; lean_object* v___x_361_; lean_object* v___x_362_; 
v___x_360_ = ((lean_object*)(l_Lean_IR_tracePrefixOptionName));
v___x_361_ = l_Lean_Name_append(v___x_360_, v_cls_355_);
v___x_362_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_logMessageIfAux___redArg(v_inst_354_, v___x_361_, v_a_356_, v_a_357_, v_a_358_);
lean_dec(v___x_361_);
return v___x_362_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_logMessageIf___redArg___boxed(lean_object* v_inst_363_, lean_object* v_cls_364_, lean_object* v_a_365_, lean_object* v_a_366_, lean_object* v_a_367_, lean_object* v_a_368_){
_start:
{
lean_object* v_res_369_; 
v_res_369_ = l_Lean_IR_logMessageIf___redArg(v_inst_363_, v_cls_364_, v_a_365_, v_a_366_, v_a_367_);
lean_dec(v_a_367_);
lean_dec_ref(v_a_366_);
return v_res_369_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_logMessageIf(lean_object* v_00_u03b1_370_, lean_object* v_inst_371_, lean_object* v_cls_372_, lean_object* v_a_373_, lean_object* v_a_374_, lean_object* v_a_375_){
_start:
{
lean_object* v___x_377_; lean_object* v___x_378_; lean_object* v___x_379_; 
v___x_377_ = ((lean_object*)(l_Lean_IR_tracePrefixOptionName));
v___x_378_ = l_Lean_Name_append(v___x_377_, v_cls_372_);
v___x_379_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_logMessageIfAux___redArg(v_inst_371_, v___x_378_, v_a_373_, v_a_374_, v_a_375_);
lean_dec(v___x_378_);
return v___x_379_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_logMessageIf___boxed(lean_object* v_00_u03b1_380_, lean_object* v_inst_381_, lean_object* v_cls_382_, lean_object* v_a_383_, lean_object* v_a_384_, lean_object* v_a_385_, lean_object* v_a_386_){
_start:
{
lean_object* v_res_387_; 
v_res_387_ = l_Lean_IR_logMessageIf(v_00_u03b1_380_, v_inst_381_, v_cls_382_, v_a_383_, v_a_384_, v_a_385_);
lean_dec(v_a_385_);
lean_dec_ref(v_a_384_);
return v_res_387_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_logMessage___redArg(lean_object* v_inst_388_, lean_object* v_a_389_, lean_object* v_a_390_, lean_object* v_a_391_){
_start:
{
lean_object* v___x_393_; lean_object* v___x_394_; 
v___x_393_ = ((lean_object*)(l_Lean_IR_tracePrefixOptionName));
v___x_394_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_logMessageIfAux___redArg(v_inst_388_, v___x_393_, v_a_389_, v_a_390_, v_a_391_);
return v___x_394_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_logMessage___redArg___boxed(lean_object* v_inst_395_, lean_object* v_a_396_, lean_object* v_a_397_, lean_object* v_a_398_, lean_object* v_a_399_){
_start:
{
lean_object* v_res_400_; 
v_res_400_ = l_Lean_IR_logMessage___redArg(v_inst_395_, v_a_396_, v_a_397_, v_a_398_);
lean_dec(v_a_398_);
lean_dec_ref(v_a_397_);
return v_res_400_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_logMessage(lean_object* v_00_u03b1_401_, lean_object* v_inst_402_, lean_object* v_a_403_, lean_object* v_a_404_, lean_object* v_a_405_){
_start:
{
lean_object* v___x_407_; lean_object* v___x_408_; 
v___x_407_ = ((lean_object*)(l_Lean_IR_tracePrefixOptionName));
v___x_408_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_logMessageIfAux___redArg(v_inst_402_, v___x_407_, v_a_403_, v_a_404_, v_a_405_);
return v___x_408_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_logMessage___boxed(lean_object* v_00_u03b1_409_, lean_object* v_inst_410_, lean_object* v_a_411_, lean_object* v_a_412_, lean_object* v_a_413_, lean_object* v_a_414_){
_start:
{
lean_object* v_res_415_; 
v_res_415_ = l_Lean_IR_logMessage(v_00_u03b1_409_, v_inst_410_, v_a_411_, v_a_412_, v_a_413_);
lean_dec(v_a_413_);
lean_dec_ref(v_a_412_);
return v_res_415_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_declLt(lean_object* v_a_416_, lean_object* v_b_417_){
_start:
{
lean_object* v___x_418_; lean_object* v___x_419_; uint8_t v___x_420_; 
v___x_418_ = l_Lean_IR_Decl_name(v_a_416_);
v___x_419_ = l_Lean_IR_Decl_name(v_b_417_);
v___x_420_ = l_Lean_Name_quickLt(v___x_418_, v___x_419_);
lean_dec(v___x_419_);
lean_dec(v___x_418_);
return v___x_420_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_declLt___boxed(lean_object* v_a_421_, lean_object* v_b_422_){
_start:
{
uint8_t v_res_423_; lean_object* v_r_424_; 
v_res_423_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_declLt(v_a_421_, v_b_422_);
lean_dec_ref(v_b_422_);
lean_dec_ref(v_a_421_);
v_r_424_ = lean_box(v_res_423_);
return v_r_424_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_sortDecls(lean_object* v_decls_426_){
_start:
{
lean_object* v___x_427_; lean_object* v___x_428_; uint8_t v___x_429_; 
v___x_427_ = lean_array_get_size(v_decls_426_);
v___x_428_ = lean_unsigned_to_nat(0u);
v___x_429_ = lean_nat_dec_eq(v___x_427_, v___x_428_);
if (v___x_429_ == 0)
{
lean_object* v___x_430_; lean_object* v___x_431_; lean_object* v___x_432_; lean_object* v___y_434_; uint8_t v___x_438_; 
v___x_430_ = ((lean_object*)(l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_sortDecls___closed__0));
v___x_431_ = lean_unsigned_to_nat(1u);
v___x_432_ = lean_nat_sub(v___x_427_, v___x_431_);
v___x_438_ = lean_nat_dec_le(v___x_428_, v___x_432_);
if (v___x_438_ == 0)
{
lean_inc(v___x_432_);
v___y_434_ = v___x_432_;
goto v___jp_433_;
}
else
{
v___y_434_ = v___x_428_;
goto v___jp_433_;
}
v___jp_433_:
{
uint8_t v___x_435_; 
v___x_435_ = lean_nat_dec_le(v___y_434_, v___x_432_);
if (v___x_435_ == 0)
{
lean_object* v___x_436_; 
lean_dec(v___x_432_);
lean_inc(v___y_434_);
v___x_436_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___x_430_, v___x_427_, v_decls_426_, v___y_434_, v___y_434_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_434_);
return v___x_436_;
}
else
{
lean_object* v___x_437_; 
v___x_437_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___x_430_, v___x_427_, v_decls_426_, v___y_434_, v___x_432_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___x_432_);
return v___x_437_;
}
}
}
else
{
return v_decls_426_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findAtSorted_x3f(lean_object* v_decls_442_, lean_object* v_declName_443_){
_start:
{
lean_object* v___x_444_; lean_object* v___x_445_; uint8_t v___x_446_; 
v___x_444_ = lean_unsigned_to_nat(0u);
v___x_445_ = lean_array_get_size(v_decls_442_);
v___x_446_ = lean_nat_dec_lt(v___x_444_, v___x_445_);
if (v___x_446_ == 0)
{
lean_object* v___x_447_; 
lean_dec(v_declName_443_);
v___x_447_ = lean_box(0);
return v___x_447_;
}
else
{
lean_object* v___x_448_; lean_object* v___x_449_; uint8_t v___x_450_; 
v___x_448_ = lean_unsigned_to_nat(1u);
v___x_449_ = lean_nat_sub(v___x_445_, v___x_448_);
v___x_450_ = lean_nat_dec_le(v___x_444_, v___x_449_);
if (v___x_450_ == 0)
{
lean_object* v___x_451_; 
lean_dec(v___x_449_);
lean_dec(v_declName_443_);
v___x_451_ = lean_box(0);
return v___x_451_;
}
else
{
lean_object* v___x_452_; lean_object* v___x_453_; lean_object* v___x_454_; lean_object* v_tmpDecl_455_; lean_object* v___x_456_; lean_object* v___x_457_; lean_object* v___x_458_; 
v___x_452_ = ((lean_object*)(l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findAtSorted_x3f___closed__0));
v___x_453_ = lean_box(0);
v___x_454_ = lean_box(0);
v_tmpDecl_455_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v_tmpDecl_455_, 0, v_declName_443_);
lean_ctor_set(v_tmpDecl_455_, 1, v___x_452_);
lean_ctor_set(v_tmpDecl_455_, 2, v___x_453_);
lean_ctor_set(v_tmpDecl_455_, 3, v___x_454_);
v___x_456_ = ((lean_object*)(l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_sortDecls___closed__0));
v___x_457_ = ((lean_object*)(l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findAtSorted_x3f___closed__1));
v___x_458_ = l_Array_binSearchAux___redArg(v___x_456_, v___x_457_, v_decls_442_, v_tmpDecl_455_, v___x_444_, v___x_449_);
return v___x_458_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findAtSorted_x3f___boxed(lean_object* v_decls_459_, lean_object* v_declName_460_){
_start:
{
lean_object* v_res_461_; 
v_res_461_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findAtSorted_x3f(v_decls_459_, v_declName_460_);
lean_dec_ref(v_decls_459_);
return v_res_461_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2_spec__3___redArg(lean_object* v_hi_462_, lean_object* v_pivot_463_, lean_object* v_as_464_, lean_object* v_i_465_, lean_object* v_k_466_){
_start:
{
uint8_t v___x_467_; 
v___x_467_ = lean_nat_dec_lt(v_k_466_, v_hi_462_);
if (v___x_467_ == 0)
{
lean_object* v___x_468_; lean_object* v___x_469_; 
lean_dec(v_k_466_);
v___x_468_ = lean_array_fswap(v_as_464_, v_i_465_, v_hi_462_);
v___x_469_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_469_, 0, v_i_465_);
lean_ctor_set(v___x_469_, 1, v___x_468_);
return v___x_469_;
}
else
{
lean_object* v___x_470_; lean_object* v___x_471_; lean_object* v___x_472_; uint8_t v___x_473_; 
v___x_470_ = lean_array_fget_borrowed(v_as_464_, v_k_466_);
v___x_471_ = l_Lean_IR_Decl_name(v___x_470_);
v___x_472_ = l_Lean_IR_Decl_name(v_pivot_463_);
v___x_473_ = l_Lean_Name_quickLt(v___x_471_, v___x_472_);
lean_dec(v___x_472_);
lean_dec(v___x_471_);
if (v___x_473_ == 0)
{
lean_object* v___x_474_; lean_object* v___x_475_; 
v___x_474_ = lean_unsigned_to_nat(1u);
v___x_475_ = lean_nat_add(v_k_466_, v___x_474_);
lean_dec(v_k_466_);
v_k_466_ = v___x_475_;
goto _start;
}
else
{
lean_object* v___x_477_; lean_object* v___x_478_; lean_object* v___x_479_; lean_object* v___x_480_; 
v___x_477_ = lean_array_fswap(v_as_464_, v_i_465_, v_k_466_);
v___x_478_ = lean_unsigned_to_nat(1u);
v___x_479_ = lean_nat_add(v_i_465_, v___x_478_);
lean_dec(v_i_465_);
v___x_480_ = lean_nat_add(v_k_466_, v___x_478_);
lean_dec(v_k_466_);
v_as_464_ = v___x_477_;
v_i_465_ = v___x_479_;
v_k_466_ = v___x_480_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2_spec__3___redArg___boxed(lean_object* v_hi_482_, lean_object* v_pivot_483_, lean_object* v_as_484_, lean_object* v_i_485_, lean_object* v_k_486_){
_start:
{
lean_object* v_res_487_; 
v_res_487_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2_spec__3___redArg(v_hi_482_, v_pivot_483_, v_as_484_, v_i_485_, v_k_486_);
lean_dec_ref(v_pivot_483_);
lean_dec(v_hi_482_);
return v_res_487_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2___redArg___lam__0(lean_object* v___y_488_, lean_object* v___y_489_){
_start:
{
lean_object* v___x_490_; lean_object* v___x_491_; uint8_t v___x_492_; 
v___x_490_ = l_Lean_IR_Decl_name(v___y_488_);
v___x_491_ = l_Lean_IR_Decl_name(v___y_489_);
v___x_492_ = l_Lean_Name_quickLt(v___x_490_, v___x_491_);
lean_dec(v___x_491_);
lean_dec(v___x_490_);
return v___x_492_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2___redArg___lam__0___boxed(lean_object* v___y_493_, lean_object* v___y_494_){
_start:
{
uint8_t v_res_495_; lean_object* v_r_496_; 
v_res_495_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2___redArg___lam__0(v___y_493_, v___y_494_);
lean_dec_ref(v___y_494_);
lean_dec_ref(v___y_493_);
v_r_496_ = lean_box(v_res_495_);
return v_r_496_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2___redArg(lean_object* v_n_497_, lean_object* v_as_498_, lean_object* v_lo_499_, lean_object* v_hi_500_){
_start:
{
lean_object* v___y_502_; uint8_t v___x_512_; 
v___x_512_ = lean_nat_dec_lt(v_lo_499_, v_hi_500_);
if (v___x_512_ == 0)
{
lean_dec(v_lo_499_);
return v_as_498_;
}
else
{
lean_object* v___x_513_; lean_object* v___x_514_; lean_object* v_mid_515_; lean_object* v___y_517_; lean_object* v___y_523_; lean_object* v___x_528_; lean_object* v___x_529_; uint8_t v___x_530_; 
v___x_513_ = lean_nat_add(v_lo_499_, v_hi_500_);
v___x_514_ = lean_unsigned_to_nat(1u);
v_mid_515_ = lean_nat_shiftr(v___x_513_, v___x_514_);
lean_dec(v___x_513_);
v___x_528_ = lean_array_fget_borrowed(v_as_498_, v_mid_515_);
v___x_529_ = lean_array_fget_borrowed(v_as_498_, v_lo_499_);
v___x_530_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2___redArg___lam__0(v___x_528_, v___x_529_);
if (v___x_530_ == 0)
{
v___y_523_ = v_as_498_;
goto v___jp_522_;
}
else
{
lean_object* v___x_531_; 
v___x_531_ = lean_array_fswap(v_as_498_, v_lo_499_, v_mid_515_);
v___y_523_ = v___x_531_;
goto v___jp_522_;
}
v___jp_516_:
{
lean_object* v___x_518_; lean_object* v___x_519_; uint8_t v___x_520_; 
v___x_518_ = lean_array_fget_borrowed(v___y_517_, v_mid_515_);
v___x_519_ = lean_array_fget_borrowed(v___y_517_, v_hi_500_);
v___x_520_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2___redArg___lam__0(v___x_518_, v___x_519_);
if (v___x_520_ == 0)
{
lean_dec(v_mid_515_);
v___y_502_ = v___y_517_;
goto v___jp_501_;
}
else
{
lean_object* v___x_521_; 
v___x_521_ = lean_array_fswap(v___y_517_, v_mid_515_, v_hi_500_);
lean_dec(v_mid_515_);
v___y_502_ = v___x_521_;
goto v___jp_501_;
}
}
v___jp_522_:
{
lean_object* v___x_524_; lean_object* v___x_525_; uint8_t v___x_526_; 
v___x_524_ = lean_array_fget_borrowed(v___y_523_, v_hi_500_);
v___x_525_ = lean_array_fget_borrowed(v___y_523_, v_lo_499_);
v___x_526_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2___redArg___lam__0(v___x_524_, v___x_525_);
if (v___x_526_ == 0)
{
v___y_517_ = v___y_523_;
goto v___jp_516_;
}
else
{
lean_object* v___x_527_; 
v___x_527_ = lean_array_fswap(v___y_523_, v_lo_499_, v_hi_500_);
v___y_517_ = v___x_527_;
goto v___jp_516_;
}
}
}
v___jp_501_:
{
lean_object* v_pivot_503_; lean_object* v___x_504_; lean_object* v_fst_505_; lean_object* v_snd_506_; uint8_t v___x_507_; 
v_pivot_503_ = lean_array_fget(v___y_502_, v_hi_500_);
lean_inc_n(v_lo_499_, 2);
v___x_504_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2_spec__3___redArg(v_hi_500_, v_pivot_503_, v___y_502_, v_lo_499_, v_lo_499_);
lean_dec(v_pivot_503_);
v_fst_505_ = lean_ctor_get(v___x_504_, 0);
lean_inc(v_fst_505_);
v_snd_506_ = lean_ctor_get(v___x_504_, 1);
lean_inc(v_snd_506_);
lean_dec_ref(v___x_504_);
v___x_507_ = lean_nat_dec_le(v_hi_500_, v_fst_505_);
if (v___x_507_ == 0)
{
lean_object* v___x_508_; lean_object* v___x_509_; lean_object* v___x_510_; 
v___x_508_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2___redArg(v_n_497_, v_snd_506_, v_lo_499_, v_fst_505_);
v___x_509_ = lean_unsigned_to_nat(1u);
v___x_510_ = lean_nat_add(v_fst_505_, v___x_509_);
lean_dec(v_fst_505_);
v_as_498_ = v___x_508_;
v_lo_499_ = v___x_510_;
goto _start;
}
else
{
lean_dec(v_fst_505_);
lean_dec(v_lo_499_);
return v_snd_506_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2___redArg___boxed(lean_object* v_n_532_, lean_object* v_as_533_, lean_object* v_lo_534_, lean_object* v_hi_535_){
_start:
{
lean_object* v_res_536_; 
v_res_536_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2___redArg(v_n_532_, v_as_533_, v_lo_534_, v_hi_535_);
lean_dec(v_hi_535_);
lean_dec(v_n_532_);
return v_res_536_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0_spec__0(lean_object* v_env_543_, lean_object* v_as_544_, size_t v_i_545_, size_t v_stop_546_, lean_object* v_b_547_){
_start:
{
lean_object* v___y_549_; lean_object* v___y_554_; lean_object* v___y_555_; lean_object* v___y_556_; uint8_t v___x_560_; 
v___x_560_ = lean_usize_dec_eq(v_i_545_, v_stop_546_);
if (v___x_560_ == 0)
{
lean_object* v___x_561_; lean_object* v___x_576_; uint8_t v___x_577_; 
v___x_561_ = lean_array_uget_borrowed(v_as_544_, v_i_545_);
v___x_576_ = l_Lean_IR_Decl_name(v___x_561_);
v___x_577_ = l_Lean_isDeclMeta(v_env_543_, v___x_576_);
if (v___x_577_ == 0)
{
uint8_t v___x_578_; 
v___x_578_ = l_Lean_Compiler_LCNF_isDeclPublic(v_env_543_, v___x_576_);
if (v___x_578_ == 0)
{
lean_dec(v___x_576_);
v___y_549_ = v_b_547_;
goto v___jp_548_;
}
else
{
uint8_t v___x_579_; 
v___x_579_ = l_Lean_Compiler_LCNF_isBoxedName(v___x_576_);
if (v___x_579_ == 0)
{
lean_dec(v___x_576_);
goto v___jp_562_;
}
else
{
lean_object* v___x_580_; uint8_t v___x_581_; 
v___x_580_ = l_Lean_Name_getPrefix(v___x_576_);
lean_dec(v___x_576_);
v___x_581_ = l_Lean_isExtern(v_env_543_, v___x_580_);
if (v___x_581_ == 0)
{
goto v___jp_562_;
}
else
{
lean_object* v___x_582_; 
lean_inc(v___x_561_);
v___x_582_ = lean_array_push(v_b_547_, v___x_561_);
v___y_549_ = v___x_582_;
goto v___jp_548_;
}
}
}
}
else
{
lean_object* v___x_583_; 
lean_dec(v___x_576_);
lean_inc(v___x_561_);
v___x_583_ = lean_array_push(v_b_547_, v___x_561_);
v___y_549_ = v___x_583_;
goto v___jp_548_;
}
v___jp_562_:
{
if (lean_obj_tag(v___x_561_) == 0)
{
lean_object* v_f_563_; lean_object* v_xs_564_; lean_object* v_type_565_; lean_object* v___x_566_; 
v_f_563_ = lean_ctor_get(v___x_561_, 0);
v_xs_564_ = lean_ctor_get(v___x_561_, 1);
v_type_565_ = lean_ctor_get(v___x_561_, 2);
lean_inc(v_f_563_);
v___x_566_ = l_Lean_getExportNameFor_x3f(v_env_543_, v_f_563_);
if (lean_obj_tag(v___x_566_) == 1)
{
lean_object* v_val_567_; 
v_val_567_ = lean_ctor_get(v___x_566_, 0);
lean_inc(v_val_567_);
lean_dec_ref_known(v___x_566_, 1);
if (lean_obj_tag(v_val_567_) == 1)
{
lean_object* v_str_568_; lean_object* v___x_569_; lean_object* v___x_570_; lean_object* v___x_571_; lean_object* v___x_572_; lean_object* v___x_573_; lean_object* v___x_574_; 
v_str_568_ = lean_ctor_get(v_val_567_, 1);
lean_inc_ref(v_str_568_);
lean_dec_ref_known(v_val_567_, 2);
v___x_569_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0_spec__0___closed__2));
v___x_570_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_570_, 0, v___x_569_);
lean_ctor_set(v___x_570_, 1, v_str_568_);
v___x_571_ = lean_box(0);
v___x_572_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_572_, 0, v___x_570_);
lean_ctor_set(v___x_572_, 1, v___x_571_);
lean_inc(v_type_565_);
lean_inc_ref(v_xs_564_);
lean_inc(v_f_563_);
v___x_573_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_573_, 0, v_f_563_);
lean_ctor_set(v___x_573_, 1, v_xs_564_);
lean_ctor_set(v___x_573_, 2, v_type_565_);
lean_ctor_set(v___x_573_, 3, v___x_572_);
v___x_574_ = lean_array_push(v_b_547_, v___x_573_);
v___y_549_ = v___x_574_;
goto v___jp_548_;
}
else
{
lean_dec(v_val_567_);
lean_inc(v_f_563_);
lean_inc_ref(v_xs_564_);
lean_inc(v_type_565_);
v___y_554_ = v_type_565_;
v___y_555_ = v_xs_564_;
v___y_556_ = v_f_563_;
goto v___jp_553_;
}
}
else
{
lean_dec(v___x_566_);
lean_inc(v_f_563_);
lean_inc_ref(v_xs_564_);
lean_inc(v_type_565_);
v___y_554_ = v_type_565_;
v___y_555_ = v_xs_564_;
v___y_556_ = v_f_563_;
goto v___jp_553_;
}
}
else
{
lean_object* v___x_575_; 
lean_inc(v___x_561_);
v___x_575_ = lean_array_push(v_b_547_, v___x_561_);
v___y_549_ = v___x_575_;
goto v___jp_548_;
}
}
}
else
{
return v_b_547_;
}
v___jp_548_:
{
size_t v___x_550_; size_t v___x_551_; 
v___x_550_ = ((size_t)1ULL);
v___x_551_ = lean_usize_add(v_i_545_, v___x_550_);
v_i_545_ = v___x_551_;
v_b_547_ = v___y_549_;
goto _start;
}
v___jp_553_:
{
lean_object* v___x_557_; lean_object* v___x_558_; lean_object* v___x_559_; 
v___x_557_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0_spec__0___closed__0));
v___x_558_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_558_, 0, v___y_556_);
lean_ctor_set(v___x_558_, 1, v___y_555_);
lean_ctor_set(v___x_558_, 2, v___y_554_);
lean_ctor_set(v___x_558_, 3, v___x_557_);
v___x_559_ = lean_array_push(v_b_547_, v___x_558_);
v___y_549_ = v___x_559_;
goto v___jp_548_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object* v_env_584_, lean_object* v_as_585_, lean_object* v_i_586_, lean_object* v_stop_587_, lean_object* v_b_588_){
_start:
{
size_t v_i_boxed_589_; size_t v_stop_boxed_590_; lean_object* v_res_591_; 
v_i_boxed_589_ = lean_unbox_usize(v_i_586_);
lean_dec(v_i_586_);
v_stop_boxed_590_ = lean_unbox_usize(v_stop_587_);
lean_dec(v_stop_587_);
v_res_591_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0_spec__0(v_env_584_, v_as_585_, v_i_boxed_589_, v_stop_boxed_590_, v_b_588_);
lean_dec_ref(v_as_585_);
lean_dec_ref(v_env_584_);
return v_res_591_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0(lean_object* v_env_594_, lean_object* v_as_595_, lean_object* v_start_596_, lean_object* v_stop_597_){
_start:
{
lean_object* v___x_598_; uint8_t v___x_599_; 
v___x_598_ = ((lean_object*)(l_Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0___closed__0));
v___x_599_ = lean_nat_dec_lt(v_start_596_, v_stop_597_);
if (v___x_599_ == 0)
{
return v___x_598_;
}
else
{
lean_object* v___x_600_; uint8_t v___x_601_; 
v___x_600_ = lean_array_get_size(v_as_595_);
v___x_601_ = lean_nat_dec_le(v_stop_597_, v___x_600_);
if (v___x_601_ == 0)
{
uint8_t v___x_602_; 
v___x_602_ = lean_nat_dec_lt(v_start_596_, v___x_600_);
if (v___x_602_ == 0)
{
return v___x_598_;
}
else
{
size_t v___x_603_; size_t v___x_604_; lean_object* v___x_605_; 
v___x_603_ = lean_usize_of_nat(v_start_596_);
v___x_604_ = lean_usize_of_nat(v___x_600_);
v___x_605_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0_spec__0(v_env_594_, v_as_595_, v___x_603_, v___x_604_, v___x_598_);
return v___x_605_;
}
}
else
{
size_t v___x_606_; size_t v___x_607_; lean_object* v___x_608_; 
v___x_606_ = lean_usize_of_nat(v_start_596_);
v___x_607_ = lean_usize_of_nat(v_stop_597_);
v___x_608_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0_spec__0(v_env_594_, v_as_595_, v___x_606_, v___x_607_, v___x_598_);
return v___x_608_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0___boxed(lean_object* v_env_609_, lean_object* v_as_610_, lean_object* v_start_611_, lean_object* v_stop_612_){
_start:
{
lean_object* v_res_613_; 
v_res_613_ = l_Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0(v_env_609_, v_as_610_, v_start_611_, v_stop_612_);
lean_dec(v_stop_612_);
lean_dec(v_start_611_);
lean_dec_ref(v_as_610_);
lean_dec_ref(v_env_609_);
return v_res_613_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__1(lean_object* v_x_614_, lean_object* v_x_615_){
_start:
{
if (!lean_is_scalar(v_x_615_))
{
lean_object* v_head_616_; lean_object* v_tail_617_; lean_object* v___x_618_; 
v_head_616_ = lean_ctor_get(v_x_615_, 0);
lean_inc(v_head_616_);
v_tail_617_ = lean_ctor_get(v_x_615_, 1);
lean_inc(v_tail_617_);
lean_dec_ref_known(v_x_615_, 2);
v___x_618_ = lean_array_push(v_x_614_, v_head_616_);
v_x_614_ = v___x_618_;
v_x_615_ = v_tail_617_;
goto _start;
}
else
{
return v_x_614_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__0_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(lean_object* v_env_620_, lean_object* v_s_621_, lean_object* v_entries_622_){
_start:
{
lean_object* v___y_624_; lean_object* v___x_632_; lean_object* v___x_633_; lean_object* v_decls_634_; lean_object* v___x_635_; lean_object* v___y_637_; lean_object* v___y_638_; uint8_t v___x_640_; 
v___x_632_ = lean_unsigned_to_nat(0u);
v___x_633_ = ((lean_object*)(l_Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0___closed__0));
v_decls_634_ = l_List_foldl___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__1(v___x_633_, v_entries_622_);
v___x_635_ = lean_array_get_size(v_decls_634_);
v___x_640_ = lean_nat_dec_eq(v___x_635_, v___x_632_);
if (v___x_640_ == 0)
{
lean_object* v___x_641_; lean_object* v___x_642_; lean_object* v___y_644_; uint8_t v___x_646_; 
v___x_641_ = lean_unsigned_to_nat(1u);
v___x_642_ = lean_nat_sub(v___x_635_, v___x_641_);
v___x_646_ = lean_nat_dec_le(v___x_632_, v___x_642_);
if (v___x_646_ == 0)
{
lean_inc(v___x_642_);
v___y_644_ = v___x_642_;
goto v___jp_643_;
}
else
{
v___y_644_ = v___x_632_;
goto v___jp_643_;
}
v___jp_643_:
{
uint8_t v___x_645_; 
v___x_645_ = lean_nat_dec_le(v___y_644_, v___x_642_);
if (v___x_645_ == 0)
{
lean_dec(v___x_642_);
lean_inc(v___y_644_);
v___y_637_ = v___y_644_;
v___y_638_ = v___y_644_;
goto v___jp_636_;
}
else
{
v___y_637_ = v___y_644_;
v___y_638_ = v___x_642_;
goto v___jp_636_;
}
}
}
else
{
v___y_624_ = v_decls_634_;
goto v___jp_623_;
}
v___jp_623_:
{
lean_object* v___x_625_; uint8_t v_isModule_626_; 
v___x_625_ = l_Lean_Environment_header(v_env_620_);
v_isModule_626_ = lean_ctor_get_uint8(v___x_625_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_625_);
if (v_isModule_626_ == 0)
{
lean_object* v___x_627_; 
lean_inc_ref_n(v___y_624_, 2);
v___x_627_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_627_, 0, v___y_624_);
lean_ctor_set(v___x_627_, 1, v___y_624_);
lean_ctor_set(v___x_627_, 2, v___y_624_);
return v___x_627_;
}
else
{
lean_object* v___x_628_; lean_object* v___x_629_; lean_object* v___x_630_; lean_object* v___x_631_; 
v___x_628_ = lean_unsigned_to_nat(0u);
v___x_629_ = lean_array_get_size(v___y_624_);
v___x_630_ = l_Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0(v_env_620_, v___y_624_, v___x_628_, v___x_629_);
lean_dec_ref(v___y_624_);
lean_inc_ref_n(v___x_630_, 2);
v___x_631_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_631_, 0, v___x_630_);
lean_ctor_set(v___x_631_, 1, v___x_630_);
lean_ctor_set(v___x_631_, 2, v___x_630_);
return v___x_631_;
}
}
v___jp_636_:
{
lean_object* v___x_639_; 
v___x_639_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2___redArg(v___x_635_, v_decls_634_, v___y_637_, v___y_638_);
lean_dec(v___y_638_);
v___y_624_ = v___x_639_;
goto v___jp_623_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__0_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2____boxed(lean_object* v_env_647_, lean_object* v_s_648_, lean_object* v_entries_649_){
_start:
{
lean_object* v_res_650_; 
v_res_650_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__0_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(v_env_647_, v_s_648_, v_entries_649_);
lean_dec_ref(v_s_648_);
lean_dec_ref(v_env_647_);
return v_res_650_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__1_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(lean_object* v_es_651_){
_start:
{
lean_object* v___x_652_; 
v___x_652_ = lean_array_mk(v_es_651_);
return v___x_652_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__5_spec__6___redArg(lean_object* v_keys_653_, lean_object* v_i_654_, lean_object* v_k_655_){
_start:
{
lean_object* v___x_656_; uint8_t v___x_657_; 
v___x_656_ = lean_array_get_size(v_keys_653_);
v___x_657_ = lean_nat_dec_lt(v_i_654_, v___x_656_);
if (v___x_657_ == 0)
{
lean_dec(v_i_654_);
return v___x_657_;
}
else
{
lean_object* v_k_x27_658_; uint8_t v___x_659_; 
v_k_x27_658_ = lean_array_fget_borrowed(v_keys_653_, v_i_654_);
v___x_659_ = lean_name_eq(v_k_655_, v_k_x27_658_);
if (v___x_659_ == 0)
{
lean_object* v___x_660_; lean_object* v___x_661_; 
v___x_660_ = lean_unsigned_to_nat(1u);
v___x_661_ = lean_nat_add(v_i_654_, v___x_660_);
lean_dec(v_i_654_);
v_i_654_ = v___x_661_;
goto _start;
}
else
{
lean_dec(v_i_654_);
return v___x_657_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__5_spec__6___redArg___boxed(lean_object* v_keys_663_, lean_object* v_i_664_, lean_object* v_k_665_){
_start:
{
uint8_t v_res_666_; lean_object* v_r_667_; 
v_res_666_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__5_spec__6___redArg(v_keys_663_, v_i_664_, v_k_665_);
lean_dec(v_k_665_);
lean_dec_ref(v_keys_663_);
v_r_667_ = lean_box(v_res_666_);
return v_r_667_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__5___redArg(lean_object* v_x_668_, size_t v_x_669_, lean_object* v_x_670_){
_start:
{
if (lean_ptr_tag(v_x_668_) == 0)
{
lean_object* v_es_671_; lean_object* v___x_672_; size_t v___x_673_; size_t v___x_674_; lean_object* v_j_675_; lean_object* v___x_676_; 
v_es_671_ = lean_ctor_get(v_x_668_, 0);
v___x_672_ = lean_box(2);
v___x_673_ = ((size_t)31ULL);
v___x_674_ = lean_usize_land(v_x_669_, v___x_673_);
v_j_675_ = lean_usize_to_nat(v___x_674_);
v___x_676_ = lean_array_get_borrowed(v___x_672_, v_es_671_, v_j_675_);
lean_dec(v_j_675_);
switch(lean_obj_tag(v___x_676_))
{
case 0:
{
lean_object* v_key_677_; uint8_t v___x_678_; 
v_key_677_ = lean_ctor_get(v___x_676_, 0);
v___x_678_ = lean_name_eq(v_x_670_, v_key_677_);
return v___x_678_;
}
case 1:
{
lean_object* v_node_679_; size_t v___x_680_; size_t v___x_681_; 
v_node_679_ = lean_ctor_get(v___x_676_, 0);
v___x_680_ = ((size_t)5ULL);
v___x_681_ = lean_usize_shift_right(v_x_669_, v___x_680_);
v_x_668_ = v_node_679_;
v_x_669_ = v___x_681_;
goto _start;
}
default: 
{
uint8_t v___x_683_; 
v___x_683_ = 0;
return v___x_683_;
}
}
}
else
{
lean_object* v_ks_684_; lean_object* v___x_685_; uint8_t v___x_686_; 
v_ks_684_ = lean_ctor_get(v_x_668_, 0);
v___x_685_ = lean_unsigned_to_nat(0u);
v___x_686_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__5_spec__6___redArg(v_ks_684_, v___x_685_, v_x_670_);
return v___x_686_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__5___redArg___boxed(lean_object* v_x_687_, lean_object* v_x_688_, lean_object* v_x_689_){
_start:
{
size_t v_x_1719__boxed_690_; uint8_t v_res_691_; lean_object* v_r_692_; 
v_x_1719__boxed_690_ = lean_unbox_usize(v_x_688_);
lean_dec(v_x_688_);
v_res_691_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__5___redArg(v_x_687_, v_x_1719__boxed_690_, v_x_689_);
lean_dec(v_x_689_);
lean_dec_ref(v_x_687_);
v_r_692_ = lean_box(v_res_691_);
return v_r_692_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3___redArg(lean_object* v_x_693_, lean_object* v_x_694_){
_start:
{
uint64_t v___y_696_; 
if (lean_obj_tag(v_x_694_) == 0)
{
uint64_t v___x_699_; 
v___x_699_ = 1723ULL;
v___y_696_ = v___x_699_;
goto v___jp_695_;
}
else
{
uint64_t v_hash_700_; 
v_hash_700_ = lean_ctor_get_uint64(v_x_694_, sizeof(void*)*2);
v___y_696_ = v_hash_700_;
goto v___jp_695_;
}
v___jp_695_:
{
size_t v___x_697_; uint8_t v___x_698_; 
v___x_697_ = lean_uint64_to_usize(v___y_696_);
v___x_698_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__5___redArg(v_x_693_, v___x_697_, v_x_694_);
return v___x_698_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3___redArg___boxed(lean_object* v_x_701_, lean_object* v_x_702_){
_start:
{
uint8_t v_res_703_; lean_object* v_r_704_; 
v_res_703_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3___redArg(v_x_701_, v_x_702_);
lean_dec(v_x_702_);
lean_dec_ref(v_x_701_);
v_r_704_ = lean_box(v_res_703_);
return v_r_704_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__2_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(lean_object* v_x1_705_, lean_object* v_x2_706_){
_start:
{
lean_object* v___x_707_; uint8_t v___x_708_; 
v___x_707_ = l_Lean_IR_Decl_name(v_x2_706_);
v___x_708_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3___redArg(v_x1_705_, v___x_707_);
lean_dec(v___x_707_);
if (v___x_708_ == 0)
{
uint8_t v___x_709_; 
v___x_709_ = 1;
return v___x_709_;
}
else
{
uint8_t v___x_710_; 
v___x_710_ = 0;
return v___x_710_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__2_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2____boxed(lean_object* v_x1_711_, lean_object* v_x2_712_){
_start:
{
uint8_t v_res_713_; lean_object* v_r_714_; 
v_res_713_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__2_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(v_x1_711_, v_x2_712_);
lean_dec_ref(v_x2_712_);
lean_dec_ref(v_x1_711_);
v_r_714_ = lean_box(v_res_713_);
return v_r_714_;
}
}
static lean_object* _init_l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3___closed__0_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_715_; lean_object* v___x_716_; 
v___x_715_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__0);
v___x_716_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_716_, 0, v___x_715_);
return v___x_716_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(lean_object* v_x_717_){
_start:
{
lean_object* v___x_718_; 
v___x_718_ = lean_obj_once(&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3___closed__0_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_, &l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3___closed__0_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3___closed__0_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_);
return v___x_718_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2____boxed(lean_object* v_x_719_){
_start:
{
lean_object* v_res_720_; 
v_res_720_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(v_x_719_);
lean_dec_ref(v_x_719_);
return v_res_720_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7_spec__9_spec__10___redArg(lean_object* v_x_721_, lean_object* v_x_722_, lean_object* v_x_723_, lean_object* v_x_724_){
_start:
{
lean_object* v_ks_725_; lean_object* v_vs_726_; lean_object* v___x_728_; uint8_t v_isShared_729_; uint8_t v_isSharedCheck_750_; 
v_ks_725_ = lean_ctor_get(v_x_721_, 0);
v_vs_726_ = lean_ctor_get(v_x_721_, 1);
v_isSharedCheck_750_ = !lean_is_exclusive(v_x_721_);
if (v_isSharedCheck_750_ == 0)
{
v___x_728_ = v_x_721_;
v_isShared_729_ = v_isSharedCheck_750_;
goto v_resetjp_727_;
}
else
{
lean_inc(v_vs_726_);
lean_inc(v_ks_725_);
lean_dec(v_x_721_);
v___x_728_ = lean_box(0);
v_isShared_729_ = v_isSharedCheck_750_;
goto v_resetjp_727_;
}
v_resetjp_727_:
{
lean_object* v___x_730_; uint8_t v___x_731_; 
v___x_730_ = lean_array_get_size(v_ks_725_);
v___x_731_ = lean_nat_dec_lt(v_x_722_, v___x_730_);
if (v___x_731_ == 0)
{
lean_object* v___x_732_; lean_object* v___x_733_; lean_object* v___x_735_; 
lean_dec(v_x_722_);
v___x_732_ = lean_array_push(v_ks_725_, v_x_723_);
v___x_733_ = lean_array_push(v_vs_726_, v_x_724_);
if (v_isShared_729_ == 0)
{
lean_ctor_set(v___x_728_, 1, v___x_733_);
lean_ctor_set(v___x_728_, 0, v___x_732_);
v___x_735_ = v___x_728_;
goto v_reusejp_734_;
}
else
{
lean_object* v_reuseFailAlloc_736_; 
v_reuseFailAlloc_736_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_736_, 0, v___x_732_);
lean_ctor_set(v_reuseFailAlloc_736_, 1, v___x_733_);
v___x_735_ = v_reuseFailAlloc_736_;
goto v_reusejp_734_;
}
v_reusejp_734_:
{
return v___x_735_;
}
}
else
{
lean_object* v_k_x27_737_; uint8_t v___x_738_; 
v_k_x27_737_ = lean_array_fget_borrowed(v_ks_725_, v_x_722_);
v___x_738_ = lean_name_eq(v_x_723_, v_k_x27_737_);
if (v___x_738_ == 0)
{
lean_object* v___x_740_; 
if (v_isShared_729_ == 0)
{
v___x_740_ = v___x_728_;
goto v_reusejp_739_;
}
else
{
lean_object* v_reuseFailAlloc_744_; 
v_reuseFailAlloc_744_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_744_, 0, v_ks_725_);
lean_ctor_set(v_reuseFailAlloc_744_, 1, v_vs_726_);
v___x_740_ = v_reuseFailAlloc_744_;
goto v_reusejp_739_;
}
v_reusejp_739_:
{
lean_object* v___x_741_; lean_object* v___x_742_; 
v___x_741_ = lean_unsigned_to_nat(1u);
v___x_742_ = lean_nat_add(v_x_722_, v___x_741_);
lean_dec(v_x_722_);
v_x_721_ = v___x_740_;
v_x_722_ = v___x_742_;
goto _start;
}
}
else
{
lean_object* v___x_745_; lean_object* v___x_746_; lean_object* v___x_748_; 
v___x_745_ = lean_array_fset(v_ks_725_, v_x_722_, v_x_723_);
v___x_746_ = lean_array_fset(v_vs_726_, v_x_722_, v_x_724_);
lean_dec(v_x_722_);
if (v_isShared_729_ == 0)
{
lean_ctor_set(v___x_728_, 1, v___x_746_);
lean_ctor_set(v___x_728_, 0, v___x_745_);
v___x_748_ = v___x_728_;
goto v_reusejp_747_;
}
else
{
lean_object* v_reuseFailAlloc_749_; 
v_reuseFailAlloc_749_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_749_, 0, v___x_745_);
lean_ctor_set(v_reuseFailAlloc_749_, 1, v___x_746_);
v___x_748_ = v_reuseFailAlloc_749_;
goto v_reusejp_747_;
}
v_reusejp_747_:
{
return v___x_748_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7_spec__9___redArg(lean_object* v_n_751_, lean_object* v_k_752_, lean_object* v_v_753_){
_start:
{
lean_object* v___x_754_; lean_object* v___x_755_; 
v___x_754_ = lean_unsigned_to_nat(0u);
v___x_755_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7_spec__9_spec__10___redArg(v_n_751_, v___x_754_, v_k_752_, v_v_753_);
return v___x_755_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7___redArg___closed__0(void){
_start:
{
lean_object* v___x_756_; 
v___x_756_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_756_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7___redArg(lean_object* v_x_757_, size_t v_x_758_, size_t v_x_759_, lean_object* v_x_760_, lean_object* v_x_761_){
_start:
{
if (lean_ptr_tag(v_x_757_) == 0)
{
lean_object* v_es_762_; size_t v___x_763_; size_t v___x_764_; lean_object* v_j_765_; lean_object* v___x_766_; uint8_t v___x_767_; 
v_es_762_ = lean_ctor_get(v_x_757_, 0);
v___x_763_ = ((size_t)31ULL);
v___x_764_ = lean_usize_land(v_x_758_, v___x_763_);
v_j_765_ = lean_usize_to_nat(v___x_764_);
v___x_766_ = lean_array_get_size(v_es_762_);
v___x_767_ = lean_nat_dec_lt(v_j_765_, v___x_766_);
if (v___x_767_ == 0)
{
lean_dec(v_j_765_);
lean_dec(v_x_761_);
lean_dec(v_x_760_);
return v_x_757_;
}
else
{
lean_object* v___x_769_; uint8_t v_isShared_770_; uint8_t v_isSharedCheck_807_; 
lean_inc_ref(v_es_762_);
v_isSharedCheck_807_ = !lean_is_exclusive(v_x_757_);
if (v_isSharedCheck_807_ == 0)
{
lean_object* v_unused_808_; 
v_unused_808_ = lean_ctor_get(v_x_757_, 0);
lean_dec(v_unused_808_);
v___x_769_ = v_x_757_;
v_isShared_770_ = v_isSharedCheck_807_;
goto v_resetjp_768_;
}
else
{
lean_dec(v_x_757_);
v___x_769_ = lean_box(0);
v_isShared_770_ = v_isSharedCheck_807_;
goto v_resetjp_768_;
}
v_resetjp_768_:
{
lean_object* v_xs_771_; lean_object* v_v_772_; lean_object* v___x_773_; lean_object* v_xs_x27_774_; lean_object* v___y_776_; 
v_xs_771_ = lean_ensure_exclusive_array(v_es_762_);
v_v_772_ = lean_array_fget_borrowed(v_xs_771_, v_j_765_);
v___x_773_ = lean_box(0);
v_xs_x27_774_ = lean_array_fset_exclusive_no_dec(v_xs_771_, v_j_765_, v___x_773_);
switch(lean_obj_tag(v_v_772_))
{
case 0:
{
lean_object* v_key_781_; lean_object* v_val_782_; lean_object* v___x_784_; uint8_t v_isShared_785_; uint8_t v_isSharedCheck_792_; 
v_key_781_ = lean_ctor_get(v_v_772_, 0);
v_val_782_ = lean_ctor_get(v_v_772_, 1);
v_isSharedCheck_792_ = !lean_is_exclusive(v_v_772_);
if (v_isSharedCheck_792_ == 0)
{
v___x_784_ = v_v_772_;
v_isShared_785_ = v_isSharedCheck_792_;
goto v_resetjp_783_;
}
else
{
lean_inc(v_val_782_);
lean_inc(v_key_781_);
lean_dec(v_v_772_);
v___x_784_ = lean_box(0);
v_isShared_785_ = v_isSharedCheck_792_;
goto v_resetjp_783_;
}
v_resetjp_783_:
{
uint8_t v___x_786_; 
v___x_786_ = lean_name_eq(v_x_760_, v_key_781_);
if (v___x_786_ == 0)
{
lean_object* v___x_787_; lean_object* v___x_788_; 
lean_del_object(v___x_784_);
v___x_787_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_781_, v_val_782_, v_x_760_, v_x_761_);
v___x_788_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_788_, 0, v___x_787_);
v___y_776_ = v___x_788_;
goto v___jp_775_;
}
else
{
lean_object* v___x_790_; 
lean_dec(v_val_782_);
lean_dec(v_key_781_);
if (v_isShared_785_ == 0)
{
lean_ctor_set(v___x_784_, 1, v_x_761_);
lean_ctor_set(v___x_784_, 0, v_x_760_);
v___x_790_ = v___x_784_;
goto v_reusejp_789_;
}
else
{
lean_object* v_reuseFailAlloc_791_; 
v_reuseFailAlloc_791_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_791_, 0, v_x_760_);
lean_ctor_set(v_reuseFailAlloc_791_, 1, v_x_761_);
v___x_790_ = v_reuseFailAlloc_791_;
goto v_reusejp_789_;
}
v_reusejp_789_:
{
v___y_776_ = v___x_790_;
goto v___jp_775_;
}
}
}
}
case 1:
{
lean_object* v_node_793_; lean_object* v___x_795_; uint8_t v_isShared_796_; uint8_t v_isSharedCheck_805_; 
v_node_793_ = lean_ctor_get(v_v_772_, 0);
v_isSharedCheck_805_ = !lean_is_exclusive(v_v_772_);
if (v_isSharedCheck_805_ == 0)
{
v___x_795_ = v_v_772_;
v_isShared_796_ = v_isSharedCheck_805_;
goto v_resetjp_794_;
}
else
{
lean_inc(v_node_793_);
lean_dec(v_v_772_);
v___x_795_ = lean_box(0);
v_isShared_796_ = v_isSharedCheck_805_;
goto v_resetjp_794_;
}
v_resetjp_794_:
{
size_t v___x_797_; size_t v___x_798_; size_t v___x_799_; size_t v___x_800_; lean_object* v___x_801_; lean_object* v___x_803_; 
v___x_797_ = ((size_t)5ULL);
v___x_798_ = lean_usize_shift_right(v_x_758_, v___x_797_);
v___x_799_ = ((size_t)1ULL);
v___x_800_ = lean_usize_add(v_x_759_, v___x_799_);
v___x_801_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7___redArg(v_node_793_, v___x_798_, v___x_800_, v_x_760_, v_x_761_);
if (v_isShared_796_ == 0)
{
lean_ctor_set(v___x_795_, 0, v___x_801_);
v___x_803_ = v___x_795_;
goto v_reusejp_802_;
}
else
{
lean_object* v_reuseFailAlloc_804_; 
v_reuseFailAlloc_804_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_804_, 0, v___x_801_);
v___x_803_ = v_reuseFailAlloc_804_;
goto v_reusejp_802_;
}
v_reusejp_802_:
{
v___y_776_ = v___x_803_;
goto v___jp_775_;
}
}
}
default: 
{
lean_object* v___x_806_; 
v___x_806_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_806_, 0, v_x_760_);
lean_ctor_set(v___x_806_, 1, v_x_761_);
v___y_776_ = v___x_806_;
goto v___jp_775_;
}
}
v___jp_775_:
{
lean_object* v___x_777_; lean_object* v___x_779_; 
v___x_777_ = lean_array_fset(v_xs_x27_774_, v_j_765_, v___y_776_);
lean_dec(v_j_765_);
if (v_isShared_770_ == 0)
{
lean_ctor_set(v___x_769_, 0, v___x_777_);
v___x_779_ = v___x_769_;
goto v_reusejp_778_;
}
else
{
lean_object* v_reuseFailAlloc_780_; 
v_reuseFailAlloc_780_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_780_, 0, v___x_777_);
v___x_779_ = v_reuseFailAlloc_780_;
goto v_reusejp_778_;
}
v_reusejp_778_:
{
return v___x_779_;
}
}
}
}
}
else
{
lean_object* v_ks_809_; lean_object* v_vs_810_; lean_object* v___x_812_; uint8_t v_isShared_813_; uint8_t v_isSharedCheck_828_; 
v_ks_809_ = lean_ctor_get(v_x_757_, 0);
v_vs_810_ = lean_ctor_get(v_x_757_, 1);
v_isSharedCheck_828_ = !lean_is_exclusive(v_x_757_);
if (v_isSharedCheck_828_ == 0)
{
v___x_812_ = v_x_757_;
v_isShared_813_ = v_isSharedCheck_828_;
goto v_resetjp_811_;
}
else
{
lean_inc(v_vs_810_);
lean_inc(v_ks_809_);
lean_dec(v_x_757_);
v___x_812_ = lean_box(0);
v_isShared_813_ = v_isSharedCheck_828_;
goto v_resetjp_811_;
}
v_resetjp_811_:
{
lean_object* v___x_815_; 
if (v_isShared_813_ == 0)
{
v___x_815_ = v___x_812_;
goto v_reusejp_814_;
}
else
{
lean_object* v_reuseFailAlloc_827_; 
v_reuseFailAlloc_827_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_827_, 0, v_ks_809_);
lean_ctor_set(v_reuseFailAlloc_827_, 1, v_vs_810_);
v___x_815_ = v_reuseFailAlloc_827_;
goto v_reusejp_814_;
}
v_reusejp_814_:
{
lean_object* v_newNode_816_; size_t v___x_817_; uint8_t v___x_818_; 
v_newNode_816_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7_spec__9___redArg(v___x_815_, v_x_760_, v_x_761_);
v___x_817_ = ((size_t)7ULL);
v___x_818_ = lean_usize_dec_le(v___x_817_, v_x_759_);
if (v___x_818_ == 0)
{
lean_object* v___x_819_; lean_object* v___x_820_; uint8_t v___x_821_; 
v___x_819_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_816_);
v___x_820_ = lean_unsigned_to_nat(4u);
v___x_821_ = lean_nat_dec_lt(v___x_819_, v___x_820_);
lean_dec(v___x_819_);
if (v___x_821_ == 0)
{
lean_object* v_ks_822_; lean_object* v_vs_823_; lean_object* v___x_824_; lean_object* v___x_825_; lean_object* v___x_826_; 
v_ks_822_ = lean_ctor_get(v_newNode_816_, 0);
lean_inc_ref(v_ks_822_);
v_vs_823_ = lean_ctor_get(v_newNode_816_, 1);
lean_inc_ref(v_vs_823_);
lean_dec_ref(v_newNode_816_);
v___x_824_ = lean_unsigned_to_nat(0u);
v___x_825_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7___redArg___closed__0);
v___x_826_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7_spec__10___redArg(v_x_759_, v_ks_822_, v_vs_823_, v___x_824_, v___x_825_);
lean_dec_ref(v_vs_823_);
lean_dec_ref(v_ks_822_);
return v___x_826_;
}
else
{
return v_newNode_816_;
}
}
else
{
return v_newNode_816_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7_spec__10___redArg(size_t v_depth_829_, lean_object* v_keys_830_, lean_object* v_vals_831_, lean_object* v_i_832_, lean_object* v_entries_833_){
_start:
{
lean_object* v___x_834_; uint8_t v___x_835_; 
v___x_834_ = lean_array_get_size(v_keys_830_);
v___x_835_ = lean_nat_dec_lt(v_i_832_, v___x_834_);
if (v___x_835_ == 0)
{
lean_dec(v_i_832_);
return v_entries_833_;
}
else
{
lean_object* v_k_836_; lean_object* v_v_837_; uint64_t v___y_839_; 
v_k_836_ = lean_array_fget_borrowed(v_keys_830_, v_i_832_);
v_v_837_ = lean_array_fget_borrowed(v_vals_831_, v_i_832_);
if (lean_obj_tag(v_k_836_) == 0)
{
uint64_t v___x_850_; 
v___x_850_ = 1723ULL;
v___y_839_ = v___x_850_;
goto v___jp_838_;
}
else
{
uint64_t v_hash_851_; 
v_hash_851_ = lean_ctor_get_uint64(v_k_836_, sizeof(void*)*2);
v___y_839_ = v_hash_851_;
goto v___jp_838_;
}
v___jp_838_:
{
size_t v_h_840_; size_t v___x_841_; lean_object* v___x_842_; size_t v___x_843_; size_t v___x_844_; size_t v___x_845_; size_t v_h_846_; lean_object* v___x_847_; lean_object* v___x_848_; 
v_h_840_ = lean_uint64_to_usize(v___y_839_);
v___x_841_ = ((size_t)5ULL);
v___x_842_ = lean_unsigned_to_nat(1u);
v___x_843_ = ((size_t)1ULL);
v___x_844_ = lean_usize_sub(v_depth_829_, v___x_843_);
v___x_845_ = lean_usize_mul(v___x_841_, v___x_844_);
v_h_846_ = lean_usize_shift_right(v_h_840_, v___x_845_);
v___x_847_ = lean_nat_add(v_i_832_, v___x_842_);
lean_dec(v_i_832_);
lean_inc(v_v_837_);
lean_inc(v_k_836_);
v___x_848_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7___redArg(v_entries_833_, v_h_846_, v_depth_829_, v_k_836_, v_v_837_);
v_i_832_ = v___x_847_;
v_entries_833_ = v___x_848_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7_spec__10___redArg___boxed(lean_object* v_depth_852_, lean_object* v_keys_853_, lean_object* v_vals_854_, lean_object* v_i_855_, lean_object* v_entries_856_){
_start:
{
size_t v_depth_boxed_857_; lean_object* v_res_858_; 
v_depth_boxed_857_ = lean_unbox_usize(v_depth_852_);
lean_dec(v_depth_852_);
v_res_858_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7_spec__10___redArg(v_depth_boxed_857_, v_keys_853_, v_vals_854_, v_i_855_, v_entries_856_);
lean_dec_ref(v_vals_854_);
lean_dec_ref(v_keys_853_);
return v_res_858_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7___redArg___boxed(lean_object* v_x_859_, lean_object* v_x_860_, lean_object* v_x_861_, lean_object* v_x_862_, lean_object* v_x_863_){
_start:
{
size_t v_x_1880__boxed_864_; size_t v_x_1881__boxed_865_; lean_object* v_res_866_; 
v_x_1880__boxed_864_ = lean_unbox_usize(v_x_860_);
lean_dec(v_x_860_);
v_x_1881__boxed_865_ = lean_unbox_usize(v_x_861_);
lean_dec(v_x_861_);
v_res_866_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7___redArg(v_x_859_, v_x_1880__boxed_864_, v_x_1881__boxed_865_, v_x_862_, v_x_863_);
return v_res_866_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4___redArg(lean_object* v_x_867_, lean_object* v_x_868_, lean_object* v_x_869_){
_start:
{
uint64_t v___y_871_; 
if (lean_obj_tag(v_x_868_) == 0)
{
uint64_t v___x_875_; 
v___x_875_ = 1723ULL;
v___y_871_ = v___x_875_;
goto v___jp_870_;
}
else
{
uint64_t v_hash_876_; 
v_hash_876_ = lean_ctor_get_uint64(v_x_868_, sizeof(void*)*2);
v___y_871_ = v_hash_876_;
goto v___jp_870_;
}
v___jp_870_:
{
size_t v___x_872_; size_t v___x_873_; lean_object* v___x_874_; 
v___x_872_ = lean_uint64_to_usize(v___y_871_);
v___x_873_ = ((size_t)1ULL);
v___x_874_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7___redArg(v_x_867_, v___x_872_, v___x_873_, v_x_868_, v_x_869_);
return v___x_874_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__4_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(lean_object* v_s_877_, lean_object* v_d_878_){
_start:
{
lean_object* v___x_879_; lean_object* v___x_880_; 
v___x_879_ = l_Lean_IR_Decl_name(v_d_878_);
v___x_880_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4___redArg(v_s_877_, v___x_879_, v_d_878_);
return v___x_880_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_909_; lean_object* v___x_910_; 
v___x_909_ = ((lean_object*)(l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__11_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_));
v___x_910_ = l_Lean_registerSimplePersistentEnvExtension___redArg(v___x_909_);
return v___x_910_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2____boxed(lean_object* v_a_911_){
_start:
{
lean_object* v_res_912_; 
v_res_912_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_();
return v_res_912_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2(lean_object* v_n_913_, lean_object* v_as_914_, lean_object* v_lo_915_, lean_object* v_hi_916_, lean_object* v_w_917_, lean_object* v_hlo_918_, lean_object* v_hhi_919_){
_start:
{
lean_object* v___x_920_; 
v___x_920_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2___redArg(v_n_913_, v_as_914_, v_lo_915_, v_hi_916_);
return v___x_920_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2___boxed(lean_object* v_n_921_, lean_object* v_as_922_, lean_object* v_lo_923_, lean_object* v_hi_924_, lean_object* v_w_925_, lean_object* v_hlo_926_, lean_object* v_hhi_927_){
_start:
{
lean_object* v_res_928_; 
v_res_928_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2(v_n_921_, v_as_922_, v_lo_923_, v_hi_924_, v_w_925_, v_hlo_926_, v_hhi_927_);
lean_dec(v_hi_924_);
lean_dec(v_n_921_);
return v_res_928_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3(lean_object* v_00_u03b2_929_, lean_object* v_x_930_, lean_object* v_x_931_){
_start:
{
uint8_t v___x_932_; 
v___x_932_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3___redArg(v_x_930_, v_x_931_);
return v___x_932_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3___boxed(lean_object* v_00_u03b2_933_, lean_object* v_x_934_, lean_object* v_x_935_){
_start:
{
uint8_t v_res_936_; lean_object* v_r_937_; 
v_res_936_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3(v_00_u03b2_933_, v_x_934_, v_x_935_);
lean_dec(v_x_935_);
lean_dec_ref(v_x_934_);
v_r_937_ = lean_box(v_res_936_);
return v_r_937_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4(lean_object* v_00_u03b2_938_, lean_object* v_x_939_, lean_object* v_x_940_, lean_object* v_x_941_){
_start:
{
lean_object* v___x_942_; 
v___x_942_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4___redArg(v_x_939_, v_x_940_, v_x_941_);
return v___x_942_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2_spec__3(lean_object* v_n_943_, lean_object* v_lo_944_, lean_object* v_hi_945_, lean_object* v_hhi_946_, lean_object* v_pivot_947_, lean_object* v_as_948_, lean_object* v_i_949_, lean_object* v_k_950_, lean_object* v_ilo_951_, lean_object* v_ik_952_, lean_object* v_w_953_){
_start:
{
lean_object* v___x_954_; 
v___x_954_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2_spec__3___redArg(v_hi_945_, v_pivot_947_, v_as_948_, v_i_949_, v_k_950_);
return v___x_954_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2_spec__3___boxed(lean_object* v_n_955_, lean_object* v_lo_956_, lean_object* v_hi_957_, lean_object* v_hhi_958_, lean_object* v_pivot_959_, lean_object* v_as_960_, lean_object* v_i_961_, lean_object* v_k_962_, lean_object* v_ilo_963_, lean_object* v_ik_964_, lean_object* v_w_965_){
_start:
{
lean_object* v_res_966_; 
v_res_966_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2_spec__3(v_n_955_, v_lo_956_, v_hi_957_, v_hhi_958_, v_pivot_959_, v_as_960_, v_i_961_, v_k_962_, v_ilo_963_, v_ik_964_, v_w_965_);
lean_dec_ref(v_pivot_959_);
lean_dec(v_hi_957_);
lean_dec(v_lo_956_);
lean_dec(v_n_955_);
return v_res_966_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__5(lean_object* v_00_u03b2_967_, lean_object* v_x_968_, size_t v_x_969_, lean_object* v_x_970_){
_start:
{
uint8_t v___x_971_; 
v___x_971_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__5___redArg(v_x_968_, v_x_969_, v_x_970_);
return v___x_971_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__5___boxed(lean_object* v_00_u03b2_972_, lean_object* v_x_973_, lean_object* v_x_974_, lean_object* v_x_975_){
_start:
{
size_t v_x_2167__boxed_976_; uint8_t v_res_977_; lean_object* v_r_978_; 
v_x_2167__boxed_976_ = lean_unbox_usize(v_x_974_);
lean_dec(v_x_974_);
v_res_977_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__5(v_00_u03b2_972_, v_x_973_, v_x_2167__boxed_976_, v_x_975_);
lean_dec(v_x_975_);
lean_dec_ref(v_x_973_);
v_r_978_ = lean_box(v_res_977_);
return v_r_978_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7(lean_object* v_00_u03b2_979_, lean_object* v_x_980_, size_t v_x_981_, size_t v_x_982_, lean_object* v_x_983_, lean_object* v_x_984_){
_start:
{
lean_object* v___x_985_; 
v___x_985_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7___redArg(v_x_980_, v_x_981_, v_x_982_, v_x_983_, v_x_984_);
return v___x_985_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7___boxed(lean_object* v_00_u03b2_986_, lean_object* v_x_987_, lean_object* v_x_988_, lean_object* v_x_989_, lean_object* v_x_990_, lean_object* v_x_991_){
_start:
{
size_t v_x_2178__boxed_992_; size_t v_x_2179__boxed_993_; lean_object* v_res_994_; 
v_x_2178__boxed_992_ = lean_unbox_usize(v_x_988_);
lean_dec(v_x_988_);
v_x_2179__boxed_993_ = lean_unbox_usize(v_x_989_);
lean_dec(v_x_989_);
v_res_994_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7(v_00_u03b2_986_, v_x_987_, v_x_2178__boxed_992_, v_x_2179__boxed_993_, v_x_990_, v_x_991_);
return v_res_994_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__5_spec__6(lean_object* v_00_u03b2_995_, lean_object* v_keys_996_, lean_object* v_vals_997_, lean_object* v_heq_998_, lean_object* v_i_999_, lean_object* v_k_1000_){
_start:
{
uint8_t v___x_1001_; 
v___x_1001_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__5_spec__6___redArg(v_keys_996_, v_i_999_, v_k_1000_);
return v___x_1001_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__5_spec__6___boxed(lean_object* v_00_u03b2_1002_, lean_object* v_keys_1003_, lean_object* v_vals_1004_, lean_object* v_heq_1005_, lean_object* v_i_1006_, lean_object* v_k_1007_){
_start:
{
uint8_t v_res_1008_; lean_object* v_r_1009_; 
v_res_1008_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__5_spec__6(v_00_u03b2_1002_, v_keys_1003_, v_vals_1004_, v_heq_1005_, v_i_1006_, v_k_1007_);
lean_dec(v_k_1007_);
lean_dec_ref(v_vals_1004_);
lean_dec_ref(v_keys_1003_);
v_r_1009_ = lean_box(v_res_1008_);
return v_r_1009_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7_spec__9(lean_object* v_00_u03b2_1010_, lean_object* v_n_1011_, lean_object* v_k_1012_, lean_object* v_v_1013_){
_start:
{
lean_object* v___x_1014_; 
v___x_1014_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7_spec__9___redArg(v_n_1011_, v_k_1012_, v_v_1013_);
return v___x_1014_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7_spec__10(lean_object* v_00_u03b2_1015_, size_t v_depth_1016_, lean_object* v_keys_1017_, lean_object* v_vals_1018_, lean_object* v_heq_1019_, lean_object* v_i_1020_, lean_object* v_entries_1021_){
_start:
{
lean_object* v___x_1022_; 
v___x_1022_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7_spec__10___redArg(v_depth_1016_, v_keys_1017_, v_vals_1018_, v_i_1020_, v_entries_1021_);
return v___x_1022_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7_spec__10___boxed(lean_object* v_00_u03b2_1023_, lean_object* v_depth_1024_, lean_object* v_keys_1025_, lean_object* v_vals_1026_, lean_object* v_heq_1027_, lean_object* v_i_1028_, lean_object* v_entries_1029_){
_start:
{
size_t v_depth_boxed_1030_; lean_object* v_res_1031_; 
v_depth_boxed_1030_ = lean_unbox_usize(v_depth_1024_);
lean_dec(v_depth_1024_);
v_res_1031_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7_spec__10(v_00_u03b2_1023_, v_depth_boxed_1030_, v_keys_1025_, v_vals_1026_, v_heq_1027_, v_i_1028_, v_entries_1029_);
lean_dec_ref(v_vals_1026_);
lean_dec_ref(v_keys_1025_);
return v_res_1031_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7_spec__9_spec__10(lean_object* v_00_u03b2_1032_, lean_object* v_x_1033_, lean_object* v_x_1034_, lean_object* v_x_1035_, lean_object* v_x_1036_){
_start:
{
lean_object* v___x_1037_; 
v___x_1037_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7_spec__9_spec__10___redArg(v_x_1033_, v_x_1034_, v_x_1035_, v_x_1036_);
return v___x_1037_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__0_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_(lean_object* v_s_1038_, lean_object* v_x_1039_){
_start:
{
lean_object* v_fst_1040_; lean_object* v_snd_1041_; lean_object* v___x_1042_; 
v_fst_1040_ = lean_ctor_get(v_x_1039_, 0);
lean_inc(v_fst_1040_);
v_snd_1041_ = lean_ctor_get(v_x_1039_, 1);
lean_inc(v_snd_1041_);
lean_dec_ref(v_x_1039_);
v___x_1042_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_fst_1040_, v_snd_1041_, v_s_1038_);
return v___x_1042_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__1_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_(lean_object* v_x_1043_){
_start:
{
lean_object* v___x_1044_; 
v___x_1044_ = lean_box(1);
return v___x_1044_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__1_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2____boxed(lean_object* v_x_1045_){
_start:
{
lean_object* v_res_1046_; 
v_res_1046_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__1_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_(v_x_1045_);
lean_dec_ref(v_x_1045_);
return v_res_1046_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__2_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_(lean_object* v_es_1047_){
_start:
{
lean_object* v___x_1048_; 
v___x_1048_ = lean_array_mk(v_es_1047_);
return v___x_1048_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0_spec__0___redArg(lean_object* v_hi_1049_, lean_object* v_pivot_1050_, lean_object* v_as_1051_, lean_object* v_i_1052_, lean_object* v_k_1053_){
_start:
{
uint8_t v___x_1054_; 
v___x_1054_ = lean_nat_dec_lt(v_k_1053_, v_hi_1049_);
if (v___x_1054_ == 0)
{
lean_object* v___x_1055_; lean_object* v___x_1056_; 
lean_dec(v_k_1053_);
v___x_1055_ = lean_array_fswap(v_as_1051_, v_i_1052_, v_hi_1049_);
v___x_1056_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1056_, 0, v_i_1052_);
lean_ctor_set(v___x_1056_, 1, v___x_1055_);
return v___x_1056_;
}
else
{
lean_object* v___x_1057_; lean_object* v_fst_1058_; lean_object* v_fst_1059_; uint8_t v___x_1060_; 
v___x_1057_ = lean_array_fget_borrowed(v_as_1051_, v_k_1053_);
v_fst_1058_ = lean_ctor_get(v___x_1057_, 0);
v_fst_1059_ = lean_ctor_get(v_pivot_1050_, 0);
v___x_1060_ = l_Lean_Name_quickLt(v_fst_1058_, v_fst_1059_);
if (v___x_1060_ == 0)
{
lean_object* v___x_1061_; lean_object* v___x_1062_; 
v___x_1061_ = lean_unsigned_to_nat(1u);
v___x_1062_ = lean_nat_add(v_k_1053_, v___x_1061_);
lean_dec(v_k_1053_);
v_k_1053_ = v___x_1062_;
goto _start;
}
else
{
lean_object* v___x_1064_; lean_object* v___x_1065_; lean_object* v___x_1066_; lean_object* v___x_1067_; 
v___x_1064_ = lean_array_fswap(v_as_1051_, v_i_1052_, v_k_1053_);
v___x_1065_ = lean_unsigned_to_nat(1u);
v___x_1066_ = lean_nat_add(v_i_1052_, v___x_1065_);
lean_dec(v_i_1052_);
v___x_1067_ = lean_nat_add(v_k_1053_, v___x_1065_);
lean_dec(v_k_1053_);
v_as_1051_ = v___x_1064_;
v_i_1052_ = v___x_1066_;
v_k_1053_ = v___x_1067_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0_spec__0___redArg___boxed(lean_object* v_hi_1069_, lean_object* v_pivot_1070_, lean_object* v_as_1071_, lean_object* v_i_1072_, lean_object* v_k_1073_){
_start:
{
lean_object* v_res_1074_; 
v_res_1074_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0_spec__0___redArg(v_hi_1069_, v_pivot_1070_, v_as_1071_, v_i_1072_, v_k_1073_);
lean_dec_ref(v_pivot_1070_);
lean_dec(v_hi_1069_);
return v_res_1074_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0___redArg___lam__0(lean_object* v_a_1075_, lean_object* v_b_1076_){
_start:
{
lean_object* v_fst_1077_; lean_object* v_fst_1078_; uint8_t v___x_1079_; 
v_fst_1077_ = lean_ctor_get(v_a_1075_, 0);
v_fst_1078_ = lean_ctor_get(v_b_1076_, 0);
v___x_1079_ = l_Lean_Name_quickLt(v_fst_1077_, v_fst_1078_);
return v___x_1079_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0___redArg___lam__0___boxed(lean_object* v_a_1080_, lean_object* v_b_1081_){
_start:
{
uint8_t v_res_1082_; lean_object* v_r_1083_; 
v_res_1082_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0___redArg___lam__0(v_a_1080_, v_b_1081_);
lean_dec_ref(v_b_1081_);
lean_dec_ref(v_a_1080_);
v_r_1083_ = lean_box(v_res_1082_);
return v_r_1083_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0___redArg(lean_object* v_n_1084_, lean_object* v_as_1085_, lean_object* v_lo_1086_, lean_object* v_hi_1087_){
_start:
{
lean_object* v___y_1089_; uint8_t v___x_1099_; 
v___x_1099_ = lean_nat_dec_lt(v_lo_1086_, v_hi_1087_);
if (v___x_1099_ == 0)
{
lean_dec(v_lo_1086_);
return v_as_1085_;
}
else
{
lean_object* v___x_1100_; lean_object* v___x_1101_; lean_object* v_mid_1102_; lean_object* v___y_1104_; lean_object* v___y_1110_; lean_object* v___x_1115_; lean_object* v___x_1116_; uint8_t v___x_1117_; 
v___x_1100_ = lean_nat_add(v_lo_1086_, v_hi_1087_);
v___x_1101_ = lean_unsigned_to_nat(1u);
v_mid_1102_ = lean_nat_shiftr(v___x_1100_, v___x_1101_);
lean_dec(v___x_1100_);
v___x_1115_ = lean_array_fget_borrowed(v_as_1085_, v_mid_1102_);
v___x_1116_ = lean_array_fget_borrowed(v_as_1085_, v_lo_1086_);
v___x_1117_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0___redArg___lam__0(v___x_1115_, v___x_1116_);
if (v___x_1117_ == 0)
{
v___y_1110_ = v_as_1085_;
goto v___jp_1109_;
}
else
{
lean_object* v___x_1118_; 
v___x_1118_ = lean_array_fswap(v_as_1085_, v_lo_1086_, v_mid_1102_);
v___y_1110_ = v___x_1118_;
goto v___jp_1109_;
}
v___jp_1103_:
{
lean_object* v___x_1105_; lean_object* v___x_1106_; uint8_t v___x_1107_; 
v___x_1105_ = lean_array_fget_borrowed(v___y_1104_, v_mid_1102_);
v___x_1106_ = lean_array_fget_borrowed(v___y_1104_, v_hi_1087_);
v___x_1107_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0___redArg___lam__0(v___x_1105_, v___x_1106_);
if (v___x_1107_ == 0)
{
lean_dec(v_mid_1102_);
v___y_1089_ = v___y_1104_;
goto v___jp_1088_;
}
else
{
lean_object* v___x_1108_; 
v___x_1108_ = lean_array_fswap(v___y_1104_, v_mid_1102_, v_hi_1087_);
lean_dec(v_mid_1102_);
v___y_1089_ = v___x_1108_;
goto v___jp_1088_;
}
}
v___jp_1109_:
{
lean_object* v___x_1111_; lean_object* v___x_1112_; uint8_t v___x_1113_; 
v___x_1111_ = lean_array_fget_borrowed(v___y_1110_, v_hi_1087_);
v___x_1112_ = lean_array_fget_borrowed(v___y_1110_, v_lo_1086_);
v___x_1113_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0___redArg___lam__0(v___x_1111_, v___x_1112_);
if (v___x_1113_ == 0)
{
v___y_1104_ = v___y_1110_;
goto v___jp_1103_;
}
else
{
lean_object* v___x_1114_; 
v___x_1114_ = lean_array_fswap(v___y_1110_, v_lo_1086_, v_hi_1087_);
v___y_1104_ = v___x_1114_;
goto v___jp_1103_;
}
}
}
v___jp_1088_:
{
lean_object* v_pivot_1090_; lean_object* v___x_1091_; lean_object* v_fst_1092_; lean_object* v_snd_1093_; uint8_t v___x_1094_; 
v_pivot_1090_ = lean_array_fget(v___y_1089_, v_hi_1087_);
lean_inc_n(v_lo_1086_, 2);
v___x_1091_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0_spec__0___redArg(v_hi_1087_, v_pivot_1090_, v___y_1089_, v_lo_1086_, v_lo_1086_);
lean_dec(v_pivot_1090_);
v_fst_1092_ = lean_ctor_get(v___x_1091_, 0);
lean_inc(v_fst_1092_);
v_snd_1093_ = lean_ctor_get(v___x_1091_, 1);
lean_inc(v_snd_1093_);
lean_dec_ref(v___x_1091_);
v___x_1094_ = lean_nat_dec_le(v_hi_1087_, v_fst_1092_);
if (v___x_1094_ == 0)
{
lean_object* v___x_1095_; lean_object* v___x_1096_; lean_object* v___x_1097_; 
v___x_1095_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0___redArg(v_n_1084_, v_snd_1093_, v_lo_1086_, v_fst_1092_);
v___x_1096_ = lean_unsigned_to_nat(1u);
v___x_1097_ = lean_nat_add(v_fst_1092_, v___x_1096_);
lean_dec(v_fst_1092_);
v_as_1085_ = v___x_1095_;
v_lo_1086_ = v___x_1097_;
goto _start;
}
else
{
lean_dec(v_fst_1092_);
lean_dec(v_lo_1086_);
return v_snd_1093_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0___redArg___boxed(lean_object* v_n_1119_, lean_object* v_as_1120_, lean_object* v_lo_1121_, lean_object* v_hi_1122_){
_start:
{
lean_object* v_res_1123_; 
v_res_1123_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0___redArg(v_n_1119_, v_as_1120_, v_lo_1121_, v_hi_1122_);
lean_dec(v_hi_1122_);
lean_dec(v_n_1119_);
return v_res_1123_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__1(lean_object* v_env_1124_, lean_object* v_as_1125_, size_t v_i_1126_, size_t v_stop_1127_, lean_object* v_b_1128_){
_start:
{
lean_object* v___y_1130_; uint8_t v___x_1134_; 
v___x_1134_ = lean_usize_dec_eq(v_i_1126_, v_stop_1127_);
if (v___x_1134_ == 0)
{
lean_object* v___x_1135_; lean_object* v_fst_1136_; uint8_t v___x_1137_; 
v___x_1135_ = lean_array_uget_borrowed(v_as_1125_, v_i_1126_);
v_fst_1136_ = lean_ctor_get(v___x_1135_, 0);
v___x_1137_ = l_Lean_Compiler_LCNF_isDeclPublic(v_env_1124_, v_fst_1136_);
if (v___x_1137_ == 0)
{
v___y_1130_ = v_b_1128_;
goto v___jp_1129_;
}
else
{
lean_object* v___x_1138_; 
lean_inc(v___x_1135_);
v___x_1138_ = lean_array_push(v_b_1128_, v___x_1135_);
v___y_1130_ = v___x_1138_;
goto v___jp_1129_;
}
}
else
{
return v_b_1128_;
}
v___jp_1129_:
{
size_t v___x_1131_; size_t v___x_1132_; 
v___x_1131_ = ((size_t)1ULL);
v___x_1132_ = lean_usize_add(v_i_1126_, v___x_1131_);
v_i_1126_ = v___x_1132_;
v_b_1128_ = v___y_1130_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__1___boxed(lean_object* v_env_1139_, lean_object* v_as_1140_, lean_object* v_i_1141_, lean_object* v_stop_1142_, lean_object* v_b_1143_){
_start:
{
size_t v_i_boxed_1144_; size_t v_stop_boxed_1145_; lean_object* v_res_1146_; 
v_i_boxed_1144_ = lean_unbox_usize(v_i_1141_);
lean_dec(v_i_1141_);
v_stop_boxed_1145_ = lean_unbox_usize(v_stop_1142_);
lean_dec(v_stop_1142_);
v_res_1146_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__1(v_env_1139_, v_as_1140_, v_i_boxed_1144_, v_stop_boxed_1145_, v_b_1143_);
lean_dec_ref(v_as_1140_);
lean_dec_ref(v_env_1139_);
return v_res_1146_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_(lean_object* v_env_1151_, lean_object* v_x_1152_, lean_object* v_entries_1153_){
_start:
{
lean_object* v___y_1155_; lean_object* v___y_1156_; lean_object* v___y_1157_; lean_object* v___y_1158_; lean_object* v___y_1162_; lean_object* v___y_1163_; lean_object* v___y_1164_; lean_object* v___y_1165_; lean_object* v___x_1167_; uint8_t v_isModule_1168_; 
v___x_1167_ = l_Lean_Environment_header(v_env_1151_);
v_isModule_1168_ = lean_ctor_get_uint8(v___x_1167_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_1167_);
if (v_isModule_1168_ == 0)
{
lean_object* v___x_1169_; 
lean_dec(v_entries_1153_);
v___x_1169_ = ((lean_object*)(l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3___closed__1_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_));
return v___x_1169_;
}
else
{
lean_object* v___x_1170_; lean_object* v___x_1171_; lean_object* v___y_1173_; lean_object* v___x_1180_; lean_object* v___x_1181_; uint8_t v___x_1182_; 
v___x_1170_ = lean_array_mk(v_entries_1153_);
v___x_1171_ = lean_unsigned_to_nat(0u);
v___x_1180_ = lean_array_get_size(v___x_1170_);
v___x_1181_ = ((lean_object*)(l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3___closed__0_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_));
v___x_1182_ = lean_nat_dec_lt(v___x_1171_, v___x_1180_);
if (v___x_1182_ == 0)
{
lean_dec_ref(v___x_1170_);
v___y_1173_ = v___x_1181_;
goto v___jp_1172_;
}
else
{
size_t v___x_1183_; size_t v___x_1184_; lean_object* v___x_1185_; 
v___x_1183_ = ((size_t)0ULL);
v___x_1184_ = lean_usize_of_nat(v___x_1180_);
v___x_1185_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__1(v_env_1151_, v___x_1170_, v___x_1183_, v___x_1184_, v___x_1181_);
lean_dec_ref(v___x_1170_);
v___y_1173_ = v___x_1185_;
goto v___jp_1172_;
}
v___jp_1172_:
{
lean_object* v___x_1174_; uint8_t v___x_1175_; 
v___x_1174_ = lean_array_get_size(v___y_1173_);
v___x_1175_ = lean_nat_dec_eq(v___x_1174_, v___x_1171_);
if (v___x_1175_ == 0)
{
lean_object* v___x_1176_; lean_object* v___x_1177_; uint8_t v___x_1178_; 
v___x_1176_ = lean_unsigned_to_nat(1u);
v___x_1177_ = lean_nat_sub(v___x_1174_, v___x_1176_);
v___x_1178_ = lean_nat_dec_le(v___x_1171_, v___x_1177_);
if (v___x_1178_ == 0)
{
lean_inc(v___x_1177_);
v___y_1162_ = v___x_1174_;
v___y_1163_ = v___y_1173_;
v___y_1164_ = v___x_1177_;
v___y_1165_ = v___x_1177_;
goto v___jp_1161_;
}
else
{
v___y_1162_ = v___x_1174_;
v___y_1163_ = v___y_1173_;
v___y_1164_ = v___x_1177_;
v___y_1165_ = v___x_1171_;
goto v___jp_1161_;
}
}
else
{
lean_object* v___x_1179_; 
lean_inc_ref_n(v___y_1173_, 2);
v___x_1179_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1179_, 0, v___y_1173_);
lean_ctor_set(v___x_1179_, 1, v___y_1173_);
lean_ctor_set(v___x_1179_, 2, v___y_1173_);
return v___x_1179_;
}
}
}
v___jp_1154_:
{
lean_object* v___x_1159_; lean_object* v___x_1160_; 
v___x_1159_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0___redArg(v___y_1156_, v___y_1157_, v___y_1155_, v___y_1158_);
lean_dec(v___y_1158_);
lean_dec(v___y_1156_);
lean_inc_ref_n(v___x_1159_, 2);
v___x_1160_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1160_, 0, v___x_1159_);
lean_ctor_set(v___x_1160_, 1, v___x_1159_);
lean_ctor_set(v___x_1160_, 2, v___x_1159_);
return v___x_1160_;
}
v___jp_1161_:
{
uint8_t v___x_1166_; 
v___x_1166_ = lean_nat_dec_le(v___y_1165_, v___y_1164_);
if (v___x_1166_ == 0)
{
lean_dec(v___y_1164_);
lean_inc(v___y_1165_);
v___y_1155_ = v___y_1165_;
v___y_1156_ = v___y_1162_;
v___y_1157_ = v___y_1163_;
v___y_1158_ = v___y_1165_;
goto v___jp_1154_;
}
else
{
v___y_1155_ = v___y_1165_;
v___y_1156_ = v___y_1162_;
v___y_1157_ = v___y_1163_;
v___y_1158_ = v___y_1164_;
goto v___jp_1154_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2____boxed(lean_object* v_env_1186_, lean_object* v_x_1187_, lean_object* v_entries_1188_){
_start:
{
lean_object* v_res_1189_; 
v_res_1189_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_(v_env_1186_, v_x_1187_, v_entries_1188_);
lean_dec(v_x_1187_);
lean_dec_ref(v_env_1186_);
return v_res_1189_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__4_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_(lean_object* v_x1_1190_, lean_object* v_x2_1191_){
_start:
{
lean_object* v_fst_1192_; uint8_t v___x_1193_; 
v_fst_1192_ = lean_ctor_get(v_x2_1191_, 0);
v___x_1193_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(v_fst_1192_, v_x1_1190_);
if (v___x_1193_ == 0)
{
uint8_t v___x_1194_; 
v___x_1194_ = 1;
return v___x_1194_;
}
else
{
uint8_t v___x_1195_; 
v___x_1195_ = 0;
return v___x_1195_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__4_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2____boxed(lean_object* v_x1_1196_, lean_object* v_x2_1197_){
_start:
{
uint8_t v_res_1198_; lean_object* v_r_1199_; 
v_res_1198_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__4_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_(v_x1_1196_, v_x2_1197_);
lean_dec_ref(v_x2_1197_);
lean_dec(v_x1_1196_);
v_r_1199_ = lean_box(v_res_1198_);
return v_r_1199_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_1227_; lean_object* v___x_1228_; 
v___x_1227_ = ((lean_object*)(l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__10_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_));
v___x_1228_ = l_Lean_registerSimplePersistentEnvExtension___redArg(v___x_1227_);
return v___x_1228_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2____boxed(lean_object* v_a_1229_){
_start:
{
lean_object* v_res_1230_; 
v_res_1230_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_();
return v_res_1230_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0(lean_object* v_n_1231_, lean_object* v_as_1232_, lean_object* v_lo_1233_, lean_object* v_hi_1234_, lean_object* v_w_1235_, lean_object* v_hlo_1236_, lean_object* v_hhi_1237_){
_start:
{
lean_object* v___x_1238_; 
v___x_1238_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0___redArg(v_n_1231_, v_as_1232_, v_lo_1233_, v_hi_1234_);
return v___x_1238_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0___boxed(lean_object* v_n_1239_, lean_object* v_as_1240_, lean_object* v_lo_1241_, lean_object* v_hi_1242_, lean_object* v_w_1243_, lean_object* v_hlo_1244_, lean_object* v_hhi_1245_){
_start:
{
lean_object* v_res_1246_; 
v_res_1246_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0(v_n_1239_, v_as_1240_, v_lo_1241_, v_hi_1242_, v_w_1243_, v_hlo_1244_, v_hhi_1245_);
lean_dec(v_hi_1242_);
lean_dec(v_n_1239_);
return v_res_1246_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0_spec__0(lean_object* v_n_1247_, lean_object* v_lo_1248_, lean_object* v_hi_1249_, lean_object* v_hhi_1250_, lean_object* v_pivot_1251_, lean_object* v_as_1252_, lean_object* v_i_1253_, lean_object* v_k_1254_, lean_object* v_ilo_1255_, lean_object* v_ik_1256_, lean_object* v_w_1257_){
_start:
{
lean_object* v___x_1258_; 
v___x_1258_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0_spec__0___redArg(v_hi_1249_, v_pivot_1251_, v_as_1252_, v_i_1253_, v_k_1254_);
return v___x_1258_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object* v_n_1259_, lean_object* v_lo_1260_, lean_object* v_hi_1261_, lean_object* v_hhi_1262_, lean_object* v_pivot_1263_, lean_object* v_as_1264_, lean_object* v_i_1265_, lean_object* v_k_1266_, lean_object* v_ilo_1267_, lean_object* v_ik_1268_, lean_object* v_w_1269_){
_start:
{
lean_object* v_res_1270_; 
v_res_1270_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0_spec__0(v_n_1259_, v_lo_1260_, v_hi_1261_, v_hhi_1262_, v_pivot_1263_, v_as_1264_, v_i_1265_, v_k_1266_, v_ilo_1267_, v_ik_1268_, v_w_1269_);
lean_dec_ref(v_pivot_1263_);
lean_dec(v_hi_1261_);
lean_dec(v_lo_1260_);
lean_dec(v_n_1259_);
return v_res_1270_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_IR_findRecordedSorryDep_x3f_spec__1(lean_object* v_x_1271_, lean_object* v_x_1272_){
_start:
{
if (!lean_is_scalar(v_x_1271_))
{
if (!lean_is_scalar(v_x_1272_))
{
lean_object* v_val_1276_; lean_object* v_val_1277_; uint8_t v___x_1278_; 
v_val_1276_ = lean_ctor_get(v_x_1271_, 0);
v_val_1277_ = lean_ctor_get(v_x_1272_, 0);
v___x_1278_ = lean_nat_dec_eq(v_val_1276_, v_val_1277_);
return v___x_1278_;
}
else
{
uint8_t v___x_1275_; 
v___x_1275_ = 0;
return v___x_1275_;
}
}
else
{
if (!lean_is_scalar(v_x_1272_))
{
uint8_t v___x_1274_; 
v___x_1274_ = 0;
return v___x_1274_;
}
else
{
uint8_t v___x_1273_; 
v___x_1273_ = 1;
return v___x_1273_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_IR_findRecordedSorryDep_x3f_spec__1___boxed(lean_object* v_x_1279_, lean_object* v_x_1280_){
_start:
{
uint8_t v_res_1281_; lean_object* v_r_1282_; 
v_res_1281_ = l_instBEqOption_beq___at___00Lean_IR_findRecordedSorryDep_x3f_spec__1(v_x_1279_, v_x_1280_);
lean_dec(v_x_1280_);
lean_dec(v_x_1279_);
v_r_1282_ = lean_box(v_res_1281_);
return v_r_1282_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_IR_findRecordedSorryDep_x3f_spec__0___redArg(lean_object* v_as_1283_, lean_object* v_k_1284_, lean_object* v_x_1285_, lean_object* v_x_1286_){
_start:
{
lean_object* v___x_1287_; lean_object* v___x_1288_; lean_object* v_m_1289_; lean_object* v_a_1290_; uint8_t v___x_1291_; 
v___x_1287_ = lean_nat_add(v_x_1285_, v_x_1286_);
v___x_1288_ = lean_unsigned_to_nat(1u);
v_m_1289_ = lean_nat_shiftr(v___x_1287_, v___x_1288_);
lean_dec(v___x_1287_);
v_a_1290_ = lean_array_fget_borrowed(v_as_1283_, v_m_1289_);
v___x_1291_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0___redArg___lam__0(v_a_1290_, v_k_1284_);
if (v___x_1291_ == 0)
{
uint8_t v___x_1292_; 
lean_dec(v_x_1286_);
v___x_1292_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0___redArg___lam__0(v_k_1284_, v_a_1290_);
if (v___x_1292_ == 0)
{
lean_object* v___x_1293_; 
lean_dec(v_m_1289_);
lean_dec(v_x_1285_);
lean_inc(v_a_1290_);
v___x_1293_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1293_, 0, v_a_1290_);
return v___x_1293_;
}
else
{
lean_object* v___x_1294_; uint8_t v___x_1295_; 
v___x_1294_ = lean_unsigned_to_nat(0u);
v___x_1295_ = lean_nat_dec_eq(v_m_1289_, v___x_1294_);
if (v___x_1295_ == 0)
{
lean_object* v___x_1296_; uint8_t v___x_1297_; 
v___x_1296_ = lean_nat_sub(v_m_1289_, v___x_1288_);
lean_dec(v_m_1289_);
v___x_1297_ = lean_nat_dec_lt(v___x_1296_, v_x_1285_);
if (v___x_1297_ == 0)
{
v_x_1286_ = v___x_1296_;
goto _start;
}
else
{
lean_object* v___x_1299_; 
lean_dec(v___x_1296_);
lean_dec(v_x_1285_);
v___x_1299_ = lean_box(0);
return v___x_1299_;
}
}
else
{
lean_object* v___x_1300_; 
lean_dec(v_m_1289_);
lean_dec(v_x_1285_);
v___x_1300_ = lean_box(0);
return v___x_1300_;
}
}
}
else
{
uint8_t v___x_1301_; 
lean_dec(v_x_1285_);
v___x_1301_ = lean_nat_dec_lt(v_m_1289_, v_x_1286_);
if (v___x_1301_ == 0)
{
lean_object* v___x_1302_; 
lean_dec(v_m_1289_);
lean_dec(v_x_1286_);
v___x_1302_ = lean_box(0);
return v___x_1302_;
}
else
{
lean_object* v___x_1303_; 
v___x_1303_ = lean_nat_add(v_m_1289_, v___x_1288_);
lean_dec(v_m_1289_);
v_x_1285_ = v___x_1303_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_IR_findRecordedSorryDep_x3f_spec__0___redArg___boxed(lean_object* v_as_1305_, lean_object* v_k_1306_, lean_object* v_x_1307_, lean_object* v_x_1308_){
_start:
{
lean_object* v_res_1309_; 
v_res_1309_ = l_Array_binSearchAux___at___00Lean_IR_findRecordedSorryDep_x3f_spec__0___redArg(v_as_1305_, v_k_1306_, v_x_1307_, v_x_1308_);
lean_dec_ref(v_k_1306_);
lean_dec_ref(v_as_1305_);
return v_res_1309_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findRecordedSorryDep_x3f___lam__0(lean_object* v_declName_1310_, lean_object* v_entries_1311_){
_start:
{
lean_object* v___x_1312_; lean_object* v___x_1313_; lean_object* v___x_1314_; uint8_t v___x_1315_; 
lean_inc(v_declName_1310_);
v___x_1312_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1312_, 0, v_declName_1310_);
lean_ctor_set(v___x_1312_, 1, v_declName_1310_);
v___x_1313_ = lean_unsigned_to_nat(0u);
v___x_1314_ = lean_array_get_size(v_entries_1311_);
v___x_1315_ = lean_nat_dec_lt(v___x_1313_, v___x_1314_);
if (v___x_1315_ == 0)
{
lean_object* v___x_1316_; 
lean_dec_ref_known(v___x_1312_, 2);
v___x_1316_ = lean_box(0);
return v___x_1316_;
}
else
{
lean_object* v___x_1317_; lean_object* v___x_1318_; uint8_t v___x_1319_; 
v___x_1317_ = lean_unsigned_to_nat(1u);
v___x_1318_ = lean_nat_sub(v___x_1314_, v___x_1317_);
v___x_1319_ = lean_nat_dec_le(v___x_1313_, v___x_1318_);
if (v___x_1319_ == 0)
{
lean_object* v___x_1320_; 
lean_dec(v___x_1318_);
lean_dec_ref_known(v___x_1312_, 2);
v___x_1320_ = lean_box(0);
return v___x_1320_;
}
else
{
lean_object* v___x_1321_; 
v___x_1321_ = l_Array_binSearchAux___at___00Lean_IR_findRecordedSorryDep_x3f_spec__0___redArg(v_entries_1311_, v___x_1312_, v___x_1313_, v___x_1318_);
lean_dec_ref_known(v___x_1312_, 2);
if (!lean_is_scalar(v___x_1321_))
{
lean_object* v_val_1323_; lean_object* v___x_1325_; uint8_t v_isShared_1326_; uint8_t v_isSharedCheck_1331_; 
v_val_1323_ = lean_ctor_get(v___x_1321_, 0);
v_isSharedCheck_1331_ = !lean_is_exclusive(v___x_1321_);
if (v_isSharedCheck_1331_ == 0)
{
v___x_1325_ = v___x_1321_;
v_isShared_1326_ = v_isSharedCheck_1331_;
goto v_resetjp_1324_;
}
else
{
lean_inc(v_val_1323_);
lean_dec(v___x_1321_);
v___x_1325_ = lean_box(0);
v_isShared_1326_ = v_isSharedCheck_1331_;
goto v_resetjp_1324_;
}
v_resetjp_1324_:
{
lean_object* v_snd_1327_; lean_object* v___x_1329_; 
v_snd_1327_ = lean_ctor_get(v_val_1323_, 1);
lean_inc(v_snd_1327_);
lean_dec(v_val_1323_);
if (v_isShared_1326_ == 0)
{
lean_ctor_set(v___x_1325_, 0, v_snd_1327_);
v___x_1329_ = v___x_1325_;
goto v_reusejp_1328_;
}
else
{
lean_object* v_reuseFailAlloc_1330_; 
v_reuseFailAlloc_1330_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1330_, 0, v_snd_1327_);
v___x_1329_ = v_reuseFailAlloc_1330_;
goto v_reusejp_1328_;
}
v_reusejp_1328_:
{
return v___x_1329_;
}
}
}
else
{
lean_object* v___x_1322_; 
v___x_1322_ = lean_box(0);
return v___x_1322_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findRecordedSorryDep_x3f___lam__0___boxed(lean_object* v_declName_1332_, lean_object* v_entries_1333_){
_start:
{
lean_object* v_res_1334_; 
v_res_1334_ = l_Lean_IR_findRecordedSorryDep_x3f___lam__0(v_declName_1332_, v_entries_1333_);
lean_dec_ref(v_entries_1333_);
return v_res_1334_;
}
}
static lean_object* _init_l_Lean_IR_findRecordedSorryDep_x3f___closed__0(void){
_start:
{
lean_object* v___x_1335_; lean_object* v___x_1336_; 
v___x_1335_ = lean_box(1);
v___x_1336_ = lean_thunk_pure(v___x_1335_);
return v___x_1336_;
}
}
static lean_object* _init_l_Lean_IR_findRecordedSorryDep_x3f___closed__1(void){
_start:
{
lean_object* v___x_1337_; lean_object* v___x_1338_; lean_object* v___x_1339_; 
v___x_1337_ = lean_obj_once(&l_Lean_IR_findRecordedSorryDep_x3f___closed__0, &l_Lean_IR_findRecordedSorryDep_x3f___closed__0_once, _init_l_Lean_IR_findRecordedSorryDep_x3f___closed__0);
v___x_1338_ = lean_box(0);
v___x_1339_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1339_, 0, v___x_1338_);
lean_ctor_set(v___x_1339_, 1, v___x_1337_);
return v___x_1339_;
}
}
static lean_object* _init_l_Lean_IR_findRecordedSorryDep_x3f___closed__2(void){
_start:
{
lean_object* v___x_1340_; lean_object* v___x_1341_; 
v___x_1340_ = lean_obj_once(&l_Lean_IR_findRecordedSorryDep_x3f___closed__1, &l_Lean_IR_findRecordedSorryDep_x3f___closed__1_once, _init_l_Lean_IR_findRecordedSorryDep_x3f___closed__1);
v___x_1341_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_1340_);
return v___x_1341_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findRecordedSorryDep_x3f(lean_object* v_env_1342_, lean_object* v_declName_1343_, lean_object* v_modIdx_x3f_1344_){
_start:
{
lean_object* v___x_1345_; 
v___x_1345_ = lean_obj_once(&l_Lean_IR_findRecordedSorryDep_x3f___closed__1, &l_Lean_IR_findRecordedSorryDep_x3f___closed__1_once, _init_l_Lean_IR_findRecordedSorryDep_x3f___closed__1);
if (!lean_is_scalar(v_modIdx_x3f_1344_))
{
lean_object* v_val_1357_; lean_object* v___x_1358_; lean_object* v___x_1359_; lean_object* v___x_1360_; 
v_val_1357_ = lean_ctor_get(v_modIdx_x3f_1344_, 0);
v___x_1358_ = l_Lean_IR_sorryDepExt;
v___x_1359_ = l_Lean_PersistentEnvExtension_getModuleIREntries___redArg(v___x_1345_, v___x_1358_, v_env_1342_, v_val_1357_);
lean_inc(v_declName_1343_);
v___x_1360_ = l_Lean_IR_findRecordedSorryDep_x3f___lam__0(v_declName_1343_, v___x_1359_);
lean_dec_ref(v___x_1359_);
if (!lean_is_scalar(v___x_1360_))
{
lean_dec(v_declName_1343_);
return v___x_1360_;
}
else
{
uint8_t v___x_1361_; lean_object* v___x_1362_; lean_object* v___x_1363_; 
v___x_1361_ = 0;
v___x_1362_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_1345_, v___x_1358_, v_env_1342_, v_val_1357_, v___x_1361_);
lean_inc(v_declName_1343_);
v___x_1363_ = l_Lean_IR_findRecordedSorryDep_x3f___lam__0(v_declName_1343_, v___x_1362_);
lean_dec_ref(v___x_1362_);
if (!lean_is_scalar(v___x_1363_))
{
lean_dec(v_declName_1343_);
return v___x_1363_;
}
else
{
lean_object* v___x_1364_; lean_object* v___x_1365_; uint8_t v___x_1366_; 
v___x_1364_ = l_Lean_Environment_mainModule(v_env_1342_);
v___x_1365_ = l_Lean_Environment_getModuleIdx_x3f(v_env_1342_, v___x_1364_);
lean_dec(v___x_1364_);
v___x_1366_ = l_instBEqOption_beq___at___00Lean_IR_findRecordedSorryDep_x3f_spec__1(v___x_1365_, v_modIdx_x3f_1344_);
lean_dec(v___x_1365_);
if (v___x_1366_ == 0)
{
lean_dec(v_declName_1343_);
return v___x_1363_;
}
else
{
lean_object* v_toEnvExtension_1367_; lean_object* v_asyncMode_1368_; lean_object* v___x_1369_; uint8_t v___x_1370_; lean_object* v___x_1371_; lean_object* v___x_1372_; lean_object* v_state_1373_; lean_object* v_snd_1374_; lean_object* v___x_1375_; lean_object* v___x_1376_; 
v_toEnvExtension_1367_ = lean_ctor_get(v___x_1358_, 0);
v_asyncMode_1368_ = lean_ctor_get(v_toEnvExtension_1367_, 2);
v___x_1369_ = lean_box(0);
v___x_1370_ = 0;
v___x_1371_ = lean_obj_once(&l_Lean_IR_findRecordedSorryDep_x3f___closed__2, &l_Lean_IR_findRecordedSorryDep_x3f___closed__2_once, _init_l_Lean_IR_findRecordedSorryDep_x3f___closed__2);
v___x_1372_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1371_, v_toEnvExtension_1367_, v_env_1342_, v_asyncMode_1368_, v___x_1369_, v___x_1370_);
v_state_1373_ = lean_ctor_get(v___x_1372_, 1);
lean_inc(v_state_1373_);
lean_dec(v___x_1372_);
v_snd_1374_ = lean_ctor_get(v_state_1373_, 1);
lean_inc(v_snd_1374_);
lean_dec(v_state_1373_);
v___x_1375_ = lean_thunk_get_own(v_snd_1374_);
lean_dec(v_snd_1374_);
v___x_1376_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___x_1375_, v_declName_1343_);
lean_dec(v_declName_1343_);
lean_dec(v___x_1375_);
return v___x_1376_;
}
}
}
}
else
{
lean_object* v___x_1346_; lean_object* v_toEnvExtension_1347_; lean_object* v_asyncMode_1348_; lean_object* v___x_1349_; uint8_t v___x_1350_; lean_object* v___x_1351_; lean_object* v___x_1352_; lean_object* v_state_1353_; lean_object* v_snd_1354_; lean_object* v___x_1355_; lean_object* v___x_1356_; 
v___x_1346_ = l_Lean_IR_sorryDepExt;
v_toEnvExtension_1347_ = lean_ctor_get(v___x_1346_, 0);
v_asyncMode_1348_ = lean_ctor_get(v_toEnvExtension_1347_, 2);
v___x_1349_ = lean_box(0);
v___x_1350_ = 0;
v___x_1351_ = lean_obj_once(&l_Lean_IR_findRecordedSorryDep_x3f___closed__2, &l_Lean_IR_findRecordedSorryDep_x3f___closed__2_once, _init_l_Lean_IR_findRecordedSorryDep_x3f___closed__2);
v___x_1352_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1351_, v_toEnvExtension_1347_, v_env_1342_, v_asyncMode_1348_, v___x_1349_, v___x_1350_);
v_state_1353_ = lean_ctor_get(v___x_1352_, 1);
lean_inc(v_state_1353_);
lean_dec(v___x_1352_);
v_snd_1354_ = lean_ctor_get(v_state_1353_, 1);
lean_inc(v_snd_1354_);
lean_dec(v_state_1353_);
v___x_1355_ = lean_thunk_get_own(v_snd_1354_);
lean_dec(v_snd_1354_);
v___x_1356_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___x_1355_, v_declName_1343_);
lean_dec(v_declName_1343_);
lean_dec(v___x_1355_);
return v___x_1356_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findRecordedSorryDep_x3f___boxed(lean_object* v_env_1377_, lean_object* v_declName_1378_, lean_object* v_modIdx_x3f_1379_){
_start:
{
lean_object* v_res_1380_; 
v_res_1380_ = l_Lean_IR_findRecordedSorryDep_x3f(v_env_1377_, v_declName_1378_, v_modIdx_x3f_1379_);
lean_dec(v_modIdx_x3f_1379_);
lean_dec_ref(v_env_1377_);
return v_res_1380_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_IR_findRecordedSorryDep_x3f_spec__0(lean_object* v_as_1381_, lean_object* v_k_1382_, lean_object* v_x_1383_, lean_object* v_x_1384_, lean_object* v_x_1385_){
_start:
{
lean_object* v___x_1386_; 
v___x_1386_ = l_Array_binSearchAux___at___00Lean_IR_findRecordedSorryDep_x3f_spec__0___redArg(v_as_1381_, v_k_1382_, v_x_1383_, v_x_1384_);
return v___x_1386_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_IR_findRecordedSorryDep_x3f_spec__0___boxed(lean_object* v_as_1387_, lean_object* v_k_1388_, lean_object* v_x_1389_, lean_object* v_x_1390_, lean_object* v_x_1391_){
_start:
{
lean_object* v_res_1392_; 
v_res_1392_ = l_Array_binSearchAux___at___00Lean_IR_findRecordedSorryDep_x3f_spec__0(v_as_1387_, v_k_1388_, v_x_1389_, v_x_1390_, v_x_1391_);
lean_dec_ref(v_k_1388_);
lean_dec_ref(v_as_1387_);
return v_res_1392_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries_unsafe__1(lean_object* v_irDecls_1393_){
_start:
{
lean_object* v___x_1394_; lean_object* v___x_1395_; uint8_t v___x_1396_; 
v___x_1394_ = lean_array_get_size(v_irDecls_1393_);
v___x_1395_ = lean_unsigned_to_nat(0u);
v___x_1396_ = lean_nat_dec_eq(v___x_1394_, v___x_1395_);
if (v___x_1396_ == 0)
{
lean_object* v___x_1397_; lean_object* v___x_1398_; lean_object* v___x_1399_; lean_object* v___y_1401_; uint8_t v___x_1405_; 
v___x_1397_ = ((lean_object*)(l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_sortDecls___closed__0));
v___x_1398_ = lean_unsigned_to_nat(1u);
v___x_1399_ = lean_nat_sub(v___x_1394_, v___x_1398_);
v___x_1405_ = lean_nat_dec_le(v___x_1395_, v___x_1399_);
if (v___x_1405_ == 0)
{
lean_inc(v___x_1399_);
v___y_1401_ = v___x_1399_;
goto v___jp_1400_;
}
else
{
v___y_1401_ = v___x_1395_;
goto v___jp_1400_;
}
v___jp_1400_:
{
uint8_t v___x_1402_; 
v___x_1402_ = lean_nat_dec_le(v___y_1401_, v___x_1399_);
if (v___x_1402_ == 0)
{
lean_object* v___x_1403_; 
lean_dec(v___x_1399_);
lean_inc(v___y_1401_);
v___x_1403_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___x_1397_, v___x_1394_, v_irDecls_1393_, v___y_1401_, v___y_1401_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_1401_);
return v___x_1403_;
}
else
{
lean_object* v___x_1404_; 
v___x_1404_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___x_1397_, v___x_1394_, v_irDecls_1393_, v___y_1401_, v___x_1399_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___x_1399_);
return v___x_1404_;
}
}
}
else
{
return v_irDecls_1393_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries_unsafe__4(lean_object* v_initDecls_1406_){
_start:
{
lean_inc_ref(v_initDecls_1406_);
return v_initDecls_1406_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries_unsafe__4___boxed(lean_object* v_initDecls_1407_){
_start:
{
lean_object* v_res_1408_; 
v_res_1408_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries_unsafe__4(v_initDecls_1407_);
lean_dec_ref(v_initDecls_1407_);
return v_res_1408_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries_unsafe__7(lean_object* v_modPkg_1409_){
_start:
{
lean_inc_ref(v_modPkg_1409_);
return v_modPkg_1409_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries_unsafe__7___boxed(lean_object* v_modPkg_1410_){
_start:
{
lean_object* v_res_1411_; 
v_res_1411_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries_unsafe__7(v_modPkg_1410_);
lean_dec_ref(v_modPkg_1410_);
return v_res_1411_;
}
}
static lean_object* _init_l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0(void){
_start:
{
lean_object* v___x_1412_; 
v___x_1412_ = l_Lean_PersistentHashMap_instInhabited___redArg();
return v___x_1412_;
}
}
static lean_object* _init_l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__2(void){
_start:
{
lean_object* v___x_1416_; lean_object* v___x_1417_; 
v___x_1416_ = ((lean_object*)(l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__1));
v___x_1417_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_1416_);
return v___x_1417_;
}
}
static lean_object* _init_l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__3(void){
_start:
{
lean_object* v___x_1418_; lean_object* v___x_1419_; 
v___x_1418_ = lean_box(0);
v___x_1419_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_1418_);
return v___x_1419_;
}
}
LEAN_EXPORT lean_object* lean_ir_export_entries(lean_object* v_env_1420_){
_start:
{
lean_object* v___x_1421_; lean_object* v_toEnvExtension_1422_; lean_object* v_name_1423_; lean_object* v_asyncMode_1424_; lean_object* v___x_1425_; lean_object* v___y_1427_; lean_object* v___x_1473_; lean_object* v___x_1474_; lean_object* v___x_1475_; lean_object* v_irDecls_1476_; lean_object* v___x_1477_; lean_object* v___y_1479_; lean_object* v___y_1480_; uint8_t v___x_1482_; 
v___x_1421_ = l_Lean_IR_declMapExt;
v_toEnvExtension_1422_ = lean_ctor_get(v___x_1421_, 0);
v_name_1423_ = lean_ctor_get(v___x_1421_, 1);
v_asyncMode_1424_ = lean_ctor_get(v_toEnvExtension_1422_, 2);
v___x_1425_ = lean_obj_once(&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0, &l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0_once, _init_l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0);
v___x_1473_ = lean_unsigned_to_nat(0u);
v___x_1474_ = ((lean_object*)(l_Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0___closed__0));
v___x_1475_ = l_Lean_SimplePersistentEnvExtension_getEntries___redArg(v___x_1425_, v___x_1421_, v_env_1420_, v_asyncMode_1424_);
v_irDecls_1476_ = l_List_foldl___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__1(v___x_1474_, v___x_1475_);
v___x_1477_ = lean_array_get_size(v_irDecls_1476_);
v___x_1482_ = lean_nat_dec_eq(v___x_1477_, v___x_1473_);
if (v___x_1482_ == 0)
{
lean_object* v___x_1483_; lean_object* v___x_1484_; lean_object* v___y_1486_; uint8_t v___x_1488_; 
v___x_1483_ = lean_unsigned_to_nat(1u);
v___x_1484_ = lean_nat_sub(v___x_1477_, v___x_1483_);
v___x_1488_ = lean_nat_dec_le(v___x_1473_, v___x_1484_);
if (v___x_1488_ == 0)
{
lean_inc(v___x_1484_);
v___y_1486_ = v___x_1484_;
goto v___jp_1485_;
}
else
{
v___y_1486_ = v___x_1473_;
goto v___jp_1485_;
}
v___jp_1485_:
{
uint8_t v___x_1487_; 
v___x_1487_ = lean_nat_dec_le(v___y_1486_, v___x_1484_);
if (v___x_1487_ == 0)
{
lean_dec(v___x_1484_);
lean_inc(v___y_1486_);
v___y_1479_ = v___y_1486_;
v___y_1480_ = v___y_1486_;
goto v___jp_1478_;
}
else
{
v___y_1479_ = v___y_1486_;
v___y_1480_ = v___x_1484_;
goto v___jp_1478_;
}
}
}
else
{
v___y_1427_ = v_irDecls_1476_;
goto v___jp_1426_;
}
v___jp_1426_:
{
lean_object* v___x_1428_; lean_object* v_ext_1429_; lean_object* v_toEnvExtension_1430_; lean_object* v_name_1431_; lean_object* v_exportEntriesFn_1432_; lean_object* v_asyncMode_1433_; lean_object* v___x_1434_; uint8_t v___x_1435_; lean_object* v___x_1436_; lean_object* v___x_1437_; lean_object* v_state_1438_; lean_object* v___x_1440_; uint8_t v_isShared_1441_; uint8_t v_isSharedCheck_1471_; 
v___x_1428_ = l_Lean_regularInitAttr;
v_ext_1429_ = lean_ctor_get(v___x_1428_, 1);
v_toEnvExtension_1430_ = lean_ctor_get(v_ext_1429_, 0);
v_name_1431_ = lean_ctor_get(v_ext_1429_, 1);
v_exportEntriesFn_1432_ = lean_ctor_get(v_ext_1429_, 4);
v_asyncMode_1433_ = lean_ctor_get(v_toEnvExtension_1430_, 2);
v___x_1434_ = lean_box(0);
v___x_1435_ = 0;
v___x_1436_ = lean_obj_once(&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__2, &l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__2_once, _init_l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__2);
v___x_1437_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1436_, v_toEnvExtension_1430_, v_env_1420_, v_asyncMode_1433_, v___x_1434_, v___x_1435_);
v_state_1438_ = lean_ctor_get(v___x_1437_, 1);
v_isSharedCheck_1471_ = !lean_is_exclusive(v___x_1437_);
if (v_isSharedCheck_1471_ == 0)
{
lean_object* v_unused_1472_; 
v_unused_1472_ = lean_ctor_get(v___x_1437_, 0);
lean_dec(v_unused_1472_);
v___x_1440_ = v___x_1437_;
v_isShared_1441_ = v_isSharedCheck_1471_;
goto v_resetjp_1439_;
}
else
{
lean_inc(v_state_1438_);
lean_dec(v___x_1437_);
v___x_1440_ = lean_box(0);
v_isShared_1441_ = v_isSharedCheck_1471_;
goto v_resetjp_1439_;
}
v_resetjp_1439_:
{
lean_object* v___x_1442_; lean_object* v_private_1443_; lean_object* v___x_1444_; lean_object* v_toEnvExtension_1445_; lean_object* v_name_1446_; lean_object* v_exportEntriesFn_1447_; lean_object* v_asyncMode_1448_; lean_object* v___x_1449_; lean_object* v___x_1450_; lean_object* v_state_1451_; lean_object* v___x_1453_; uint8_t v_isShared_1454_; uint8_t v_isSharedCheck_1469_; 
lean_inc_ref(v_exportEntriesFn_1432_);
lean_inc_ref(v_env_1420_);
v___x_1442_ = lean_apply_2(v_exportEntriesFn_1432_, v_env_1420_, v_state_1438_);
v_private_1443_ = lean_ctor_get(v___x_1442_, 2);
lean_inc(v_private_1443_);
lean_dec_ref(v___x_1442_);
v___x_1444_ = l___private_Lean_Compiler_ModPkgExt_0__Lean_modPkgExt;
v_toEnvExtension_1445_ = lean_ctor_get(v___x_1444_, 0);
v_name_1446_ = lean_ctor_get(v___x_1444_, 1);
v_exportEntriesFn_1447_ = lean_ctor_get(v___x_1444_, 4);
v_asyncMode_1448_ = lean_ctor_get(v_toEnvExtension_1445_, 2);
v___x_1449_ = lean_obj_once(&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__3, &l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__3_once, _init_l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__3);
v___x_1450_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1449_, v_toEnvExtension_1445_, v_env_1420_, v_asyncMode_1448_, v___x_1434_, v___x_1435_);
v_state_1451_ = lean_ctor_get(v___x_1450_, 1);
v_isSharedCheck_1469_ = !lean_is_exclusive(v___x_1450_);
if (v_isSharedCheck_1469_ == 0)
{
lean_object* v_unused_1470_; 
v_unused_1470_ = lean_ctor_get(v___x_1450_, 0);
lean_dec(v_unused_1470_);
v___x_1453_ = v___x_1450_;
v_isShared_1454_ = v_isSharedCheck_1469_;
goto v_resetjp_1452_;
}
else
{
lean_inc(v_state_1451_);
lean_dec(v___x_1450_);
v___x_1453_ = lean_box(0);
v_isShared_1454_ = v_isSharedCheck_1469_;
goto v_resetjp_1452_;
}
v_resetjp_1452_:
{
lean_object* v___x_1455_; lean_object* v_private_1456_; lean_object* v___x_1458_; 
lean_inc_ref(v_exportEntriesFn_1447_);
v___x_1455_ = lean_apply_2(v_exportEntriesFn_1447_, v_env_1420_, v_state_1451_);
v_private_1456_ = lean_ctor_get(v___x_1455_, 2);
lean_inc(v_private_1456_);
lean_dec_ref(v___x_1455_);
lean_inc(v_name_1423_);
if (v_isShared_1454_ == 0)
{
lean_ctor_set(v___x_1453_, 1, v___y_1427_);
lean_ctor_set(v___x_1453_, 0, v_name_1423_);
v___x_1458_ = v___x_1453_;
goto v_reusejp_1457_;
}
else
{
lean_object* v_reuseFailAlloc_1468_; 
v_reuseFailAlloc_1468_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1468_, 0, v_name_1423_);
lean_ctor_set(v_reuseFailAlloc_1468_, 1, v___y_1427_);
v___x_1458_ = v_reuseFailAlloc_1468_;
goto v_reusejp_1457_;
}
v_reusejp_1457_:
{
lean_object* v___x_1460_; 
lean_inc(v_name_1431_);
if (v_isShared_1441_ == 0)
{
lean_ctor_set(v___x_1440_, 1, v_private_1443_);
lean_ctor_set(v___x_1440_, 0, v_name_1431_);
v___x_1460_ = v___x_1440_;
goto v_reusejp_1459_;
}
else
{
lean_object* v_reuseFailAlloc_1467_; 
v_reuseFailAlloc_1467_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1467_, 0, v_name_1431_);
lean_ctor_set(v_reuseFailAlloc_1467_, 1, v_private_1443_);
v___x_1460_ = v_reuseFailAlloc_1467_;
goto v_reusejp_1459_;
}
v_reusejp_1459_:
{
lean_object* v___x_1461_; lean_object* v___x_1462_; lean_object* v___x_1463_; lean_object* v___x_1464_; lean_object* v___x_1465_; lean_object* v___x_1466_; 
lean_inc(v_name_1446_);
v___x_1461_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1461_, 0, v_name_1446_);
lean_ctor_set(v___x_1461_, 1, v_private_1456_);
v___x_1462_ = lean_unsigned_to_nat(3u);
v___x_1463_ = lean_mk_empty_array_with_capacity(v___x_1462_);
v___x_1464_ = lean_array_push(v___x_1463_, v___x_1458_);
v___x_1465_ = lean_array_push(v___x_1464_, v___x_1460_);
v___x_1466_ = lean_array_push(v___x_1465_, v___x_1461_);
return v___x_1466_;
}
}
}
}
}
v___jp_1478_:
{
lean_object* v___x_1481_; 
v___x_1481_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2___redArg(v___x_1477_, v_irDecls_1476_, v___y_1479_, v___y_1480_);
lean_dec(v___y_1480_);
v___y_1427_ = v___x_1481_;
goto v___jp_1426_;
}
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_IR_findEnvDecl_spec__1___redArg(lean_object* v_as_1489_, lean_object* v_k_1490_, lean_object* v_x_1491_, lean_object* v_x_1492_){
_start:
{
lean_object* v___x_1493_; lean_object* v___x_1494_; lean_object* v_m_1495_; lean_object* v_a_1496_; uint8_t v___x_1497_; 
v___x_1493_ = lean_nat_add(v_x_1491_, v_x_1492_);
v___x_1494_ = lean_unsigned_to_nat(1u);
v_m_1495_ = lean_nat_shiftr(v___x_1493_, v___x_1494_);
lean_dec(v___x_1493_);
v_a_1496_ = lean_array_fget_borrowed(v_as_1489_, v_m_1495_);
v___x_1497_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2___redArg___lam__0(v_a_1496_, v_k_1490_);
if (v___x_1497_ == 0)
{
uint8_t v___x_1498_; 
lean_dec(v_x_1492_);
v___x_1498_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2___redArg___lam__0(v_k_1490_, v_a_1496_);
if (v___x_1498_ == 0)
{
lean_object* v___x_1499_; 
lean_dec(v_m_1495_);
lean_dec(v_x_1491_);
lean_inc(v_a_1496_);
v___x_1499_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1499_, 0, v_a_1496_);
return v___x_1499_;
}
else
{
lean_object* v___x_1500_; uint8_t v___x_1501_; 
v___x_1500_ = lean_unsigned_to_nat(0u);
v___x_1501_ = lean_nat_dec_eq(v_m_1495_, v___x_1500_);
if (v___x_1501_ == 0)
{
lean_object* v___x_1502_; uint8_t v___x_1503_; 
v___x_1502_ = lean_nat_sub(v_m_1495_, v___x_1494_);
lean_dec(v_m_1495_);
v___x_1503_ = lean_nat_dec_lt(v___x_1502_, v_x_1491_);
if (v___x_1503_ == 0)
{
v_x_1492_ = v___x_1502_;
goto _start;
}
else
{
lean_object* v___x_1505_; 
lean_dec(v___x_1502_);
lean_dec(v_x_1491_);
v___x_1505_ = lean_box(0);
return v___x_1505_;
}
}
else
{
lean_object* v___x_1506_; 
lean_dec(v_m_1495_);
lean_dec(v_x_1491_);
v___x_1506_ = lean_box(0);
return v___x_1506_;
}
}
}
else
{
uint8_t v___x_1507_; 
lean_dec(v_x_1491_);
v___x_1507_ = lean_nat_dec_lt(v_m_1495_, v_x_1492_);
if (v___x_1507_ == 0)
{
lean_object* v___x_1508_; 
lean_dec(v_m_1495_);
lean_dec(v_x_1492_);
v___x_1508_ = lean_box(0);
return v___x_1508_;
}
else
{
lean_object* v___x_1509_; 
v___x_1509_ = lean_nat_add(v_m_1495_, v___x_1494_);
lean_dec(v_m_1495_);
v_x_1491_ = v___x_1509_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_IR_findEnvDecl_spec__1___redArg___boxed(lean_object* v_as_1511_, lean_object* v_k_1512_, lean_object* v_x_1513_, lean_object* v_x_1514_){
_start:
{
lean_object* v_res_1515_; 
v_res_1515_ = l_Array_binSearchAux___at___00Lean_IR_findEnvDecl_spec__1___redArg(v_as_1511_, v_k_1512_, v_x_1513_, v_x_1514_);
lean_dec_ref(v_k_1512_);
lean_dec_ref(v_as_1511_);
return v_res_1515_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_1516_, lean_object* v_vals_1517_, lean_object* v_i_1518_, lean_object* v_k_1519_){
_start:
{
lean_object* v___x_1520_; uint8_t v___x_1521_; 
v___x_1520_ = lean_array_get_size(v_keys_1516_);
v___x_1521_ = lean_nat_dec_lt(v_i_1518_, v___x_1520_);
if (v___x_1521_ == 0)
{
lean_object* v___x_1522_; 
lean_dec(v_i_1518_);
v___x_1522_ = lean_box(0);
return v___x_1522_;
}
else
{
lean_object* v_k_x27_1523_; uint8_t v___x_1524_; 
v_k_x27_1523_ = lean_array_fget_borrowed(v_keys_1516_, v_i_1518_);
v___x_1524_ = lean_name_eq(v_k_1519_, v_k_x27_1523_);
if (v___x_1524_ == 0)
{
lean_object* v___x_1525_; lean_object* v___x_1526_; 
v___x_1525_ = lean_unsigned_to_nat(1u);
v___x_1526_ = lean_nat_add(v_i_1518_, v___x_1525_);
lean_dec(v_i_1518_);
v_i_1518_ = v___x_1526_;
goto _start;
}
else
{
lean_object* v___x_1528_; lean_object* v___x_1529_; 
v___x_1528_ = lean_array_fget_borrowed(v_vals_1517_, v_i_1518_);
lean_dec(v_i_1518_);
lean_inc(v___x_1528_);
v___x_1529_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1529_, 0, v___x_1528_);
return v___x_1529_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_1530_, lean_object* v_vals_1531_, lean_object* v_i_1532_, lean_object* v_k_1533_){
_start:
{
lean_object* v_res_1534_; 
v_res_1534_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0_spec__1___redArg(v_keys_1530_, v_vals_1531_, v_i_1532_, v_k_1533_);
lean_dec(v_k_1533_);
lean_dec_ref(v_vals_1531_);
lean_dec_ref(v_keys_1530_);
return v_res_1534_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0___redArg(lean_object* v_x_1535_, size_t v_x_1536_, lean_object* v_x_1537_){
_start:
{
if (lean_ptr_tag(v_x_1535_) == 0)
{
lean_object* v_es_1538_; lean_object* v___x_1539_; size_t v___x_1540_; size_t v___x_1541_; lean_object* v_j_1542_; lean_object* v___x_1543_; 
v_es_1538_ = lean_ctor_get(v_x_1535_, 0);
v___x_1539_ = lean_box(2);
v___x_1540_ = ((size_t)31ULL);
v___x_1541_ = lean_usize_land(v_x_1536_, v___x_1540_);
v_j_1542_ = lean_usize_to_nat(v___x_1541_);
v___x_1543_ = lean_array_get_borrowed(v___x_1539_, v_es_1538_, v_j_1542_);
lean_dec(v_j_1542_);
switch(lean_obj_tag(v___x_1543_))
{
case 0:
{
lean_object* v_key_1544_; lean_object* v_val_1545_; uint8_t v___x_1546_; 
v_key_1544_ = lean_ctor_get(v___x_1543_, 0);
v_val_1545_ = lean_ctor_get(v___x_1543_, 1);
v___x_1546_ = lean_name_eq(v_x_1537_, v_key_1544_);
if (v___x_1546_ == 0)
{
lean_object* v___x_1547_; 
v___x_1547_ = lean_box(0);
return v___x_1547_;
}
else
{
lean_object* v___x_1548_; 
lean_inc(v_val_1545_);
v___x_1548_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1548_, 0, v_val_1545_);
return v___x_1548_;
}
}
case 1:
{
lean_object* v_node_1549_; size_t v___x_1550_; size_t v___x_1551_; 
v_node_1549_ = lean_ctor_get(v___x_1543_, 0);
v___x_1550_ = ((size_t)5ULL);
v___x_1551_ = lean_usize_shift_right(v_x_1536_, v___x_1550_);
v_x_1535_ = v_node_1549_;
v_x_1536_ = v___x_1551_;
goto _start;
}
default: 
{
lean_object* v___x_1553_; 
v___x_1553_ = lean_box(0);
return v___x_1553_;
}
}
}
else
{
lean_object* v_ks_1554_; lean_object* v_vs_1555_; lean_object* v___x_1556_; lean_object* v___x_1557_; 
v_ks_1554_ = lean_ctor_get(v_x_1535_, 0);
v_vs_1555_ = lean_ctor_get(v_x_1535_, 1);
v___x_1556_ = lean_unsigned_to_nat(0u);
v___x_1557_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0_spec__1___redArg(v_ks_1554_, v_vs_1555_, v___x_1556_, v_x_1537_);
return v___x_1557_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0___redArg___boxed(lean_object* v_x_1558_, lean_object* v_x_1559_, lean_object* v_x_1560_){
_start:
{
size_t v_x_429__boxed_1561_; lean_object* v_res_1562_; 
v_x_429__boxed_1561_ = lean_unbox_usize(v_x_1559_);
lean_dec(v_x_1559_);
v_res_1562_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0___redArg(v_x_1558_, v_x_429__boxed_1561_, v_x_1560_);
lean_dec(v_x_1560_);
lean_dec_ref(v_x_1558_);
return v_res_1562_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0___redArg(lean_object* v_x_1563_, lean_object* v_x_1564_){
_start:
{
uint64_t v___y_1566_; 
if (lean_obj_tag(v_x_1564_) == 0)
{
uint64_t v___x_1569_; 
v___x_1569_ = 1723ULL;
v___y_1566_ = v___x_1569_;
goto v___jp_1565_;
}
else
{
uint64_t v_hash_1570_; 
v_hash_1570_ = lean_ctor_get_uint64(v_x_1564_, sizeof(void*)*2);
v___y_1566_ = v_hash_1570_;
goto v___jp_1565_;
}
v___jp_1565_:
{
size_t v___x_1567_; lean_object* v___x_1568_; 
v___x_1567_ = lean_uint64_to_usize(v___y_1566_);
v___x_1568_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0___redArg(v_x_1563_, v___x_1567_, v_x_1564_);
return v___x_1568_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0___redArg___boxed(lean_object* v_x_1571_, lean_object* v_x_1572_){
_start:
{
lean_object* v_res_1573_; 
v_res_1573_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0___redArg(v_x_1571_, v_x_1572_);
lean_dec(v_x_1572_);
lean_dec_ref(v_x_1571_);
return v_res_1573_;
}
}
static lean_object* _init_l_Lean_IR_findEnvDecl___closed__0(void){
_start:
{
lean_object* v___x_1574_; lean_object* v___x_1575_; 
v___x_1574_ = lean_obj_once(&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0, &l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0_once, _init_l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0);
v___x_1575_ = lean_thunk_pure(v___x_1574_);
return v___x_1575_;
}
}
static lean_object* _init_l_Lean_IR_findEnvDecl___closed__1(void){
_start:
{
lean_object* v___x_1576_; lean_object* v___x_1577_; lean_object* v___x_1578_; 
v___x_1576_ = lean_obj_once(&l_Lean_IR_findEnvDecl___closed__0, &l_Lean_IR_findEnvDecl___closed__0_once, _init_l_Lean_IR_findEnvDecl___closed__0);
v___x_1577_ = lean_box(0);
v___x_1578_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1578_, 0, v___x_1577_);
lean_ctor_set(v___x_1578_, 1, v___x_1576_);
return v___x_1578_;
}
}
static lean_object* _init_l_Lean_IR_findEnvDecl___closed__2(void){
_start:
{
lean_object* v___x_1579_; lean_object* v___x_1580_; 
v___x_1579_ = lean_obj_once(&l_Lean_IR_findEnvDecl___closed__1, &l_Lean_IR_findEnvDecl___closed__1_once, _init_l_Lean_IR_findEnvDecl___closed__1);
v___x_1580_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_1579_);
return v___x_1580_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findEnvDecl(lean_object* v_env_1581_, lean_object* v_declName_1582_){
_start:
{
lean_object* v___x_1583_; lean_object* v___x_1584_; lean_object* v___x_1585_; lean_object* v___x_1597_; 
v___x_1583_ = lean_box(0);
v___x_1584_ = lean_obj_once(&l_Lean_IR_findEnvDecl___closed__1, &l_Lean_IR_findEnvDecl___closed__1_once, _init_l_Lean_IR_findEnvDecl___closed__1);
v___x_1585_ = l_Lean_IR_declMapExt;
v___x_1597_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1581_, v_declName_1582_);
if (!lean_is_scalar(v___x_1597_))
{
lean_object* v_val_1598_; lean_object* v___x_1612_; lean_object* v___x_1613_; lean_object* v___x_1614_; uint8_t v___x_1615_; 
v_val_1598_ = lean_ctor_get(v___x_1597_, 0);
lean_inc(v_val_1598_);
lean_dec_ref_known(v___x_1597_, 1);
v___x_1612_ = l_Lean_PersistentEnvExtension_getModuleIREntries___redArg(v___x_1584_, v___x_1585_, v_env_1581_, v_val_1598_);
v___x_1613_ = lean_unsigned_to_nat(0u);
v___x_1614_ = lean_array_get_size(v___x_1612_);
v___x_1615_ = lean_nat_dec_lt(v___x_1613_, v___x_1614_);
if (v___x_1615_ == 0)
{
lean_dec_ref(v___x_1612_);
goto v___jp_1599_;
}
else
{
lean_object* v___x_1616_; lean_object* v___x_1617_; uint8_t v___x_1618_; 
v___x_1616_ = lean_unsigned_to_nat(1u);
v___x_1617_ = lean_nat_sub(v___x_1614_, v___x_1616_);
v___x_1618_ = lean_nat_dec_le(v___x_1613_, v___x_1617_);
if (v___x_1618_ == 0)
{
lean_dec(v___x_1617_);
lean_dec_ref(v___x_1612_);
goto v___jp_1599_;
}
else
{
lean_object* v___x_1619_; lean_object* v___x_1620_; lean_object* v_tmpDecl_1621_; lean_object* v___x_1622_; 
v___x_1619_ = ((lean_object*)(l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findAtSorted_x3f___closed__0));
v___x_1620_ = lean_box(0);
lean_inc(v_declName_1582_);
v_tmpDecl_1621_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v_tmpDecl_1621_, 0, v_declName_1582_);
lean_ctor_set(v_tmpDecl_1621_, 1, v___x_1619_);
lean_ctor_set(v_tmpDecl_1621_, 2, v___x_1620_);
lean_ctor_set(v_tmpDecl_1621_, 3, v___x_1583_);
v___x_1622_ = l_Array_binSearchAux___at___00Lean_IR_findEnvDecl_spec__1___redArg(v___x_1612_, v_tmpDecl_1621_, v___x_1613_, v___x_1617_);
lean_dec_ref_known(v_tmpDecl_1621_, 4);
lean_dec_ref(v___x_1612_);
if (!lean_is_scalar(v___x_1622_))
{
lean_dec(v_val_1598_);
lean_dec(v_declName_1582_);
return v___x_1622_;
}
else
{
goto v___jp_1599_;
}
}
}
v___jp_1599_:
{
uint8_t v___x_1600_; lean_object* v___x_1601_; lean_object* v___x_1602_; lean_object* v___x_1603_; uint8_t v___x_1604_; 
v___x_1600_ = 0;
v___x_1601_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_1584_, v___x_1585_, v_env_1581_, v_val_1598_, v___x_1600_);
lean_dec(v_val_1598_);
v___x_1602_ = lean_unsigned_to_nat(0u);
v___x_1603_ = lean_array_get_size(v___x_1601_);
v___x_1604_ = lean_nat_dec_lt(v___x_1602_, v___x_1603_);
if (v___x_1604_ == 0)
{
lean_dec_ref(v___x_1601_);
goto v___jp_1586_;
}
else
{
lean_object* v___x_1605_; lean_object* v___x_1606_; uint8_t v___x_1607_; 
v___x_1605_ = lean_unsigned_to_nat(1u);
v___x_1606_ = lean_nat_sub(v___x_1603_, v___x_1605_);
v___x_1607_ = lean_nat_dec_le(v___x_1602_, v___x_1606_);
if (v___x_1607_ == 0)
{
lean_dec(v___x_1606_);
lean_dec_ref(v___x_1601_);
goto v___jp_1586_;
}
else
{
lean_object* v___x_1608_; lean_object* v___x_1609_; lean_object* v_tmpDecl_1610_; lean_object* v___x_1611_; 
v___x_1608_ = ((lean_object*)(l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findAtSorted_x3f___closed__0));
v___x_1609_ = lean_box(0);
lean_inc(v_declName_1582_);
v_tmpDecl_1610_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v_tmpDecl_1610_, 0, v_declName_1582_);
lean_ctor_set(v_tmpDecl_1610_, 1, v___x_1608_);
lean_ctor_set(v_tmpDecl_1610_, 2, v___x_1609_);
lean_ctor_set(v_tmpDecl_1610_, 3, v___x_1583_);
v___x_1611_ = l_Array_binSearchAux___at___00Lean_IR_findEnvDecl_spec__1___redArg(v___x_1601_, v_tmpDecl_1610_, v___x_1602_, v___x_1606_);
lean_dec_ref_known(v_tmpDecl_1610_, 4);
lean_dec_ref(v___x_1601_);
if (!lean_is_scalar(v___x_1611_))
{
lean_dec(v_declName_1582_);
return v___x_1611_;
}
else
{
goto v___jp_1586_;
}
}
}
}
}
else
{
goto v___jp_1586_;
}
v___jp_1586_:
{
lean_object* v_toEnvExtension_1587_; lean_object* v_asyncMode_1588_; lean_object* v___x_1589_; uint8_t v___x_1590_; lean_object* v___x_1591_; lean_object* v___x_1592_; lean_object* v_state_1593_; lean_object* v_snd_1594_; lean_object* v___x_1595_; lean_object* v___x_1596_; 
v_toEnvExtension_1587_ = lean_ctor_get(v___x_1585_, 0);
v_asyncMode_1588_ = lean_ctor_get(v_toEnvExtension_1587_, 2);
v___x_1589_ = lean_box(0);
v___x_1590_ = 0;
v___x_1591_ = lean_obj_once(&l_Lean_IR_findEnvDecl___closed__2, &l_Lean_IR_findEnvDecl___closed__2_once, _init_l_Lean_IR_findEnvDecl___closed__2);
v___x_1592_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1591_, v_toEnvExtension_1587_, v_env_1581_, v_asyncMode_1588_, v___x_1589_, v___x_1590_);
v_state_1593_ = lean_ctor_get(v___x_1592_, 1);
lean_inc(v_state_1593_);
lean_dec(v___x_1592_);
v_snd_1594_ = lean_ctor_get(v_state_1593_, 1);
lean_inc(v_snd_1594_);
lean_dec(v_state_1593_);
v___x_1595_ = lean_thunk_get_own(v_snd_1594_);
lean_dec(v_snd_1594_);
v___x_1596_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0___redArg(v___x_1595_, v_declName_1582_);
lean_dec(v_declName_1582_);
lean_dec(v___x_1595_);
return v___x_1596_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findEnvDecl___boxed(lean_object* v_env_1623_, lean_object* v_declName_1624_){
_start:
{
lean_object* v_res_1625_; 
v_res_1625_ = l_Lean_IR_findEnvDecl(v_env_1623_, v_declName_1624_);
lean_dec_ref(v_env_1623_);
return v_res_1625_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0(lean_object* v_00_u03b2_1626_, lean_object* v_x_1627_, lean_object* v_x_1628_){
_start:
{
lean_object* v___x_1629_; 
v___x_1629_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0___redArg(v_x_1627_, v_x_1628_);
return v___x_1629_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0___boxed(lean_object* v_00_u03b2_1630_, lean_object* v_x_1631_, lean_object* v_x_1632_){
_start:
{
lean_object* v_res_1633_; 
v_res_1633_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0(v_00_u03b2_1630_, v_x_1631_, v_x_1632_);
lean_dec(v_x_1632_);
lean_dec_ref(v_x_1631_);
return v_res_1633_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_IR_findEnvDecl_spec__1(lean_object* v_as_1634_, lean_object* v_k_1635_, lean_object* v_x_1636_, lean_object* v_x_1637_, lean_object* v_x_1638_){
_start:
{
lean_object* v___x_1639_; 
v___x_1639_ = l_Array_binSearchAux___at___00Lean_IR_findEnvDecl_spec__1___redArg(v_as_1634_, v_k_1635_, v_x_1636_, v_x_1637_);
return v___x_1639_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_IR_findEnvDecl_spec__1___boxed(lean_object* v_as_1640_, lean_object* v_k_1641_, lean_object* v_x_1642_, lean_object* v_x_1643_, lean_object* v_x_1644_){
_start:
{
lean_object* v_res_1645_; 
v_res_1645_ = l_Array_binSearchAux___at___00Lean_IR_findEnvDecl_spec__1(v_as_1640_, v_k_1641_, v_x_1642_, v_x_1643_, v_x_1644_);
lean_dec_ref(v_k_1641_);
lean_dec_ref(v_as_1640_);
return v_res_1645_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0(lean_object* v_00_u03b2_1646_, lean_object* v_x_1647_, size_t v_x_1648_, lean_object* v_x_1649_){
_start:
{
lean_object* v___x_1650_; 
v___x_1650_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0___redArg(v_x_1647_, v_x_1648_, v_x_1649_);
return v___x_1650_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1651_, lean_object* v_x_1652_, lean_object* v_x_1653_, lean_object* v_x_1654_){
_start:
{
size_t v_x_607__boxed_1655_; lean_object* v_res_1656_; 
v_x_607__boxed_1655_ = lean_unbox_usize(v_x_1653_);
lean_dec(v_x_1653_);
v_res_1656_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0(v_00_u03b2_1651_, v_x_1652_, v_x_607__boxed_1655_, v_x_1654_);
lean_dec(v_x_1654_);
lean_dec_ref(v_x_1652_);
return v_res_1656_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1657_, lean_object* v_keys_1658_, lean_object* v_vals_1659_, lean_object* v_heq_1660_, lean_object* v_i_1661_, lean_object* v_k_1662_){
_start:
{
lean_object* v___x_1663_; 
v___x_1663_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0_spec__1___redArg(v_keys_1658_, v_vals_1659_, v_i_1661_, v_k_1662_);
return v___x_1663_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1664_, lean_object* v_keys_1665_, lean_object* v_vals_1666_, lean_object* v_heq_1667_, lean_object* v_i_1668_, lean_object* v_k_1669_){
_start:
{
lean_object* v_res_1670_; 
v_res_1670_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0_spec__1(v_00_u03b2_1664_, v_keys_1665_, v_vals_1666_, v_heq_1667_, v_i_1668_, v_k_1669_);
lean_dec(v_k_1669_);
lean_dec_ref(v_vals_1666_);
lean_dec_ref(v_keys_1665_);
return v_res_1670_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_decodeModIdx(lean_object* v_m_1671_){
_start:
{
lean_object* v___x_1672_; uint8_t v___x_1673_; 
v___x_1672_ = lean_unsigned_to_nat(0u);
v___x_1673_ = lean_nat_dec_eq(v_m_1671_, v___x_1672_);
if (v___x_1673_ == 0)
{
lean_object* v___x_1674_; lean_object* v___x_1675_; lean_object* v___x_1676_; 
v___x_1674_ = lean_unsigned_to_nat(1u);
v___x_1675_ = lean_nat_sub(v_m_1671_, v___x_1674_);
v___x_1676_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1676_, 0, v___x_1675_);
return v___x_1676_;
}
else
{
lean_object* v___x_1677_; 
v___x_1677_ = lean_box(0);
return v___x_1677_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_decodeModIdx___boxed(lean_object* v_m_1678_){
_start:
{
lean_object* v_res_1679_; 
v_res_1679_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_decodeModIdx(v_m_1678_);
lean_dec(v_m_1678_);
return v_res_1679_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findInterpDeclAt(lean_object* v_env_1680_, lean_object* v_modIdx_x3f_1681_, lean_object* v_declName_1682_){
_start:
{
lean_object* v___x_1683_; lean_object* v___x_1684_; 
v___x_1683_ = lean_box(0);
v___x_1684_ = lean_obj_once(&l_Lean_IR_findEnvDecl___closed__1, &l_Lean_IR_findEnvDecl___closed__1_once, _init_l_Lean_IR_findEnvDecl___closed__1);
if (!lean_is_scalar(v_modIdx_x3f_1681_))
{
lean_object* v_val_1696_; lean_object* v___x_1697_; lean_object* v___y_1699_; lean_object* v___x_1712_; lean_object* v___x_1713_; lean_object* v___x_1714_; uint8_t v___x_1715_; 
v_val_1696_ = lean_ctor_get(v_modIdx_x3f_1681_, 0);
v___x_1697_ = l_Lean_IR_declMapExt;
v___x_1712_ = l_Lean_PersistentEnvExtension_getModuleIREntries___redArg(v___x_1684_, v___x_1697_, v_env_1680_, v_val_1696_);
v___x_1713_ = lean_unsigned_to_nat(0u);
v___x_1714_ = lean_array_get_size(v___x_1712_);
v___x_1715_ = lean_nat_dec_lt(v___x_1713_, v___x_1714_);
if (v___x_1715_ == 0)
{
lean_object* v___x_1716_; 
lean_dec_ref(v___x_1712_);
v___x_1716_ = lean_box(0);
v___y_1699_ = v___x_1716_;
goto v___jp_1698_;
}
else
{
lean_object* v___x_1717_; lean_object* v___x_1718_; uint8_t v___x_1719_; 
v___x_1717_ = lean_unsigned_to_nat(1u);
v___x_1718_ = lean_nat_sub(v___x_1714_, v___x_1717_);
v___x_1719_ = lean_nat_dec_le(v___x_1713_, v___x_1718_);
if (v___x_1719_ == 0)
{
lean_object* v___x_1720_; 
lean_dec(v___x_1718_);
lean_dec_ref(v___x_1712_);
v___x_1720_ = lean_box(0);
v___y_1699_ = v___x_1720_;
goto v___jp_1698_;
}
else
{
lean_object* v___x_1721_; lean_object* v___x_1722_; lean_object* v_tmpDecl_1723_; lean_object* v___x_1724_; 
v___x_1721_ = ((lean_object*)(l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findAtSorted_x3f___closed__0));
v___x_1722_ = lean_box(0);
lean_inc(v_declName_1682_);
v_tmpDecl_1723_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v_tmpDecl_1723_, 0, v_declName_1682_);
lean_ctor_set(v_tmpDecl_1723_, 1, v___x_1721_);
lean_ctor_set(v_tmpDecl_1723_, 2, v___x_1722_);
lean_ctor_set(v_tmpDecl_1723_, 3, v___x_1683_);
v___x_1724_ = l_Array_binSearchAux___at___00Lean_IR_findEnvDecl_spec__1___redArg(v___x_1712_, v_tmpDecl_1723_, v___x_1713_, v___x_1718_);
lean_dec_ref_known(v_tmpDecl_1723_, 4);
lean_dec_ref(v___x_1712_);
if (!lean_is_scalar(v___x_1724_))
{
lean_dec(v_declName_1682_);
return v___x_1724_;
}
else
{
v___y_1699_ = v___x_1724_;
goto v___jp_1698_;
}
}
}
v___jp_1698_:
{
uint8_t v___x_1700_; lean_object* v___x_1701_; lean_object* v___x_1702_; lean_object* v___x_1703_; uint8_t v___x_1704_; 
v___x_1700_ = 0;
v___x_1701_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_1684_, v___x_1697_, v_env_1680_, v_val_1696_, v___x_1700_);
v___x_1702_ = lean_unsigned_to_nat(0u);
v___x_1703_ = lean_array_get_size(v___x_1701_);
v___x_1704_ = lean_nat_dec_lt(v___x_1702_, v___x_1703_);
if (v___x_1704_ == 0)
{
lean_dec_ref(v___x_1701_);
lean_dec(v_declName_1682_);
return v___y_1699_;
}
else
{
lean_object* v___x_1705_; lean_object* v___x_1706_; uint8_t v___x_1707_; 
v___x_1705_ = lean_unsigned_to_nat(1u);
v___x_1706_ = lean_nat_sub(v___x_1703_, v___x_1705_);
v___x_1707_ = lean_nat_dec_le(v___x_1702_, v___x_1706_);
if (v___x_1707_ == 0)
{
lean_dec(v___x_1706_);
lean_dec_ref(v___x_1701_);
lean_dec(v_declName_1682_);
return v___y_1699_;
}
else
{
lean_object* v___x_1708_; lean_object* v___x_1709_; lean_object* v_tmpDecl_1710_; lean_object* v___x_1711_; 
lean_dec(v___y_1699_);
v___x_1708_ = ((lean_object*)(l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findAtSorted_x3f___closed__0));
v___x_1709_ = lean_box(0);
v_tmpDecl_1710_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v_tmpDecl_1710_, 0, v_declName_1682_);
lean_ctor_set(v_tmpDecl_1710_, 1, v___x_1708_);
lean_ctor_set(v_tmpDecl_1710_, 2, v___x_1709_);
lean_ctor_set(v_tmpDecl_1710_, 3, v___x_1683_);
v___x_1711_ = l_Array_binSearchAux___at___00Lean_IR_findEnvDecl_spec__1___redArg(v___x_1701_, v_tmpDecl_1710_, v___x_1702_, v___x_1706_);
lean_dec_ref_known(v_tmpDecl_1710_, 4);
lean_dec_ref(v___x_1701_);
return v___x_1711_;
}
}
}
}
else
{
lean_object* v___x_1685_; lean_object* v_toEnvExtension_1686_; lean_object* v_asyncMode_1687_; lean_object* v___x_1688_; uint8_t v___x_1689_; lean_object* v___x_1690_; lean_object* v___x_1691_; lean_object* v_state_1692_; lean_object* v_snd_1693_; lean_object* v___x_1694_; lean_object* v___x_1695_; 
v___x_1685_ = l_Lean_IR_declMapExt;
v_toEnvExtension_1686_ = lean_ctor_get(v___x_1685_, 0);
v_asyncMode_1687_ = lean_ctor_get(v_toEnvExtension_1686_, 2);
v___x_1688_ = lean_box(0);
v___x_1689_ = 0;
v___x_1690_ = lean_obj_once(&l_Lean_IR_findEnvDecl___closed__2, &l_Lean_IR_findEnvDecl___closed__2_once, _init_l_Lean_IR_findEnvDecl___closed__2);
v___x_1691_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1690_, v_toEnvExtension_1686_, v_env_1680_, v_asyncMode_1687_, v___x_1688_, v___x_1689_);
v_state_1692_ = lean_ctor_get(v___x_1691_, 1);
lean_inc(v_state_1692_);
lean_dec(v___x_1691_);
v_snd_1693_ = lean_ctor_get(v_state_1692_, 1);
lean_inc(v_snd_1693_);
lean_dec(v_state_1692_);
v___x_1694_ = lean_thunk_get_own(v_snd_1693_);
lean_dec(v_snd_1693_);
v___x_1695_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0___redArg(v___x_1694_, v_declName_1682_);
lean_dec(v_declName_1682_);
lean_dec(v___x_1694_);
return v___x_1695_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findInterpDeclAt___boxed(lean_object* v_env_1725_, lean_object* v_modIdx_x3f_1726_, lean_object* v_declName_1727_){
_start:
{
lean_object* v_res_1728_; 
v_res_1728_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findInterpDeclAt(v_env_1725_, v_modIdx_x3f_1726_, v_declName_1727_);
lean_dec(v_modIdx_x3f_1726_);
lean_dec_ref(v_env_1725_);
return v_res_1728_;
}
}
LEAN_EXPORT lean_object* lean_ir_find_env_decl(lean_object* v_env_1729_, lean_object* v_declName_1730_){
_start:
{
lean_object* v_modIdx_x3f_1731_; lean_object* v___x_1732_; 
v_modIdx_x3f_1731_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1729_, v_declName_1730_);
lean_inc(v_declName_1730_);
v___x_1732_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findInterpDeclAt(v_env_1729_, v_modIdx_x3f_1731_, v_declName_1730_);
if (!lean_is_scalar(v___x_1732_))
{
if (!lean_is_scalar(v_modIdx_x3f_1731_))
{
lean_object* v_val_1744_; lean_object* v_val_1745_; lean_object* v___x_1747_; uint8_t v_isShared_1748_; uint8_t v_isSharedCheck_1755_; 
v_val_1744_ = lean_ctor_get(v___x_1732_, 0);
lean_inc(v_val_1744_);
lean_dec_ref_known(v___x_1732_, 1);
v_val_1745_ = lean_ctor_get(v_modIdx_x3f_1731_, 0);
v_isSharedCheck_1755_ = !lean_is_exclusive(v_modIdx_x3f_1731_);
if (v_isSharedCheck_1755_ == 0)
{
v___x_1747_ = v_modIdx_x3f_1731_;
v_isShared_1748_ = v_isSharedCheck_1755_;
goto v_resetjp_1746_;
}
else
{
lean_inc(v_val_1745_);
lean_dec(v_modIdx_x3f_1731_);
v___x_1747_ = lean_box(0);
v_isShared_1748_ = v_isSharedCheck_1755_;
goto v_resetjp_1746_;
}
v_resetjp_1746_:
{
lean_object* v___x_1749_; lean_object* v___x_1750_; lean_object* v___x_1751_; lean_object* v___x_1753_; 
v___x_1749_ = lean_unsigned_to_nat(1u);
v___x_1750_ = lean_nat_add(v_val_1745_, v___x_1749_);
lean_dec(v_val_1745_);
v___x_1751_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1751_, 0, v_val_1744_);
lean_ctor_set(v___x_1751_, 1, v___x_1750_);
if (v_isShared_1748_ == 0)
{
lean_ctor_set(v___x_1747_, 0, v___x_1751_);
v___x_1753_ = v___x_1747_;
goto v_reusejp_1752_;
}
else
{
lean_object* v_reuseFailAlloc_1754_; 
v_reuseFailAlloc_1754_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1754_, 0, v___x_1751_);
v___x_1753_ = v_reuseFailAlloc_1754_;
goto v_reusejp_1752_;
}
v_reusejp_1752_:
{
return v___x_1753_;
}
}
}
else
{
lean_object* v_val_1734_; lean_object* v___x_1736_; uint8_t v_isShared_1737_; uint8_t v_isSharedCheck_1743_; 
v_val_1734_ = lean_ctor_get(v___x_1732_, 0);
v_isSharedCheck_1743_ = !lean_is_exclusive(v___x_1732_);
if (v_isSharedCheck_1743_ == 0)
{
v___x_1736_ = v___x_1732_;
v_isShared_1737_ = v_isSharedCheck_1743_;
goto v_resetjp_1735_;
}
else
{
lean_inc(v_val_1734_);
lean_dec(v___x_1732_);
v___x_1736_ = lean_box(0);
v_isShared_1737_ = v_isSharedCheck_1743_;
goto v_resetjp_1735_;
}
v_resetjp_1735_:
{
lean_object* v___x_1738_; lean_object* v___x_1739_; lean_object* v___x_1741_; 
v___x_1738_ = lean_unsigned_to_nat(0u);
v___x_1739_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1739_, 0, v_val_1734_);
lean_ctor_set(v___x_1739_, 1, v___x_1738_);
if (v_isShared_1737_ == 0)
{
lean_ctor_set(v___x_1736_, 0, v___x_1739_);
v___x_1741_ = v___x_1736_;
goto v_reusejp_1740_;
}
else
{
lean_object* v_reuseFailAlloc_1742_; 
v_reuseFailAlloc_1742_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1742_, 0, v___x_1739_);
v___x_1741_ = v_reuseFailAlloc_1742_;
goto v_reusejp_1740_;
}
v_reusejp_1740_:
{
return v___x_1741_;
}
}
}
}
else
{
lean_object* v___x_1733_; 
lean_dec(v_modIdx_x3f_1731_);
v___x_1733_ = lean_box(0);
return v___x_1733_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findInterpDecl___boxed(lean_object* v_env_1756_, lean_object* v_declName_1757_){
_start:
{
lean_object* v_res_1758_; 
v_res_1758_ = lean_ir_find_env_decl(v_env_1756_, v_declName_1757_);
lean_dec(v_declName_1757_);
lean_dec_ref(v_env_1756_);
return v_res_1758_;
}
}
LEAN_EXPORT lean_object* lean_ir_find_env_decl_in(lean_object* v_env_1759_, lean_object* v_mod_1760_, lean_object* v_declName_1761_){
_start:
{
lean_object* v___x_1762_; 
v___x_1762_ = l_Lean_Environment_getModuleIdx_x3f(v_env_1759_, v_mod_1760_);
if (!lean_is_scalar(v___x_1762_))
{
lean_object* v_val_1775_; lean_object* v___x_1776_; 
v_val_1775_ = lean_ctor_get(v___x_1762_, 0);
lean_inc(v_val_1775_);
lean_inc(v_declName_1761_);
v___x_1776_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findInterpDeclAt(v_env_1759_, v___x_1762_, v_declName_1761_);
lean_dec_ref_known(v___x_1762_, 1);
if (!lean_is_scalar(v___x_1776_))
{
lean_object* v_val_1778_; lean_object* v___x_1780_; uint8_t v_isShared_1781_; uint8_t v_isSharedCheck_1788_; 
v_val_1778_ = lean_ctor_get(v___x_1776_, 0);
v_isSharedCheck_1788_ = !lean_is_exclusive(v___x_1776_);
if (v_isSharedCheck_1788_ == 0)
{
v___x_1780_ = v___x_1776_;
v_isShared_1781_ = v_isSharedCheck_1788_;
goto v_resetjp_1779_;
}
else
{
lean_inc(v_val_1778_);
lean_dec(v___x_1776_);
v___x_1780_ = lean_box(0);
v_isShared_1781_ = v_isSharedCheck_1788_;
goto v_resetjp_1779_;
}
v_resetjp_1779_:
{
lean_object* v___x_1782_; lean_object* v___x_1783_; lean_object* v___x_1784_; lean_object* v___x_1786_; 
v___x_1782_ = lean_unsigned_to_nat(1u);
v___x_1783_ = lean_nat_add(v_val_1775_, v___x_1782_);
lean_dec(v_val_1775_);
v___x_1784_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1784_, 0, v_val_1778_);
lean_ctor_set(v___x_1784_, 1, v___x_1783_);
if (v_isShared_1781_ == 0)
{
lean_ctor_set(v___x_1780_, 0, v___x_1784_);
v___x_1786_ = v___x_1780_;
goto v_reusejp_1785_;
}
else
{
lean_object* v_reuseFailAlloc_1787_; 
v_reuseFailAlloc_1787_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1787_, 0, v___x_1784_);
v___x_1786_ = v_reuseFailAlloc_1787_;
goto v_reusejp_1785_;
}
v_reusejp_1785_:
{
return v___x_1786_;
}
}
}
else
{
lean_object* v___x_1777_; 
lean_dec(v_val_1775_);
v___x_1777_ = lean_box(0);
return v___x_1777_;
}
}
else
{
lean_object* v___x_1763_; 
lean_inc(v_declName_1761_);
v___x_1763_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findInterpDeclAt(v_env_1759_, v___x_1762_, v_declName_1761_);
if (!lean_is_scalar(v___x_1763_))
{
lean_object* v_val_1765_; lean_object* v___x_1767_; uint8_t v_isShared_1768_; uint8_t v_isSharedCheck_1774_; 
v_val_1765_ = lean_ctor_get(v___x_1763_, 0);
v_isSharedCheck_1774_ = !lean_is_exclusive(v___x_1763_);
if (v_isSharedCheck_1774_ == 0)
{
v___x_1767_ = v___x_1763_;
v_isShared_1768_ = v_isSharedCheck_1774_;
goto v_resetjp_1766_;
}
else
{
lean_inc(v_val_1765_);
lean_dec(v___x_1763_);
v___x_1767_ = lean_box(0);
v_isShared_1768_ = v_isSharedCheck_1774_;
goto v_resetjp_1766_;
}
v_resetjp_1766_:
{
lean_object* v___x_1769_; lean_object* v___x_1770_; lean_object* v___x_1772_; 
v___x_1769_ = lean_unsigned_to_nat(0u);
v___x_1770_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1770_, 0, v_val_1765_);
lean_ctor_set(v___x_1770_, 1, v___x_1769_);
if (v_isShared_1768_ == 0)
{
lean_ctor_set(v___x_1767_, 0, v___x_1770_);
v___x_1772_ = v___x_1767_;
goto v_reusejp_1771_;
}
else
{
lean_object* v_reuseFailAlloc_1773_; 
v_reuseFailAlloc_1773_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1773_, 0, v___x_1770_);
v___x_1772_ = v_reuseFailAlloc_1773_;
goto v_reusejp_1771_;
}
v_reusejp_1771_:
{
return v___x_1772_;
}
}
}
else
{
lean_object* v___x_1764_; 
v___x_1764_ = lean_box(0);
return v___x_1764_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findInterpDeclIn___boxed(lean_object* v_env_1789_, lean_object* v_mod_1790_, lean_object* v_declName_1791_){
_start:
{
lean_object* v_res_1792_; 
v_res_1792_ = lean_ir_find_env_decl_in(v_env_1789_, v_mod_1790_, v_declName_1791_);
lean_dec(v_declName_1791_);
lean_dec(v_mod_1790_);
lean_dec_ref(v_env_1789_);
return v_res_1792_;
}
}
LEAN_EXPORT lean_object* lean_ir_find_env_decl_boxed_at(lean_object* v_env_1793_, lean_object* v_m_1794_, lean_object* v_declName_1795_){
_start:
{
lean_object* v___x_1796_; lean_object* v___x_1797_; lean_object* v___x_1798_; 
v___x_1796_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_decodeModIdx(v_m_1794_);
lean_inc(v_declName_1795_);
v___x_1797_ = l_Lean_Compiler_LCNF_mkBoxedName(v_declName_1795_);
v___x_1798_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findInterpDeclAt(v_env_1793_, v___x_1796_, v___x_1797_);
lean_dec(v___x_1796_);
return v___x_1798_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findInterpDeclBoxedAt___boxed(lean_object* v_env_1799_, lean_object* v_m_1800_, lean_object* v_declName_1801_){
_start:
{
lean_object* v_res_1802_; 
v_res_1802_ = lean_ir_find_env_decl_boxed_at(v_env_1799_, v_m_1800_, v_declName_1801_);
lean_dec(v_declName_1801_);
lean_dec(v_m_1800_);
lean_dec_ref(v_env_1799_);
return v_res_1802_;
}
}
LEAN_EXPORT lean_object* lean_ir_get_symbol_stem_at(lean_object* v_env_1803_, lean_object* v_m_1804_, lean_object* v_declName_1805_){
_start:
{
lean_object* v___x_1806_; lean_object* v___x_1807_; 
v___x_1806_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_decodeModIdx(v_m_1804_);
v___x_1807_ = l_Lean_getSymbolStem(v_env_1803_, v_declName_1805_, v___x_1806_);
lean_dec(v___x_1806_);
return v___x_1807_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getInterpSymbolStemAt___boxed(lean_object* v_env_1808_, lean_object* v_m_1809_, lean_object* v_declName_1810_){
_start:
{
lean_object* v_res_1811_; 
v_res_1811_ = lean_ir_get_symbol_stem_at(v_env_1808_, v_m_1809_, v_declName_1810_);
lean_dec(v_declName_1810_);
lean_dec(v_m_1809_);
lean_dec_ref(v_env_1808_);
return v_res_1811_;
}
}
LEAN_EXPORT lean_object* lean_ir_get_module_name_at(lean_object* v_env_1812_, lean_object* v_m_1813_){
_start:
{
lean_object* v___x_1814_; 
v___x_1814_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_decodeModIdx(v_m_1813_);
if (!lean_is_scalar(v___x_1814_))
{
lean_object* v_val_1816_; lean_object* v___x_1817_; lean_object* v_moduleNames_1818_; lean_object* v___x_1819_; uint8_t v___x_1820_; 
v_val_1816_ = lean_ctor_get(v___x_1814_, 0);
lean_inc(v_val_1816_);
lean_dec_ref_known(v___x_1814_, 1);
v___x_1817_ = l_Lean_Environment_header(v_env_1812_);
v_moduleNames_1818_ = lean_ctor_get(v___x_1817_, 4);
lean_inc_ref(v_moduleNames_1818_);
lean_dec_ref(v___x_1817_);
v___x_1819_ = lean_array_get_size(v_moduleNames_1818_);
v___x_1820_ = lean_nat_dec_lt(v_val_1816_, v___x_1819_);
if (v___x_1820_ == 0)
{
lean_object* v___x_1821_; 
lean_dec_ref(v_moduleNames_1818_);
lean_dec(v_val_1816_);
v___x_1821_ = lean_box(0);
return v___x_1821_;
}
else
{
lean_object* v___x_1822_; 
v___x_1822_ = lean_array_fget(v_moduleNames_1818_, v_val_1816_);
lean_dec(v_val_1816_);
lean_dec_ref(v_moduleNames_1818_);
return v___x_1822_;
}
}
else
{
lean_object* v___x_1815_; 
v___x_1815_ = lean_box(0);
return v___x_1815_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getModuleNameAt___boxed(lean_object* v_env_1823_, lean_object* v_m_1824_){
_start:
{
lean_object* v_res_1825_; 
v_res_1825_ = lean_ir_get_module_name_at(v_env_1823_, v_m_1824_);
lean_dec(v_m_1824_);
lean_dec_ref(v_env_1823_);
return v_res_1825_;
}
}
LEAN_EXPORT lean_object* lean_ir_get_regular_init_fn_name_at(lean_object* v_env_1826_, lean_object* v_m_1827_, lean_object* v_declName_1828_){
_start:
{
lean_object* v___x_1829_; lean_object* v___x_1830_; lean_object* v___x_1831_; 
v___x_1829_ = l_Lean_regularInitAttr;
v___x_1830_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_decodeModIdx(v_m_1827_);
lean_inc(v_declName_1828_);
v___x_1831_ = l_Lean_getInitFnNameForCore_x3f(v_env_1826_, v___x_1829_, v_declName_1828_, v___x_1830_);
lean_dec(v___x_1830_);
return v___x_1831_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getInterpRegularInitFnNameAt___boxed(lean_object* v_env_1832_, lean_object* v_m_1833_, lean_object* v_declName_1834_){
_start:
{
lean_object* v_res_1835_; 
v_res_1835_ = lean_ir_get_regular_init_fn_name_at(v_env_1832_, v_m_1833_, v_declName_1834_);
lean_dec(v_declName_1834_);
lean_dec(v_m_1833_);
lean_dec_ref(v_env_1832_);
return v_res_1835_;
}
}
LEAN_EXPORT lean_object* lean_ir_get_init_fn_name_at(lean_object* v_env_1836_, lean_object* v_m_1837_, lean_object* v_declName_1838_){
_start:
{
lean_object* v_modIdx_x3f_1839_; lean_object* v___x_1840_; lean_object* v___x_1841_; 
v_modIdx_x3f_1839_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_decodeModIdx(v_m_1837_);
v___x_1840_ = l_Lean_builtinInitAttr;
lean_inc(v_declName_1838_);
v___x_1841_ = l_Lean_getInitFnNameForCore_x3f(v_env_1836_, v___x_1840_, v_declName_1838_, v_modIdx_x3f_1839_);
if (!lean_is_scalar(v___x_1841_))
{
lean_dec(v_modIdx_x3f_1839_);
return v___x_1841_;
}
else
{
lean_object* v___x_1842_; lean_object* v___x_1843_; 
v___x_1842_ = l_Lean_regularInitAttr;
lean_inc(v_declName_1838_);
v___x_1843_ = l_Lean_getInitFnNameForCore_x3f(v_env_1836_, v___x_1842_, v_declName_1838_, v_modIdx_x3f_1839_);
lean_dec(v_modIdx_x3f_1839_);
return v___x_1843_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getInterpInitFnNameAt___boxed(lean_object* v_env_1844_, lean_object* v_m_1845_, lean_object* v_declName_1846_){
_start:
{
lean_object* v_res_1847_; 
v_res_1847_ = lean_ir_get_init_fn_name_at(v_env_1844_, v_m_1845_, v_declName_1846_);
lean_dec(v_declName_1846_);
lean_dec(v_m_1845_);
lean_dec_ref(v_env_1844_);
return v_res_1847_;
}
}
LEAN_EXPORT lean_object* lean_ir_get_export_name_at(lean_object* v_env_1848_, lean_object* v_m_1849_, lean_object* v_declName_1850_){
_start:
{
lean_object* v___x_1851_; lean_object* v___x_1852_; lean_object* v___x_1853_; lean_object* v___x_1854_; 
v___x_1851_ = lean_box(0);
v___x_1852_ = l_Lean_exportAttr;
v___x_1853_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_decodeModIdx(v_m_1849_);
lean_inc(v_declName_1850_);
v___x_1854_ = l_Lean_ParametricAttribute_getParam_x3f___redArg(v___x_1851_, v___x_1852_, v_env_1848_, v_declName_1850_, v___x_1853_);
lean_dec(v___x_1853_);
return v___x_1854_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getInterpExportNameAt___boxed(lean_object* v_env_1855_, lean_object* v_m_1856_, lean_object* v_declName_1857_){
_start:
{
lean_object* v_res_1858_; 
v_res_1858_ = lean_ir_get_export_name_at(v_env_1855_, v_m_1856_, v_declName_1857_);
lean_dec(v_declName_1857_);
lean_dec(v_m_1856_);
lean_dec_ref(v_env_1855_);
return v_res_1858_;
}
}
LEAN_EXPORT lean_object* lean_ir_get_sorry_dep_at(lean_object* v_env_1859_, lean_object* v_m_1860_, lean_object* v_declName_1861_){
_start:
{
lean_object* v___x_1865_; lean_object* v___x_1866_; 
v___x_1865_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_decodeModIdx(v_m_1860_);
lean_inc(v_declName_1861_);
v___x_1866_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findInterpDeclAt(v_env_1859_, v___x_1865_, v_declName_1861_);
lean_dec(v___x_1865_);
if (lean_obj_tag(v___x_1866_) == 1)
{
lean_object* v_val_1867_; 
v_val_1867_ = lean_ctor_get(v___x_1866_, 0);
lean_inc(v_val_1867_);
lean_dec_ref_known(v___x_1866_, 1);
if (lean_obj_tag(v_val_1867_) == 0)
{
lean_object* v_info_1868_; lean_object* v_sorryDep_x3f_1869_; 
v_info_1868_ = lean_ctor_get(v_val_1867_, 4);
lean_inc_ref(v_info_1868_);
lean_dec_ref_known(v_val_1867_, 5);
v_sorryDep_x3f_1869_ = lean_ctor_get(v_info_1868_, 0);
lean_inc(v_sorryDep_x3f_1869_);
lean_dec_ref(v_info_1868_);
if (lean_obj_tag(v_sorryDep_x3f_1869_) == 1)
{
return v_sorryDep_x3f_1869_;
}
else
{
lean_dec(v_sorryDep_x3f_1869_);
goto v___jp_1862_;
}
}
else
{
lean_dec(v_val_1867_);
goto v___jp_1862_;
}
}
else
{
lean_dec(v___x_1866_);
goto v___jp_1862_;
}
v___jp_1862_:
{
lean_object* v___x_1863_; lean_object* v___x_1864_; 
v___x_1863_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_decodeModIdx(v_m_1860_);
lean_inc(v_declName_1861_);
v___x_1864_ = l_Lean_IR_findRecordedSorryDep_x3f(v_env_1859_, v_declName_1861_, v___x_1863_);
lean_dec(v___x_1863_);
return v___x_1864_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getInterpSorryDepAt___boxed(lean_object* v_env_1870_, lean_object* v_m_1871_, lean_object* v_declName_1872_){
_start:
{
lean_object* v_res_1873_; 
v_res_1873_ = lean_ir_get_sorry_dep_at(v_env_1870_, v_m_1871_, v_declName_1872_);
lean_dec(v_declName_1872_);
lean_dec(v_m_1871_);
lean_dec_ref(v_env_1870_);
return v_res_1873_;
}
}
LEAN_EXPORT uint8_t lean_has_compile_error(lean_object* v_env_1874_, lean_object* v_constName_1875_){
_start:
{
lean_object* v___x_1876_; 
v___x_1876_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1874_, v_constName_1875_);
if (!lean_is_scalar(v___x_1876_))
{
uint8_t v___x_1889_; 
lean_dec_ref_known(v___x_1876_, 1);
v___x_1889_ = 0;
return v___x_1889_;
}
else
{
lean_object* v___x_1877_; lean_object* v_toEnvExtension_1878_; lean_object* v_asyncMode_1879_; lean_object* v___x_1880_; uint8_t v___x_1881_; lean_object* v___x_1882_; lean_object* v___x_1883_; lean_object* v_state_1884_; lean_object* v_snd_1885_; lean_object* v___x_1886_; uint8_t v___x_1887_; 
v___x_1877_ = l_Lean_IR_declMapExt;
v_toEnvExtension_1878_ = lean_ctor_get(v___x_1877_, 0);
v_asyncMode_1879_ = lean_ctor_get(v_toEnvExtension_1878_, 2);
v___x_1880_ = lean_box(0);
v___x_1881_ = 0;
v___x_1882_ = lean_obj_once(&l_Lean_IR_findEnvDecl___closed__2, &l_Lean_IR_findEnvDecl___closed__2_once, _init_l_Lean_IR_findEnvDecl___closed__2);
v___x_1883_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1882_, v_toEnvExtension_1878_, v_env_1874_, v_asyncMode_1879_, v___x_1880_, v___x_1881_);
v_state_1884_ = lean_ctor_get(v___x_1883_, 1);
lean_inc(v_state_1884_);
lean_dec(v___x_1883_);
v_snd_1885_ = lean_ctor_get(v_state_1884_, 1);
lean_inc(v_snd_1885_);
lean_dec(v_state_1884_);
v___x_1886_ = lean_thunk_get_own(v_snd_1885_);
lean_dec(v_snd_1885_);
v___x_1887_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3___redArg(v___x_1886_, v_constName_1875_);
lean_dec(v___x_1886_);
if (v___x_1887_ == 0)
{
uint8_t v___x_1888_; 
v___x_1888_ = 1;
return v___x_1888_;
}
else
{
return v___x_1881_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_hasCompileError___boxed(lean_object* v_env_1890_, lean_object* v_constName_1891_){
_start:
{
uint8_t v_res_1892_; lean_object* v_r_1893_; 
v_res_1892_ = lean_has_compile_error(v_env_1890_, v_constName_1891_);
lean_dec(v_constName_1891_);
lean_dec_ref(v_env_1890_);
v_r_1893_ = lean_box(v_res_1892_);
return v_r_1893_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findDecl___redArg(lean_object* v_n_1894_, lean_object* v_a_1895_){
_start:
{
lean_object* v___x_1897_; lean_object* v_env_1898_; lean_object* v___x_1899_; lean_object* v___x_1900_; 
v___x_1897_ = lean_st_ref_get(v_a_1895_);
v_env_1898_ = lean_ctor_get(v___x_1897_, 0);
lean_inc_ref(v_env_1898_);
lean_dec(v___x_1897_);
v___x_1899_ = l_Lean_IR_findEnvDecl(v_env_1898_, v_n_1894_);
lean_dec_ref(v_env_1898_);
v___x_1900_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1900_, 0, v___x_1899_);
return v___x_1900_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findDecl___redArg___boxed(lean_object* v_n_1901_, lean_object* v_a_1902_, lean_object* v_a_1903_){
_start:
{
lean_object* v_res_1904_; 
v_res_1904_ = l_Lean_IR_findDecl___redArg(v_n_1901_, v_a_1902_);
lean_dec(v_a_1902_);
return v_res_1904_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findDecl(lean_object* v_n_1905_, lean_object* v_a_1906_, lean_object* v_a_1907_){
_start:
{
lean_object* v___x_1909_; 
v___x_1909_ = l_Lean_IR_findDecl___redArg(v_n_1905_, v_a_1907_);
return v___x_1909_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findDecl___boxed(lean_object* v_n_1910_, lean_object* v_a_1911_, lean_object* v_a_1912_, lean_object* v_a_1913_){
_start:
{
lean_object* v_res_1914_; 
v_res_1914_ = l_Lean_IR_findDecl(v_n_1910_, v_a_1911_, v_a_1912_);
lean_dec(v_a_1912_);
lean_dec_ref(v_a_1911_);
return v_res_1914_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_containsDecl___redArg(lean_object* v_n_1915_, lean_object* v_a_1916_){
_start:
{
lean_object* v___x_1918_; lean_object* v_a_1919_; lean_object* v___x_1921_; uint8_t v_isShared_1922_; uint8_t v_isSharedCheck_1933_; 
v___x_1918_ = l_Lean_IR_findDecl___redArg(v_n_1915_, v_a_1916_);
v_a_1919_ = lean_ctor_get(v___x_1918_, 0);
v_isSharedCheck_1933_ = !lean_is_exclusive(v___x_1918_);
if (v_isSharedCheck_1933_ == 0)
{
v___x_1921_ = v___x_1918_;
v_isShared_1922_ = v_isSharedCheck_1933_;
goto v_resetjp_1920_;
}
else
{
lean_inc(v_a_1919_);
lean_dec(v___x_1918_);
v___x_1921_ = lean_box(0);
v_isShared_1922_ = v_isSharedCheck_1933_;
goto v_resetjp_1920_;
}
v_resetjp_1920_:
{
if (!lean_is_scalar(v_a_1919_))
{
uint8_t v___x_1928_; lean_object* v___x_1929_; lean_object* v___x_1931_; 
lean_dec_ref_known(v_a_1919_, 1);
v___x_1928_ = 1;
v___x_1929_ = lean_box(v___x_1928_);
if (v_isShared_1922_ == 0)
{
lean_ctor_set(v___x_1921_, 0, v___x_1929_);
v___x_1931_ = v___x_1921_;
goto v_reusejp_1930_;
}
else
{
lean_object* v_reuseFailAlloc_1932_; 
v_reuseFailAlloc_1932_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1932_, 0, v___x_1929_);
v___x_1931_ = v_reuseFailAlloc_1932_;
goto v_reusejp_1930_;
}
v_reusejp_1930_:
{
return v___x_1931_;
}
}
else
{
uint8_t v___x_1923_; lean_object* v___x_1924_; lean_object* v___x_1926_; 
v___x_1923_ = 0;
v___x_1924_ = lean_box(v___x_1923_);
if (v_isShared_1922_ == 0)
{
lean_ctor_set(v___x_1921_, 0, v___x_1924_);
v___x_1926_ = v___x_1921_;
goto v_reusejp_1925_;
}
else
{
lean_object* v_reuseFailAlloc_1927_; 
v_reuseFailAlloc_1927_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1927_, 0, v___x_1924_);
v___x_1926_ = v_reuseFailAlloc_1927_;
goto v_reusejp_1925_;
}
v_reusejp_1925_:
{
return v___x_1926_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_containsDecl___redArg___boxed(lean_object* v_n_1934_, lean_object* v_a_1935_, lean_object* v_a_1936_){
_start:
{
lean_object* v_res_1937_; 
v_res_1937_ = l_Lean_IR_containsDecl___redArg(v_n_1934_, v_a_1935_);
lean_dec(v_a_1935_);
return v_res_1937_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_containsDecl(lean_object* v_n_1938_, lean_object* v_a_1939_, lean_object* v_a_1940_){
_start:
{
lean_object* v___x_1942_; 
v___x_1942_ = l_Lean_IR_containsDecl___redArg(v_n_1938_, v_a_1940_);
return v___x_1942_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_containsDecl___boxed(lean_object* v_n_1943_, lean_object* v_a_1944_, lean_object* v_a_1945_, lean_object* v_a_1946_){
_start:
{
lean_object* v_res_1947_; 
v_res_1947_ = l_Lean_IR_containsDecl(v_n_1943_, v_a_1944_, v_a_1945_);
lean_dec(v_a_1945_);
lean_dec_ref(v_a_1944_);
return v_res_1947_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_IR_getDecl_spec__0___redArg(lean_object* v_msg_1948_, lean_object* v___y_1949_, lean_object* v___y_1950_){
_start:
{
lean_object* v_ref_1952_; lean_object* v___x_1953_; lean_object* v_a_1954_; lean_object* v___x_1956_; uint8_t v_isShared_1957_; uint8_t v_isSharedCheck_1962_; 
v_ref_1952_ = lean_ctor_get(v___y_1949_, 2);
v___x_1953_ = l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0(v_msg_1948_, v___y_1949_, v___y_1950_);
v_a_1954_ = lean_ctor_get(v___x_1953_, 0);
v_isSharedCheck_1962_ = !lean_is_exclusive(v___x_1953_);
if (v_isSharedCheck_1962_ == 0)
{
v___x_1956_ = v___x_1953_;
v_isShared_1957_ = v_isSharedCheck_1962_;
goto v_resetjp_1955_;
}
else
{
lean_inc(v_a_1954_);
lean_dec(v___x_1953_);
v___x_1956_ = lean_box(0);
v_isShared_1957_ = v_isSharedCheck_1962_;
goto v_resetjp_1955_;
}
v_resetjp_1955_:
{
lean_object* v___x_1958_; lean_object* v___x_1960_; 
lean_inc(v_ref_1952_);
v___x_1958_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1958_, 0, v_ref_1952_);
lean_ctor_set(v___x_1958_, 1, v_a_1954_);
if (v_isShared_1957_ == 0)
{
lean_ctor_set_tag(v___x_1956_, 1);
lean_ctor_set(v___x_1956_, 0, v___x_1958_);
v___x_1960_ = v___x_1956_;
goto v_reusejp_1959_;
}
else
{
lean_object* v_reuseFailAlloc_1961_; 
v_reuseFailAlloc_1961_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1961_, 0, v___x_1958_);
v___x_1960_ = v_reuseFailAlloc_1961_;
goto v_reusejp_1959_;
}
v_reusejp_1959_:
{
return v___x_1960_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_IR_getDecl_spec__0___redArg___boxed(lean_object* v_msg_1963_, lean_object* v___y_1964_, lean_object* v___y_1965_, lean_object* v___y_1966_){
_start:
{
lean_object* v_res_1967_; 
v_res_1967_ = l_Lean_throwError___at___00Lean_IR_getDecl_spec__0___redArg(v_msg_1963_, v___y_1964_, v___y_1965_);
lean_dec(v___y_1965_);
lean_dec_ref(v___y_1964_);
return v_res_1967_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_getDecl(lean_object* v_n_1970_, lean_object* v_a_1971_, lean_object* v_a_1972_){
_start:
{
lean_object* v___x_1974_; lean_object* v_a_1975_; lean_object* v___x_1977_; uint8_t v_isShared_1978_; uint8_t v_isSharedCheck_1992_; 
lean_inc(v_n_1970_);
v___x_1974_ = l_Lean_IR_findDecl___redArg(v_n_1970_, v_a_1972_);
v_a_1975_ = lean_ctor_get(v___x_1974_, 0);
v_isSharedCheck_1992_ = !lean_is_exclusive(v___x_1974_);
if (v_isSharedCheck_1992_ == 0)
{
v___x_1977_ = v___x_1974_;
v_isShared_1978_ = v_isSharedCheck_1992_;
goto v_resetjp_1976_;
}
else
{
lean_inc(v_a_1975_);
lean_dec(v___x_1974_);
v___x_1977_ = lean_box(0);
v_isShared_1978_ = v_isSharedCheck_1992_;
goto v_resetjp_1976_;
}
v_resetjp_1976_:
{
if (lean_obj_tag(v_a_1975_) == 1)
{
lean_object* v_val_1979_; lean_object* v___x_1981_; 
lean_dec(v_n_1970_);
v_val_1979_ = lean_ctor_get(v_a_1975_, 0);
lean_inc(v_val_1979_);
lean_dec_ref_known(v_a_1975_, 1);
if (v_isShared_1978_ == 0)
{
lean_ctor_set(v___x_1977_, 0, v_val_1979_);
v___x_1981_ = v___x_1977_;
goto v_reusejp_1980_;
}
else
{
lean_object* v_reuseFailAlloc_1982_; 
v_reuseFailAlloc_1982_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1982_, 0, v_val_1979_);
v___x_1981_ = v_reuseFailAlloc_1982_;
goto v_reusejp_1980_;
}
v_reusejp_1980_:
{
return v___x_1981_;
}
}
else
{
lean_object* v___x_1983_; uint8_t v___x_1984_; lean_object* v___x_1985_; lean_object* v___x_1986_; lean_object* v___x_1987_; lean_object* v___x_1988_; lean_object* v___x_1989_; lean_object* v___x_1990_; lean_object* v___x_1991_; 
lean_del_object(v___x_1977_);
lean_dec(v_a_1975_);
v___x_1983_ = ((lean_object*)(l_Lean_IR_getDecl___closed__0));
v___x_1984_ = 1;
v___x_1985_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_n_1970_, v___x_1984_);
v___x_1986_ = lean_string_append(v___x_1983_, v___x_1985_);
lean_dec_ref(v___x_1985_);
v___x_1987_ = ((lean_object*)(l_Lean_IR_getDecl___closed__1));
v___x_1988_ = lean_string_append(v___x_1986_, v___x_1987_);
v___x_1989_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1989_, 0, v___x_1988_);
v___x_1990_ = l_Lean_MessageData_ofFormat(v___x_1989_);
v___x_1991_ = l_Lean_throwError___at___00Lean_IR_getDecl_spec__0___redArg(v___x_1990_, v_a_1971_, v_a_1972_);
return v___x_1991_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_getDecl___boxed(lean_object* v_n_1993_, lean_object* v_a_1994_, lean_object* v_a_1995_, lean_object* v_a_1996_){
_start:
{
lean_object* v_res_1997_; 
v_res_1997_ = l_Lean_IR_getDecl(v_n_1993_, v_a_1994_, v_a_1995_);
lean_dec(v_a_1995_);
lean_dec_ref(v_a_1994_);
return v_res_1997_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_IR_getDecl_spec__0(lean_object* v_00_u03b1_1998_, lean_object* v_msg_1999_, lean_object* v___y_2000_, lean_object* v___y_2001_){
_start:
{
lean_object* v___x_2003_; 
v___x_2003_ = l_Lean_throwError___at___00Lean_IR_getDecl_spec__0___redArg(v_msg_1999_, v___y_2000_, v___y_2001_);
return v___x_2003_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_IR_getDecl_spec__0___boxed(lean_object* v_00_u03b1_2004_, lean_object* v_msg_2005_, lean_object* v___y_2006_, lean_object* v___y_2007_, lean_object* v___y_2008_){
_start:
{
lean_object* v_res_2009_; 
v_res_2009_ = l_Lean_throwError___at___00Lean_IR_getDecl_spec__0(v_00_u03b1_2004_, v_msg_2005_, v___y_2006_, v___y_2007_);
lean_dec(v___y_2007_);
lean_dec_ref(v___y_2006_);
return v_res_2009_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findLocalDecl___redArg(lean_object* v_n_2010_, lean_object* v_a_2011_){
_start:
{
lean_object* v___x_2013_; lean_object* v_env_2014_; lean_object* v___x_2015_; lean_object* v_toEnvExtension_2016_; lean_object* v_asyncMode_2017_; lean_object* v___x_2018_; uint8_t v___x_2019_; lean_object* v___x_2020_; lean_object* v___x_2021_; lean_object* v_state_2022_; lean_object* v_snd_2023_; lean_object* v___x_2024_; lean_object* v___x_2025_; lean_object* v___x_2026_; 
v___x_2013_ = lean_st_ref_get(v_a_2011_);
v_env_2014_ = lean_ctor_get(v___x_2013_, 0);
lean_inc_ref(v_env_2014_);
lean_dec(v___x_2013_);
v___x_2015_ = l_Lean_IR_declMapExt;
v_toEnvExtension_2016_ = lean_ctor_get(v___x_2015_, 0);
v_asyncMode_2017_ = lean_ctor_get(v_toEnvExtension_2016_, 2);
v___x_2018_ = lean_box(0);
v___x_2019_ = 0;
v___x_2020_ = lean_obj_once(&l_Lean_IR_findEnvDecl___closed__2, &l_Lean_IR_findEnvDecl___closed__2_once, _init_l_Lean_IR_findEnvDecl___closed__2);
v___x_2021_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_2020_, v_toEnvExtension_2016_, v_env_2014_, v_asyncMode_2017_, v___x_2018_, v___x_2019_);
lean_dec_ref(v_env_2014_);
v_state_2022_ = lean_ctor_get(v___x_2021_, 1);
lean_inc(v_state_2022_);
lean_dec(v___x_2021_);
v_snd_2023_ = lean_ctor_get(v_state_2022_, 1);
lean_inc(v_snd_2023_);
lean_dec(v_state_2022_);
v___x_2024_ = lean_thunk_get_own(v_snd_2023_);
lean_dec(v_snd_2023_);
v___x_2025_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0___redArg(v___x_2024_, v_n_2010_);
lean_dec(v___x_2024_);
v___x_2026_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2026_, 0, v___x_2025_);
return v___x_2026_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findLocalDecl___redArg___boxed(lean_object* v_n_2027_, lean_object* v_a_2028_, lean_object* v_a_2029_){
_start:
{
lean_object* v_res_2030_; 
v_res_2030_ = l_Lean_IR_findLocalDecl___redArg(v_n_2027_, v_a_2028_);
lean_dec(v_a_2028_);
lean_dec(v_n_2027_);
return v_res_2030_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findLocalDecl(lean_object* v_n_2031_, lean_object* v_a_2032_, lean_object* v_a_2033_){
_start:
{
lean_object* v___x_2035_; 
v___x_2035_ = l_Lean_IR_findLocalDecl___redArg(v_n_2031_, v_a_2033_);
return v___x_2035_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findLocalDecl___boxed(lean_object* v_n_2036_, lean_object* v_a_2037_, lean_object* v_a_2038_, lean_object* v_a_2039_){
_start:
{
lean_object* v_res_2040_; 
v_res_2040_ = l_Lean_IR_findLocalDecl(v_n_2036_, v_a_2037_, v_a_2038_);
lean_dec(v_a_2038_);
lean_dec_ref(v_a_2037_);
lean_dec(v_n_2036_);
return v_res_2040_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_getDecls(lean_object* v_env_2041_){
_start:
{
lean_object* v___x_2042_; lean_object* v_toEnvExtension_2043_; lean_object* v_asyncMode_2044_; lean_object* v___x_2045_; lean_object* v___x_2046_; 
v___x_2042_ = l_Lean_IR_declMapExt;
v_toEnvExtension_2043_ = lean_ctor_get(v___x_2042_, 0);
v_asyncMode_2044_ = lean_ctor_get(v_toEnvExtension_2043_, 2);
v___x_2045_ = lean_obj_once(&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0, &l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0_once, _init_l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0);
v___x_2046_ = l_Lean_SimplePersistentEnvExtension_getEntries___redArg(v___x_2045_, v___x_2042_, v_env_2041_, v_asyncMode_2044_);
return v___x_2046_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_getDecls___boxed(lean_object* v_env_2047_){
_start:
{
lean_object* v_res_2048_; 
v_res_2048_ = l_Lean_IR_getDecls(v_env_2047_);
lean_dec_ref(v_env_2047_);
return v_res_2048_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_addDecl___redArg___lam__0(lean_object* v_addEntryFn_2049_, lean_object* v___x_2050_, lean_object* v_s_2051_){
_start:
{
lean_object* v_importedEntries_2052_; lean_object* v_state_2053_; lean_object* v___x_2055_; uint8_t v_isShared_2056_; uint8_t v_isSharedCheck_2061_; 
v_importedEntries_2052_ = lean_ctor_get(v_s_2051_, 0);
v_state_2053_ = lean_ctor_get(v_s_2051_, 1);
v_isSharedCheck_2061_ = !lean_is_exclusive(v_s_2051_);
if (v_isSharedCheck_2061_ == 0)
{
v___x_2055_ = v_s_2051_;
v_isShared_2056_ = v_isSharedCheck_2061_;
goto v_resetjp_2054_;
}
else
{
lean_inc(v_state_2053_);
lean_inc(v_importedEntries_2052_);
lean_dec(v_s_2051_);
v___x_2055_ = lean_box(0);
v_isShared_2056_ = v_isSharedCheck_2061_;
goto v_resetjp_2054_;
}
v_resetjp_2054_:
{
lean_object* v_state_2057_; lean_object* v___x_2059_; 
v_state_2057_ = lean_apply_2(v_addEntryFn_2049_, v_state_2053_, v___x_2050_);
if (v_isShared_2056_ == 0)
{
lean_ctor_set(v___x_2055_, 1, v_state_2057_);
v___x_2059_ = v___x_2055_;
goto v_reusejp_2058_;
}
else
{
lean_object* v_reuseFailAlloc_2060_; 
v_reuseFailAlloc_2060_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2060_, 0, v_importedEntries_2052_);
lean_ctor_set(v_reuseFailAlloc_2060_, 1, v_state_2057_);
v___x_2059_ = v_reuseFailAlloc_2060_;
goto v_reusejp_2058_;
}
v_reusejp_2058_:
{
return v___x_2059_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_addDecl___redArg___lam__1(lean_object* v_addEntryFn_2062_, lean_object* v_decl_2063_, lean_object* v_s_2064_){
_start:
{
lean_object* v_importedEntries_2065_; lean_object* v_state_2066_; lean_object* v___x_2068_; uint8_t v_isShared_2069_; uint8_t v_isSharedCheck_2074_; 
v_importedEntries_2065_ = lean_ctor_get(v_s_2064_, 0);
v_state_2066_ = lean_ctor_get(v_s_2064_, 1);
v_isSharedCheck_2074_ = !lean_is_exclusive(v_s_2064_);
if (v_isSharedCheck_2074_ == 0)
{
v___x_2068_ = v_s_2064_;
v_isShared_2069_ = v_isSharedCheck_2074_;
goto v_resetjp_2067_;
}
else
{
lean_inc(v_state_2066_);
lean_inc(v_importedEntries_2065_);
lean_dec(v_s_2064_);
v___x_2068_ = lean_box(0);
v_isShared_2069_ = v_isSharedCheck_2074_;
goto v_resetjp_2067_;
}
v_resetjp_2067_:
{
lean_object* v_state_2070_; lean_object* v___x_2072_; 
v_state_2070_ = lean_apply_2(v_addEntryFn_2062_, v_state_2066_, v_decl_2063_);
if (v_isShared_2069_ == 0)
{
lean_ctor_set(v___x_2068_, 1, v_state_2070_);
v___x_2072_ = v___x_2068_;
goto v_reusejp_2071_;
}
else
{
lean_object* v_reuseFailAlloc_2073_; 
v_reuseFailAlloc_2073_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2073_, 0, v_importedEntries_2065_);
lean_ctor_set(v_reuseFailAlloc_2073_, 1, v_state_2070_);
v___x_2072_ = v_reuseFailAlloc_2073_;
goto v_reusejp_2071_;
}
v_reusejp_2071_:
{
return v___x_2072_;
}
}
}
}
static lean_object* _init_l_Lean_IR_addDecl___redArg___closed__0(void){
_start:
{
lean_object* v___x_2075_; lean_object* v___x_2076_; 
v___x_2075_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__0);
v___x_2076_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2076_, 0, v___x_2075_);
return v___x_2076_;
}
}
static lean_object* _init_l_Lean_IR_addDecl___redArg___closed__1(void){
_start:
{
lean_object* v___x_2077_; lean_object* v___x_2078_; 
v___x_2077_ = lean_obj_once(&l_Lean_IR_addDecl___redArg___closed__0, &l_Lean_IR_addDecl___redArg___closed__0_once, _init_l_Lean_IR_addDecl___redArg___closed__0);
v___x_2078_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2078_, 0, v___x_2077_);
lean_ctor_set(v___x_2078_, 1, v___x_2077_);
return v___x_2078_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_addDecl___redArg(lean_object* v_decl_2079_, lean_object* v_a_2080_){
_start:
{
lean_object* v___y_2083_; lean_object* v___y_2084_; lean_object* v_nextMacroScope_2085_; lean_object* v_ngen_2086_; lean_object* v_auxDeclNGen_2087_; lean_object* v_traceState_2088_; lean_object* v_recordedDeps_2089_; lean_object* v_messages_2090_; lean_object* v_infoState_2091_; lean_object* v_snapshotTasks_2092_; lean_object* v___y_2093_; lean_object* v___x_2100_; lean_object* v_env_2101_; lean_object* v_nextMacroScope_2102_; lean_object* v_ngen_2103_; lean_object* v_auxDeclNGen_2104_; lean_object* v_traceState_2105_; lean_object* v_recordedDeps_2106_; lean_object* v_messages_2107_; lean_object* v_infoState_2108_; lean_object* v_snapshotTasks_2109_; lean_object* v___x_2111_; uint8_t v_isShared_2112_; uint8_t v_isSharedCheck_2158_; 
v___x_2100_ = lean_st_ref_take(v_a_2080_);
v_env_2101_ = lean_ctor_get(v___x_2100_, 0);
v_nextMacroScope_2102_ = lean_ctor_get(v___x_2100_, 1);
v_ngen_2103_ = lean_ctor_get(v___x_2100_, 2);
v_auxDeclNGen_2104_ = lean_ctor_get(v___x_2100_, 3);
v_traceState_2105_ = lean_ctor_get(v___x_2100_, 4);
v_recordedDeps_2106_ = lean_ctor_get(v___x_2100_, 6);
v_messages_2107_ = lean_ctor_get(v___x_2100_, 7);
v_infoState_2108_ = lean_ctor_get(v___x_2100_, 8);
v_snapshotTasks_2109_ = lean_ctor_get(v___x_2100_, 9);
v_isSharedCheck_2158_ = !lean_is_exclusive(v___x_2100_);
if (v_isSharedCheck_2158_ == 0)
{
lean_object* v_unused_2159_; 
v_unused_2159_ = lean_ctor_get(v___x_2100_, 5);
lean_dec(v_unused_2159_);
v___x_2111_ = v___x_2100_;
v_isShared_2112_ = v_isSharedCheck_2158_;
goto v_resetjp_2110_;
}
else
{
lean_inc(v_snapshotTasks_2109_);
lean_inc(v_infoState_2108_);
lean_inc(v_messages_2107_);
lean_inc(v_recordedDeps_2106_);
lean_inc(v_traceState_2105_);
lean_inc(v_auxDeclNGen_2104_);
lean_inc(v_ngen_2103_);
lean_inc(v_nextMacroScope_2102_);
lean_inc(v_env_2101_);
lean_dec(v___x_2100_);
v___x_2111_ = lean_box(0);
v_isShared_2112_ = v_isSharedCheck_2158_;
goto v_resetjp_2110_;
}
v___jp_2082_:
{
lean_object* v___x_2094_; lean_object* v___x_2095_; lean_object* v___x_2096_; 
lean_inc_ref(v___y_2084_);
v___x_2094_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_2094_, 0, v___y_2093_);
lean_ctor_set(v___x_2094_, 1, v_nextMacroScope_2085_);
lean_ctor_set(v___x_2094_, 2, v_ngen_2086_);
lean_ctor_set(v___x_2094_, 3, v_auxDeclNGen_2087_);
lean_ctor_set(v___x_2094_, 4, v_traceState_2088_);
lean_ctor_set(v___x_2094_, 5, v___y_2084_);
lean_ctor_set(v___x_2094_, 6, v_recordedDeps_2089_);
lean_ctor_set(v___x_2094_, 7, v_messages_2090_);
lean_ctor_set(v___x_2094_, 8, v_infoState_2091_);
lean_ctor_set(v___x_2094_, 9, v_snapshotTasks_2092_);
v___x_2095_ = lean_st_ref_put(v_a_2080_, v___x_2094_);
v___x_2096_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2096_, 0, v___y_2083_);
return v___x_2096_;
}
v___jp_2097_:
{
lean_object* v___x_2098_; lean_object* v___x_2099_; 
v___x_2098_ = lean_box(0);
v___x_2099_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2099_, 0, v___x_2098_);
return v___x_2099_;
}
v_resetjp_2110_:
{
lean_object* v___y_2114_; lean_object* v___x_2147_; lean_object* v_toEnvExtension_2148_; lean_object* v_addEntryFn_2149_; lean_object* v_asyncMode_2150_; uint8_t v_logWrites_2151_; lean_object* v___f_2152_; lean_object* v___x_2153_; uint8_t v___x_2154_; 
v___x_2147_ = l_Lean_IR_declMapExt;
v_toEnvExtension_2148_ = lean_ctor_get(v___x_2147_, 0);
v_addEntryFn_2149_ = lean_ctor_get(v___x_2147_, 3);
v_asyncMode_2150_ = lean_ctor_get(v_toEnvExtension_2148_, 2);
v_logWrites_2151_ = lean_ctor_get_uint8(v_toEnvExtension_2148_, sizeof(void*)*6);
lean_inc_ref(v_decl_2079_);
lean_inc(v_addEntryFn_2149_);
v___f_2152_ = lean_alloc_closure((void*)(l_Lean_IR_addDecl___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2152_, 0, v_addEntryFn_2149_);
lean_closure_set(v___f_2152_, 1, v_decl_2079_);
v___x_2153_ = lean_box(0);
v___x_2154_ = 1;
if (v_logWrites_2151_ == 0)
{
lean_object* v___x_2155_; 
lean_inc_ref(v_toEnvExtension_2148_);
v___x_2155_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2148_, v_env_2101_, v___f_2152_, v_asyncMode_2150_, v___x_2153_, v___x_2154_);
v___y_2114_ = v___x_2155_;
goto v___jp_2113_;
}
else
{
lean_object* v___x_2156_; lean_object* v___x_2157_; 
lean_inc_ref_n(v_toEnvExtension_2148_, 2);
v___x_2156_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_2148_, v_env_2101_);
lean_dec_ref(v_env_2101_);
v___x_2157_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2148_, v___x_2156_, v___f_2152_, v_asyncMode_2150_, v___x_2153_, v___x_2154_);
v___y_2114_ = v___x_2157_;
goto v___jp_2113_;
}
v___jp_2113_:
{
lean_object* v___x_2115_; lean_object* v___x_2117_; 
v___x_2115_ = lean_obj_once(&l_Lean_IR_addDecl___redArg___closed__1, &l_Lean_IR_addDecl___redArg___closed__1_once, _init_l_Lean_IR_addDecl___redArg___closed__1);
if (v_isShared_2112_ == 0)
{
lean_ctor_set(v___x_2111_, 5, v___x_2115_);
lean_ctor_set(v___x_2111_, 0, v___y_2114_);
v___x_2117_ = v___x_2111_;
goto v_reusejp_2116_;
}
else
{
lean_object* v_reuseFailAlloc_2146_; 
v_reuseFailAlloc_2146_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2146_, 0, v___y_2114_);
lean_ctor_set(v_reuseFailAlloc_2146_, 1, v_nextMacroScope_2102_);
lean_ctor_set(v_reuseFailAlloc_2146_, 2, v_ngen_2103_);
lean_ctor_set(v_reuseFailAlloc_2146_, 3, v_auxDeclNGen_2104_);
lean_ctor_set(v_reuseFailAlloc_2146_, 4, v_traceState_2105_);
lean_ctor_set(v_reuseFailAlloc_2146_, 5, v___x_2115_);
lean_ctor_set(v_reuseFailAlloc_2146_, 6, v_recordedDeps_2106_);
lean_ctor_set(v_reuseFailAlloc_2146_, 7, v_messages_2107_);
lean_ctor_set(v_reuseFailAlloc_2146_, 8, v_infoState_2108_);
lean_ctor_set(v_reuseFailAlloc_2146_, 9, v_snapshotTasks_2109_);
v___x_2117_ = v_reuseFailAlloc_2146_;
goto v_reusejp_2116_;
}
v_reusejp_2116_:
{
lean_object* v___x_2118_; 
v___x_2118_ = lean_st_ref_put(v_a_2080_, v___x_2117_);
if (lean_ptr_tag(v_decl_2079_) == 0)
{
lean_object* v_info_2119_; lean_object* v_sorryDep_x3f_2120_; 
v_info_2119_ = lean_ctor_get(v_decl_2079_, 4);
v_sorryDep_x3f_2120_ = lean_ctor_get(v_info_2119_, 0);
lean_inc(v_sorryDep_x3f_2120_);
if (lean_obj_tag(v_sorryDep_x3f_2120_) == 1)
{
lean_object* v_f_2121_; lean_object* v_val_2122_; lean_object* v___x_2123_; lean_object* v_env_2124_; lean_object* v_nextMacroScope_2125_; lean_object* v_ngen_2126_; lean_object* v_auxDeclNGen_2127_; lean_object* v_traceState_2128_; lean_object* v_recordedDeps_2129_; lean_object* v_messages_2130_; lean_object* v_infoState_2131_; lean_object* v_snapshotTasks_2132_; lean_object* v___x_2133_; lean_object* v_toEnvExtension_2134_; lean_object* v_addEntryFn_2135_; lean_object* v_asyncMode_2136_; uint8_t v_logWrites_2137_; lean_object* v___x_2138_; lean_object* v___x_2139_; lean_object* v___f_2140_; lean_object* v___x_2141_; uint8_t v___x_2142_; 
v_f_2121_ = lean_ctor_get(v_decl_2079_, 0);
lean_inc(v_f_2121_);
lean_dec_ref_known(v_decl_2079_, 5);
v_val_2122_ = lean_ctor_get(v_sorryDep_x3f_2120_, 0);
lean_inc(v_val_2122_);
lean_dec_ref_known(v_sorryDep_x3f_2120_, 1);
v___x_2123_ = lean_st_ref_take(v_a_2080_);
v_env_2124_ = lean_ctor_get(v___x_2123_, 0);
lean_inc_ref(v_env_2124_);
v_nextMacroScope_2125_ = lean_ctor_get(v___x_2123_, 1);
lean_inc(v_nextMacroScope_2125_);
v_ngen_2126_ = lean_ctor_get(v___x_2123_, 2);
lean_inc_ref(v_ngen_2126_);
v_auxDeclNGen_2127_ = lean_ctor_get(v___x_2123_, 3);
lean_inc_ref(v_auxDeclNGen_2127_);
v_traceState_2128_ = lean_ctor_get(v___x_2123_, 4);
lean_inc_ref(v_traceState_2128_);
v_recordedDeps_2129_ = lean_ctor_get(v___x_2123_, 6);
lean_inc_ref(v_recordedDeps_2129_);
v_messages_2130_ = lean_ctor_get(v___x_2123_, 7);
lean_inc_ref(v_messages_2130_);
v_infoState_2131_ = lean_ctor_get(v___x_2123_, 8);
lean_inc_ref(v_infoState_2131_);
v_snapshotTasks_2132_ = lean_ctor_get(v___x_2123_, 9);
lean_inc_ref(v_snapshotTasks_2132_);
lean_dec(v___x_2123_);
v___x_2133_ = l_Lean_IR_sorryDepExt;
v_toEnvExtension_2134_ = lean_ctor_get(v___x_2133_, 0);
v_addEntryFn_2135_ = lean_ctor_get(v___x_2133_, 3);
v_asyncMode_2136_ = lean_ctor_get(v_toEnvExtension_2134_, 2);
v_logWrites_2137_ = lean_ctor_get_uint8(v_toEnvExtension_2134_, sizeof(void*)*6);
v___x_2138_ = lean_box(0);
v___x_2139_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2139_, 0, v_f_2121_);
lean_ctor_set(v___x_2139_, 1, v_val_2122_);
lean_inc(v_addEntryFn_2135_);
v___f_2140_ = lean_alloc_closure((void*)(l_Lean_IR_addDecl___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2140_, 0, v_addEntryFn_2135_);
lean_closure_set(v___f_2140_, 1, v___x_2139_);
v___x_2141_ = lean_box(0);
v___x_2142_ = 1;
if (v_logWrites_2137_ == 0)
{
lean_object* v___x_2143_; 
lean_inc_ref(v_toEnvExtension_2134_);
v___x_2143_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2134_, v_env_2124_, v___f_2140_, v_asyncMode_2136_, v___x_2141_, v___x_2142_);
v___y_2083_ = v___x_2138_;
v___y_2084_ = v___x_2115_;
v_nextMacroScope_2085_ = v_nextMacroScope_2125_;
v_ngen_2086_ = v_ngen_2126_;
v_auxDeclNGen_2087_ = v_auxDeclNGen_2127_;
v_traceState_2088_ = v_traceState_2128_;
v_recordedDeps_2089_ = v_recordedDeps_2129_;
v_messages_2090_ = v_messages_2130_;
v_infoState_2091_ = v_infoState_2131_;
v_snapshotTasks_2092_ = v_snapshotTasks_2132_;
v___y_2093_ = v___x_2143_;
goto v___jp_2082_;
}
else
{
lean_object* v___x_2144_; lean_object* v___x_2145_; 
lean_inc_ref_n(v_toEnvExtension_2134_, 2);
v___x_2144_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_2134_, v_env_2124_);
lean_dec_ref(v_env_2124_);
v___x_2145_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2134_, v___x_2144_, v___f_2140_, v_asyncMode_2136_, v___x_2141_, v___x_2142_);
v___y_2083_ = v___x_2138_;
v___y_2084_ = v___x_2115_;
v_nextMacroScope_2085_ = v_nextMacroScope_2125_;
v_ngen_2086_ = v_ngen_2126_;
v_auxDeclNGen_2087_ = v_auxDeclNGen_2127_;
v_traceState_2088_ = v_traceState_2128_;
v_recordedDeps_2089_ = v_recordedDeps_2129_;
v_messages_2090_ = v_messages_2130_;
v_infoState_2091_ = v_infoState_2131_;
v_snapshotTasks_2092_ = v_snapshotTasks_2132_;
v___y_2093_ = v___x_2145_;
goto v___jp_2082_;
}
}
else
{
lean_dec(v_sorryDep_x3f_2120_);
lean_dec_ref_known(v_decl_2079_, 5);
goto v___jp_2097_;
}
}
else
{
lean_dec_ref(v_decl_2079_);
goto v___jp_2097_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_addDecl___redArg___boxed(lean_object* v_decl_2160_, lean_object* v_a_2161_, lean_object* v_a_2162_){
_start:
{
lean_object* v_res_2163_; 
v_res_2163_ = l_Lean_IR_addDecl___redArg(v_decl_2160_, v_a_2161_);
lean_dec(v_a_2161_);
return v_res_2163_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_addDecl(lean_object* v_decl_2164_, lean_object* v_a_2165_, lean_object* v_a_2166_){
_start:
{
lean_object* v___x_2168_; 
v___x_2168_ = l_Lean_IR_addDecl___redArg(v_decl_2164_, v_a_2166_);
return v___x_2168_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_addDecl___boxed(lean_object* v_decl_2169_, lean_object* v_a_2170_, lean_object* v_a_2171_, lean_object* v_a_2172_){
_start:
{
lean_object* v_res_2173_; 
v_res_2173_ = l_Lean_IR_addDecl(v_decl_2169_, v_a_2170_, v_a_2171_);
lean_dec(v_a_2171_);
lean_dec_ref(v_a_2170_);
return v_res_2173_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_addDecls_spec__0___redArg(lean_object* v_as_2174_, size_t v_i_2175_, size_t v_stop_2176_, lean_object* v_b_2177_, lean_object* v___y_2178_){
_start:
{
uint8_t v___x_2180_; 
v___x_2180_ = lean_usize_dec_eq(v_i_2175_, v_stop_2176_);
if (v___x_2180_ == 0)
{
lean_object* v___x_2181_; lean_object* v___x_2182_; 
v___x_2181_ = lean_array_uget_borrowed(v_as_2174_, v_i_2175_);
lean_inc(v___x_2181_);
v___x_2182_ = l_Lean_IR_addDecl___redArg(v___x_2181_, v___y_2178_);
if (lean_ptr_tag(v___x_2182_) == 0)
{
lean_object* v_a_2183_; size_t v___x_2184_; size_t v___x_2185_; 
v_a_2183_ = lean_ctor_get(v___x_2182_, 0);
lean_inc(v_a_2183_);
lean_dec_ref_known(v___x_2182_, 1);
v___x_2184_ = ((size_t)1ULL);
v___x_2185_ = lean_usize_add(v_i_2175_, v___x_2184_);
v_i_2175_ = v___x_2185_;
v_b_2177_ = v_a_2183_;
goto _start;
}
else
{
return v___x_2182_;
}
}
else
{
lean_object* v___x_2187_; 
v___x_2187_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2187_, 0, v_b_2177_);
return v___x_2187_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_addDecls_spec__0___redArg___boxed(lean_object* v_as_2188_, lean_object* v_i_2189_, lean_object* v_stop_2190_, lean_object* v_b_2191_, lean_object* v___y_2192_, lean_object* v___y_2193_){
_start:
{
size_t v_i_boxed_2194_; size_t v_stop_boxed_2195_; lean_object* v_res_2196_; 
v_i_boxed_2194_ = lean_unbox_usize(v_i_2189_);
lean_dec(v_i_2189_);
v_stop_boxed_2195_ = lean_unbox_usize(v_stop_2190_);
lean_dec(v_stop_2190_);
v_res_2196_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_addDecls_spec__0___redArg(v_as_2188_, v_i_boxed_2194_, v_stop_boxed_2195_, v_b_2191_, v___y_2192_);
lean_dec(v___y_2192_);
lean_dec_ref(v_as_2188_);
return v_res_2196_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_addDecls(lean_object* v_decls_2197_, lean_object* v_a_2198_, lean_object* v_a_2199_){
_start:
{
lean_object* v___x_2201_; lean_object* v___x_2202_; lean_object* v___x_2203_; uint8_t v___x_2204_; 
v___x_2201_ = lean_unsigned_to_nat(0u);
v___x_2202_ = lean_array_get_size(v_decls_2197_);
v___x_2203_ = lean_box(0);
v___x_2204_ = lean_nat_dec_lt(v___x_2201_, v___x_2202_);
if (v___x_2204_ == 0)
{
lean_object* v___x_2205_; 
v___x_2205_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2205_, 0, v___x_2203_);
return v___x_2205_;
}
else
{
size_t v___x_2206_; size_t v___x_2207_; lean_object* v___x_2208_; 
v___x_2206_ = ((size_t)0ULL);
v___x_2207_ = lean_usize_of_nat(v___x_2202_);
v___x_2208_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_addDecls_spec__0___redArg(v_decls_2197_, v___x_2206_, v___x_2207_, v___x_2203_, v_a_2199_);
return v___x_2208_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_addDecls___boxed(lean_object* v_decls_2209_, lean_object* v_a_2210_, lean_object* v_a_2211_, lean_object* v_a_2212_){
_start:
{
lean_object* v_res_2213_; 
v_res_2213_ = l_Lean_IR_addDecls(v_decls_2209_, v_a_2210_, v_a_2211_);
lean_dec(v_a_2211_);
lean_dec_ref(v_a_2210_);
lean_dec_ref(v_decls_2209_);
return v_res_2213_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_addDecls_spec__0(lean_object* v_as_2214_, size_t v_i_2215_, size_t v_stop_2216_, lean_object* v_b_2217_, lean_object* v___y_2218_, lean_object* v___y_2219_){
_start:
{
lean_object* v___x_2221_; 
v___x_2221_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_addDecls_spec__0___redArg(v_as_2214_, v_i_2215_, v_stop_2216_, v_b_2217_, v___y_2219_);
return v___x_2221_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_addDecls_spec__0___boxed(lean_object* v_as_2222_, lean_object* v_i_2223_, lean_object* v_stop_2224_, lean_object* v_b_2225_, lean_object* v___y_2226_, lean_object* v___y_2227_, lean_object* v___y_2228_){
_start:
{
size_t v_i_boxed_2229_; size_t v_stop_boxed_2230_; lean_object* v_res_2231_; 
v_i_boxed_2229_ = lean_unbox_usize(v_i_2223_);
lean_dec(v_i_2223_);
v_stop_boxed_2230_ = lean_unbox_usize(v_stop_2224_);
lean_dec(v_stop_2224_);
v_res_2231_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_addDecls_spec__0(v_as_2222_, v_i_boxed_2229_, v_stop_boxed_2230_, v_b_2225_, v___y_2226_, v___y_2227_);
lean_dec(v___y_2227_);
lean_dec_ref(v___y_2226_);
lean_dec_ref(v_as_2222_);
return v_res_2231_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_IR_findEnvDecl_x27_spec__0(lean_object* v_n_2235_, lean_object* v_as_2236_, size_t v_sz_2237_, size_t v_i_2238_, lean_object* v_b_2239_){
_start:
{
uint8_t v___x_2240_; 
v___x_2240_ = lean_usize_dec_lt(v_i_2238_, v_sz_2237_);
if (v___x_2240_ == 0)
{
lean_inc_ref(v_b_2239_);
return v_b_2239_;
}
else
{
lean_object* v___x_2241_; lean_object* v_a_2242_; lean_object* v___x_2243_; uint8_t v___x_2244_; 
v___x_2241_ = lean_box(0);
v_a_2242_ = lean_array_uget_borrowed(v_as_2236_, v_i_2238_);
v___x_2243_ = l_Lean_IR_Decl_name(v_a_2242_);
v___x_2244_ = lean_name_eq(v___x_2243_, v_n_2235_);
lean_dec(v___x_2243_);
if (v___x_2244_ == 0)
{
lean_object* v___x_2245_; size_t v___x_2246_; size_t v___x_2247_; 
v___x_2245_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_IR_findEnvDecl_x27_spec__0___closed__0));
v___x_2246_ = ((size_t)1ULL);
v___x_2247_ = lean_usize_add(v_i_2238_, v___x_2246_);
v_i_2238_ = v___x_2247_;
v_b_2239_ = v___x_2245_;
goto _start;
}
else
{
lean_object* v___x_2249_; lean_object* v___x_2250_; lean_object* v___x_2251_; 
lean_inc(v_a_2242_);
v___x_2249_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2249_, 0, v_a_2242_);
v___x_2250_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2250_, 0, v___x_2249_);
v___x_2251_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2251_, 0, v___x_2250_);
lean_ctor_set(v___x_2251_, 1, v___x_2241_);
return v___x_2251_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_IR_findEnvDecl_x27_spec__0___boxed(lean_object* v_n_2252_, lean_object* v_as_2253_, lean_object* v_sz_2254_, lean_object* v_i_2255_, lean_object* v_b_2256_){
_start:
{
size_t v_sz_boxed_2257_; size_t v_i_boxed_2258_; lean_object* v_res_2259_; 
v_sz_boxed_2257_ = lean_unbox_usize(v_sz_2254_);
lean_dec(v_sz_2254_);
v_i_boxed_2258_ = lean_unbox_usize(v_i_2255_);
lean_dec(v_i_2255_);
v_res_2259_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_IR_findEnvDecl_x27_spec__0(v_n_2252_, v_as_2253_, v_sz_boxed_2257_, v_i_boxed_2258_, v_b_2256_);
lean_dec_ref(v_b_2256_);
lean_dec_ref(v_as_2253_);
lean_dec(v_n_2252_);
return v_res_2259_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findEnvDecl_x27(lean_object* v_env_2260_, lean_object* v_n_2261_, lean_object* v_decls_2262_){
_start:
{
lean_object* v___x_2263_; size_t v_sz_2264_; size_t v___x_2265_; lean_object* v___x_2266_; lean_object* v_fst_2267_; 
v___x_2263_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_IR_findEnvDecl_x27_spec__0___closed__0));
v_sz_2264_ = lean_array_size(v_decls_2262_);
v___x_2265_ = ((size_t)0ULL);
v___x_2266_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_IR_findEnvDecl_x27_spec__0(v_n_2261_, v_decls_2262_, v_sz_2264_, v___x_2265_, v___x_2263_);
v_fst_2267_ = lean_ctor_get(v___x_2266_, 0);
lean_inc(v_fst_2267_);
lean_dec_ref(v___x_2266_);
if (!lean_is_scalar(v_fst_2267_))
{
lean_object* v_val_2269_; 
v_val_2269_ = lean_ctor_get(v_fst_2267_, 0);
lean_inc(v_val_2269_);
lean_dec_ref_known(v_fst_2267_, 1);
if (!lean_is_scalar(v_val_2269_))
{
lean_dec(v_n_2261_);
return v_val_2269_;
}
else
{
lean_object* v___x_2270_; 
v___x_2270_ = l_Lean_IR_findEnvDecl(v_env_2260_, v_n_2261_);
return v___x_2270_;
}
}
else
{
lean_object* v___x_2268_; 
v___x_2268_ = l_Lean_IR_findEnvDecl(v_env_2260_, v_n_2261_);
return v___x_2268_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findEnvDecl_x27___boxed(lean_object* v_env_2271_, lean_object* v_n_2272_, lean_object* v_decls_2273_){
_start:
{
lean_object* v_res_2274_; 
v_res_2274_ = l_Lean_IR_findEnvDecl_x27(v_env_2271_, v_n_2272_, v_decls_2273_);
lean_dec_ref(v_decls_2273_);
lean_dec_ref(v_env_2271_);
return v_res_2274_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findDecl_x27___redArg(lean_object* v_n_2275_, lean_object* v_decls_2276_, lean_object* v_a_2277_){
_start:
{
lean_object* v___x_2279_; lean_object* v_env_2280_; lean_object* v___x_2281_; lean_object* v___x_2282_; 
v___x_2279_ = lean_st_ref_get(v_a_2277_);
v_env_2280_ = lean_ctor_get(v___x_2279_, 0);
lean_inc_ref(v_env_2280_);
lean_dec(v___x_2279_);
v___x_2281_ = l_Lean_IR_findEnvDecl_x27(v_env_2280_, v_n_2275_, v_decls_2276_);
lean_dec_ref(v_env_2280_);
v___x_2282_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2282_, 0, v___x_2281_);
return v___x_2282_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findDecl_x27___redArg___boxed(lean_object* v_n_2283_, lean_object* v_decls_2284_, lean_object* v_a_2285_, lean_object* v_a_2286_){
_start:
{
lean_object* v_res_2287_; 
v_res_2287_ = l_Lean_IR_findDecl_x27___redArg(v_n_2283_, v_decls_2284_, v_a_2285_);
lean_dec(v_a_2285_);
lean_dec_ref(v_decls_2284_);
return v_res_2287_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findDecl_x27(lean_object* v_n_2288_, lean_object* v_decls_2289_, lean_object* v_a_2290_, lean_object* v_a_2291_){
_start:
{
lean_object* v___x_2293_; 
v___x_2293_ = l_Lean_IR_findDecl_x27___redArg(v_n_2288_, v_decls_2289_, v_a_2291_);
return v___x_2293_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findDecl_x27___boxed(lean_object* v_n_2294_, lean_object* v_decls_2295_, lean_object* v_a_2296_, lean_object* v_a_2297_, lean_object* v_a_2298_){
_start:
{
lean_object* v_res_2299_; 
v_res_2299_ = l_Lean_IR_findDecl_x27(v_n_2294_, v_decls_2295_, v_a_2296_, v_a_2297_);
lean_dec(v_a_2297_);
lean_dec_ref(v_a_2296_);
lean_dec_ref(v_decls_2295_);
return v_res_2299_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_IR_containsDecl_x27_spec__0(lean_object* v_n_2300_, lean_object* v_as_2301_, size_t v_i_2302_, size_t v_stop_2303_){
_start:
{
uint8_t v___x_2304_; 
v___x_2304_ = lean_usize_dec_eq(v_i_2302_, v_stop_2303_);
if (v___x_2304_ == 0)
{
lean_object* v___x_2305_; lean_object* v___x_2306_; uint8_t v___x_2307_; 
v___x_2305_ = lean_array_uget_borrowed(v_as_2301_, v_i_2302_);
v___x_2306_ = l_Lean_IR_Decl_name(v___x_2305_);
v___x_2307_ = lean_name_eq(v___x_2306_, v_n_2300_);
lean_dec(v___x_2306_);
if (v___x_2307_ == 0)
{
size_t v___x_2308_; size_t v___x_2309_; 
v___x_2308_ = ((size_t)1ULL);
v___x_2309_ = lean_usize_add(v_i_2302_, v___x_2308_);
v_i_2302_ = v___x_2309_;
goto _start;
}
else
{
return v___x_2307_;
}
}
else
{
uint8_t v___x_2311_; 
v___x_2311_ = 0;
return v___x_2311_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_IR_containsDecl_x27_spec__0___boxed(lean_object* v_n_2312_, lean_object* v_as_2313_, lean_object* v_i_2314_, lean_object* v_stop_2315_){
_start:
{
size_t v_i_boxed_2316_; size_t v_stop_boxed_2317_; uint8_t v_res_2318_; lean_object* v_r_2319_; 
v_i_boxed_2316_ = lean_unbox_usize(v_i_2314_);
lean_dec(v_i_2314_);
v_stop_boxed_2317_ = lean_unbox_usize(v_stop_2315_);
lean_dec(v_stop_2315_);
v_res_2318_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_IR_containsDecl_x27_spec__0(v_n_2312_, v_as_2313_, v_i_boxed_2316_, v_stop_boxed_2317_);
lean_dec_ref(v_as_2313_);
lean_dec(v_n_2312_);
v_r_2319_ = lean_box(v_res_2318_);
return v_r_2319_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_containsDecl_x27___redArg(lean_object* v_n_2320_, lean_object* v_decls_2321_, lean_object* v_a_2322_){
_start:
{
lean_object* v___x_2324_; lean_object* v___x_2325_; uint8_t v___x_2326_; 
v___x_2324_ = lean_unsigned_to_nat(0u);
v___x_2325_ = lean_array_get_size(v_decls_2321_);
v___x_2326_ = lean_nat_dec_lt(v___x_2324_, v___x_2325_);
if (v___x_2326_ == 0)
{
lean_object* v___x_2327_; 
v___x_2327_ = l_Lean_IR_containsDecl___redArg(v_n_2320_, v_a_2322_);
return v___x_2327_;
}
else
{
if (v___x_2326_ == 0)
{
lean_object* v___x_2328_; 
v___x_2328_ = l_Lean_IR_containsDecl___redArg(v_n_2320_, v_a_2322_);
return v___x_2328_;
}
else
{
size_t v___x_2329_; size_t v___x_2330_; uint8_t v___x_2331_; 
v___x_2329_ = ((size_t)0ULL);
v___x_2330_ = lean_usize_of_nat(v___x_2325_);
v___x_2331_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_IR_containsDecl_x27_spec__0(v_n_2320_, v_decls_2321_, v___x_2329_, v___x_2330_);
if (v___x_2331_ == 0)
{
lean_object* v___x_2332_; 
v___x_2332_ = l_Lean_IR_containsDecl___redArg(v_n_2320_, v_a_2322_);
return v___x_2332_;
}
else
{
lean_object* v___x_2333_; lean_object* v___x_2334_; 
lean_dec(v_n_2320_);
v___x_2333_ = lean_box(v___x_2326_);
v___x_2334_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2334_, 0, v___x_2333_);
return v___x_2334_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_containsDecl_x27___redArg___boxed(lean_object* v_n_2335_, lean_object* v_decls_2336_, lean_object* v_a_2337_, lean_object* v_a_2338_){
_start:
{
lean_object* v_res_2339_; 
v_res_2339_ = l_Lean_IR_containsDecl_x27___redArg(v_n_2335_, v_decls_2336_, v_a_2337_);
lean_dec(v_a_2337_);
lean_dec_ref(v_decls_2336_);
return v_res_2339_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_containsDecl_x27(lean_object* v_n_2340_, lean_object* v_decls_2341_, lean_object* v_a_2342_, lean_object* v_a_2343_){
_start:
{
lean_object* v___x_2345_; 
v___x_2345_ = l_Lean_IR_containsDecl_x27___redArg(v_n_2340_, v_decls_2341_, v_a_2343_);
return v___x_2345_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_containsDecl_x27___boxed(lean_object* v_n_2346_, lean_object* v_decls_2347_, lean_object* v_a_2348_, lean_object* v_a_2349_, lean_object* v_a_2350_){
_start:
{
lean_object* v_res_2351_; 
v_res_2351_ = l_Lean_IR_containsDecl_x27(v_n_2346_, v_decls_2347_, v_a_2348_, v_a_2349_);
lean_dec(v_a_2349_);
lean_dec_ref(v_a_2348_);
lean_dec_ref(v_decls_2347_);
return v_res_2351_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_getDecl_x27(lean_object* v_n_2352_, lean_object* v_decls_2353_, lean_object* v_a_2354_, lean_object* v_a_2355_){
_start:
{
lean_object* v___x_2357_; lean_object* v_a_2358_; lean_object* v___x_2360_; uint8_t v_isShared_2361_; uint8_t v_isSharedCheck_2375_; 
lean_inc(v_n_2352_);
v___x_2357_ = l_Lean_IR_findDecl_x27___redArg(v_n_2352_, v_decls_2353_, v_a_2355_);
v_a_2358_ = lean_ctor_get(v___x_2357_, 0);
v_isSharedCheck_2375_ = !lean_is_exclusive(v___x_2357_);
if (v_isSharedCheck_2375_ == 0)
{
v___x_2360_ = v___x_2357_;
v_isShared_2361_ = v_isSharedCheck_2375_;
goto v_resetjp_2359_;
}
else
{
lean_inc(v_a_2358_);
lean_dec(v___x_2357_);
v___x_2360_ = lean_box(0);
v_isShared_2361_ = v_isSharedCheck_2375_;
goto v_resetjp_2359_;
}
v_resetjp_2359_:
{
if (lean_obj_tag(v_a_2358_) == 1)
{
lean_object* v_val_2362_; lean_object* v___x_2364_; 
lean_dec(v_n_2352_);
v_val_2362_ = lean_ctor_get(v_a_2358_, 0);
lean_inc(v_val_2362_);
lean_dec_ref_known(v_a_2358_, 1);
if (v_isShared_2361_ == 0)
{
lean_ctor_set(v___x_2360_, 0, v_val_2362_);
v___x_2364_ = v___x_2360_;
goto v_reusejp_2363_;
}
else
{
lean_object* v_reuseFailAlloc_2365_; 
v_reuseFailAlloc_2365_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2365_, 0, v_val_2362_);
v___x_2364_ = v_reuseFailAlloc_2365_;
goto v_reusejp_2363_;
}
v_reusejp_2363_:
{
return v___x_2364_;
}
}
else
{
lean_object* v___x_2366_; uint8_t v___x_2367_; lean_object* v___x_2368_; lean_object* v___x_2369_; lean_object* v___x_2370_; lean_object* v___x_2371_; lean_object* v___x_2372_; lean_object* v___x_2373_; lean_object* v___x_2374_; 
lean_del_object(v___x_2360_);
lean_dec(v_a_2358_);
v___x_2366_ = ((lean_object*)(l_Lean_IR_getDecl___closed__0));
v___x_2367_ = 1;
v___x_2368_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_n_2352_, v___x_2367_);
v___x_2369_ = lean_string_append(v___x_2366_, v___x_2368_);
lean_dec_ref(v___x_2368_);
v___x_2370_ = ((lean_object*)(l_Lean_IR_getDecl___closed__1));
v___x_2371_ = lean_string_append(v___x_2369_, v___x_2370_);
v___x_2372_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2372_, 0, v___x_2371_);
v___x_2373_ = l_Lean_MessageData_ofFormat(v___x_2372_);
v___x_2374_ = l_Lean_throwError___at___00Lean_IR_getDecl_spec__0___redArg(v___x_2373_, v_a_2354_, v_a_2355_);
return v___x_2374_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_getDecl_x27___boxed(lean_object* v_n_2376_, lean_object* v_decls_2377_, lean_object* v_a_2378_, lean_object* v_a_2379_, lean_object* v_a_2380_){
_start:
{
lean_object* v_res_2381_; 
v_res_2381_ = l_Lean_IR_getDecl_x27(v_n_2376_, v_decls_2377_, v_a_2378_, v_a_2379_);
lean_dec(v_a_2379_);
lean_dec_ref(v_a_2378_);
lean_dec_ref(v_decls_2377_);
return v_res_2381_;
}
}
LEAN_EXPORT lean_object* lean_decl_get_sorry_dep(lean_object* v_env_2382_, lean_object* v_declName_2383_){
_start:
{
lean_object* v___x_2387_; 
lean_inc(v_declName_2383_);
v___x_2387_ = l_Lean_IR_findEnvDecl(v_env_2382_, v_declName_2383_);
if (lean_obj_tag(v___x_2387_) == 1)
{
lean_object* v_val_2388_; 
v_val_2388_ = lean_ctor_get(v___x_2387_, 0);
lean_inc(v_val_2388_);
lean_dec_ref_known(v___x_2387_, 1);
if (lean_obj_tag(v_val_2388_) == 0)
{
lean_object* v_info_2389_; lean_object* v_sorryDep_x3f_2390_; 
v_info_2389_ = lean_ctor_get(v_val_2388_, 4);
lean_inc_ref(v_info_2389_);
lean_dec_ref_known(v_val_2388_, 5);
v_sorryDep_x3f_2390_ = lean_ctor_get(v_info_2389_, 0);
lean_inc(v_sorryDep_x3f_2390_);
lean_dec_ref(v_info_2389_);
if (lean_obj_tag(v_sorryDep_x3f_2390_) == 1)
{
return v_sorryDep_x3f_2390_;
}
else
{
lean_dec(v_sorryDep_x3f_2390_);
goto v___jp_2384_;
}
}
else
{
lean_dec(v_val_2388_);
goto v___jp_2384_;
}
}
else
{
lean_dec(v___x_2387_);
goto v___jp_2384_;
}
v___jp_2384_:
{
lean_object* v___x_2385_; lean_object* v___x_2386_; 
v___x_2385_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_2382_, v_declName_2383_);
lean_inc(v_declName_2383_);
v___x_2386_ = l_Lean_IR_findRecordedSorryDep_x3f(v_env_2382_, v_declName_2383_, v___x_2385_);
lean_dec(v___x_2385_);
return v___x_2386_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_getSorryDep___boxed(lean_object* v_env_2391_, lean_object* v_declName_2392_){
_start:
{
lean_object* v_res_2393_; 
v_res_2393_ = lean_decl_get_sorry_dep(v_env_2391_, v_declName_2392_);
lean_dec(v_declName_2392_);
lean_dec_ref(v_env_2391_);
return v_res_2393_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getIRExtraConstNames_spec__1(uint8_t v_level_2394_, lean_object* v_env_2395_, uint8_t v_includeDecls_2396_, lean_object* v_as_2397_, size_t v_i_2398_, size_t v_stop_2399_, lean_object* v_b_2400_){
_start:
{
lean_object* v___y_2402_; uint8_t v___x_2406_; 
v___x_2406_ = lean_usize_dec_eq(v_i_2398_, v_stop_2399_);
if (v___x_2406_ == 0)
{
lean_object* v___x_2407_; 
v___x_2407_ = lean_array_uget_borrowed(v_as_2397_, v_i_2398_);
if (v_includeDecls_2396_ == 0)
{
uint8_t v___x_2418_; uint8_t v___x_2419_; 
v___x_2418_ = 1;
v___x_2419_ = l_Lean_Environment_contains(v_env_2395_, v___x_2407_, v___x_2418_);
if (v___x_2419_ == 0)
{
goto v___jp_2408_;
}
else
{
v___y_2402_ = v_b_2400_;
goto v___jp_2401_;
}
}
else
{
goto v___jp_2408_;
}
v___jp_2408_:
{
lean_object* v___x_2409_; lean_object* v___x_2410_; lean_object* v___x_2411_; uint8_t v___x_2412_; 
v___x_2409_ = lean_box(v_level_2394_);
v___x_2410_ = lean_obj_tag_nat(v___x_2409_);
lean_dec(v___x_2409_);
v___x_2411_ = lean_unsigned_to_nat(2u);
v___x_2412_ = lean_nat_dec_eq(v___x_2410_, v___x_2411_);
if (v___x_2412_ == 0)
{
uint8_t v___x_2413_; 
v___x_2413_ = l_Lean_Compiler_LCNF_isDeclPublic(v_env_2395_, v___x_2407_);
if (v___x_2413_ == 0)
{
uint8_t v___x_2414_; 
v___x_2414_ = l_Lean_isDeclMeta(v_env_2395_, v___x_2407_);
if (v___x_2414_ == 0)
{
v___y_2402_ = v_b_2400_;
goto v___jp_2401_;
}
else
{
lean_object* v___x_2415_; 
lean_inc(v___x_2407_);
v___x_2415_ = lean_array_push(v_b_2400_, v___x_2407_);
v___y_2402_ = v___x_2415_;
goto v___jp_2401_;
}
}
else
{
lean_object* v___x_2416_; 
lean_inc(v___x_2407_);
v___x_2416_ = lean_array_push(v_b_2400_, v___x_2407_);
v___y_2402_ = v___x_2416_;
goto v___jp_2401_;
}
}
else
{
lean_object* v___x_2417_; 
lean_inc(v___x_2407_);
v___x_2417_ = lean_array_push(v_b_2400_, v___x_2407_);
v___y_2402_ = v___x_2417_;
goto v___jp_2401_;
}
}
}
else
{
return v_b_2400_;
}
v___jp_2401_:
{
size_t v___x_2403_; size_t v___x_2404_; 
v___x_2403_ = ((size_t)1ULL);
v___x_2404_ = lean_usize_add(v_i_2398_, v___x_2403_);
v_i_2398_ = v___x_2404_;
v_b_2400_ = v___y_2402_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getIRExtraConstNames_spec__1___boxed(lean_object* v_level_2420_, lean_object* v_env_2421_, lean_object* v_includeDecls_2422_, lean_object* v_as_2423_, lean_object* v_i_2424_, lean_object* v_stop_2425_, lean_object* v_b_2426_){
_start:
{
uint8_t v_level_boxed_2427_; uint8_t v_includeDecls_boxed_2428_; size_t v_i_boxed_2429_; size_t v_stop_boxed_2430_; lean_object* v_res_2431_; 
v_level_boxed_2427_ = lean_unbox(v_level_2420_);
v_includeDecls_boxed_2428_ = lean_unbox(v_includeDecls_2422_);
v_i_boxed_2429_ = lean_unbox_usize(v_i_2424_);
lean_dec(v_i_2424_);
v_stop_boxed_2430_ = lean_unbox_usize(v_stop_2425_);
lean_dec(v_stop_2425_);
v_res_2431_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getIRExtraConstNames_spec__1(v_level_boxed_2427_, v_env_2421_, v_includeDecls_boxed_2428_, v_as_2423_, v_i_boxed_2429_, v_stop_boxed_2430_, v_b_2426_);
lean_dec_ref(v_as_2423_);
lean_dec_ref(v_env_2421_);
return v_res_2431_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getIRExtraConstNames_spec__0(size_t v_sz_2432_, size_t v_i_2433_, lean_object* v_bs_2434_){
_start:
{
uint8_t v___x_2435_; 
v___x_2435_ = lean_usize_dec_lt(v_i_2433_, v_sz_2432_);
if (v___x_2435_ == 0)
{
return v_bs_2434_;
}
else
{
lean_object* v_v_2436_; lean_object* v___x_2437_; lean_object* v_bs_x27_2438_; lean_object* v___x_2439_; size_t v___x_2440_; size_t v___x_2441_; lean_object* v___x_2442_; 
v_v_2436_ = lean_array_uget(v_bs_2434_, v_i_2433_);
v___x_2437_ = lean_unsigned_to_nat(0u);
v_bs_x27_2438_ = lean_array_uset(v_bs_2434_, v_i_2433_, v___x_2437_);
v___x_2439_ = l_Lean_IR_Decl_name(v_v_2436_);
lean_dec(v_v_2436_);
v___x_2440_ = ((size_t)1ULL);
v___x_2441_ = lean_usize_add(v_i_2433_, v___x_2440_);
v___x_2442_ = lean_array_uset(v_bs_x27_2438_, v_i_2433_, v___x_2439_);
v_i_2433_ = v___x_2441_;
v_bs_2434_ = v___x_2442_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getIRExtraConstNames_spec__0___boxed(lean_object* v_sz_2444_, lean_object* v_i_2445_, lean_object* v_bs_2446_){
_start:
{
size_t v_sz_boxed_2447_; size_t v_i_boxed_2448_; lean_object* v_res_2449_; 
v_sz_boxed_2447_ = lean_unbox_usize(v_sz_2444_);
lean_dec(v_sz_2444_);
v_i_boxed_2448_ = lean_unbox_usize(v_i_2445_);
lean_dec(v_i_2445_);
v_res_2449_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getIRExtraConstNames_spec__0(v_sz_boxed_2447_, v_i_boxed_2448_, v_bs_2446_);
return v_res_2449_;
}
}
LEAN_EXPORT lean_object* lean_get_ir_extra_const_names(lean_object* v_env_2452_, uint8_t v_level_2453_, uint8_t v_includeDecls_2454_){
_start:
{
lean_object* v___x_2455_; lean_object* v_toEnvExtension_2456_; lean_object* v_asyncMode_2457_; lean_object* v___x_2458_; lean_object* v___x_2459_; lean_object* v___x_2460_; lean_object* v___x_2461_; uint8_t v___x_2462_; lean_object* v_env_2463_; lean_object* v___x_2464_; lean_object* v___x_2465_; size_t v_sz_2466_; size_t v___x_2467_; lean_object* v___x_2468_; lean_object* v___x_2469_; lean_object* v___x_2470_; uint8_t v___x_2471_; 
v___x_2455_ = l_Lean_IR_declMapExt;
v_toEnvExtension_2456_ = lean_ctor_get(v___x_2455_, 0);
v_asyncMode_2457_ = lean_ctor_get(v_toEnvExtension_2456_, 2);
v___x_2458_ = lean_obj_once(&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0, &l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0_once, _init_l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0);
v___x_2459_ = lean_box(v_level_2453_);
v___x_2460_ = lean_obj_tag_nat(v___x_2459_);
lean_dec(v___x_2459_);
v___x_2461_ = lean_unsigned_to_nat(0u);
v___x_2462_ = lean_nat_dec_eq(v___x_2460_, v___x_2461_);
v_env_2463_ = l_Lean_Environment_setExporting(v_env_2452_, v___x_2462_);
v___x_2464_ = l_Lean_SimplePersistentEnvExtension_getEntries___redArg(v___x_2458_, v___x_2455_, v_env_2463_, v_asyncMode_2457_);
v___x_2465_ = lean_array_mk(v___x_2464_);
v_sz_2466_ = lean_array_size(v___x_2465_);
v___x_2467_ = ((size_t)0ULL);
v___x_2468_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getIRExtraConstNames_spec__0(v_sz_2466_, v___x_2467_, v___x_2465_);
v___x_2469_ = lean_array_get_size(v___x_2468_);
v___x_2470_ = ((lean_object*)(l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getIRExtraConstNames___closed__0));
v___x_2471_ = lean_nat_dec_lt(v___x_2461_, v___x_2469_);
if (v___x_2471_ == 0)
{
lean_dec_ref(v___x_2468_);
lean_dec_ref(v_env_2463_);
return v___x_2470_;
}
else
{
size_t v___x_2472_; lean_object* v___x_2473_; 
v___x_2472_ = lean_usize_of_nat(v___x_2469_);
v___x_2473_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getIRExtraConstNames_spec__1(v_level_2453_, v_env_2463_, v_includeDecls_2454_, v___x_2468_, v___x_2467_, v___x_2472_, v___x_2470_);
lean_dec_ref(v___x_2468_);
lean_dec_ref(v_env_2463_);
return v___x_2473_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getIRExtraConstNames___boxed(lean_object* v_env_2474_, lean_object* v_level_2475_, lean_object* v_includeDecls_2476_){
_start:
{
uint8_t v_level_boxed_2477_; uint8_t v_includeDecls_boxed_2478_; lean_object* v_res_2479_; 
v_level_boxed_2477_ = lean_unbox(v_level_2475_);
v_includeDecls_boxed_2478_ = lean_unbox(v_includeDecls_2476_);
v_res_2479_ = lean_get_ir_extra_const_names(v_env_2474_, v_level_boxed_2477_, v_includeDecls_boxed_2478_);
return v_res_2479_;
}
}
lean_object* runtime_initialize_Lean_Compiler_IR_Format(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_ExportAttr(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_LCNF_PublicDeclsExt(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_InitAttr(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_ModPkgExt(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Format_Macro(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_LCNF_Basic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_IR_CompilerM(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Compiler_IR_Format(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_ExportAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_PublicDeclsExt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_InitAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_ModPkgExt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Format_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_();
if (lean_io_result_is_error(res)) return res;
l_Lean_IR_declMapExt = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_IR_declMapExt);
lean_dec_ref(res);
res = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_();
if (lean_io_result_is_error(res)) return res;
l_Lean_IR_sorryDepExt = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_IR_sorryDepExt);
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_IR_CompilerM(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Compiler_IR_Format(uint8_t builtin);
lean_object* initialize_Lean_Compiler_ExportAttr(uint8_t builtin);
lean_object* initialize_Lean_Compiler_LCNF_PublicDeclsExt(uint8_t builtin);
lean_object* initialize_Lean_Compiler_InitAttr(uint8_t builtin);
lean_object* initialize_Lean_Compiler_ModPkgExt(uint8_t builtin);
lean_object* initialize_Init_Data_Format_Macro(uint8_t builtin);
lean_object* initialize_Lean_Compiler_LCNF_Basic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_IR_CompilerM(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Compiler_IR_Format(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_ExportAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_LCNF_PublicDeclsExt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_InitAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_ModPkgExt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Format_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_LCNF_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_IR_CompilerM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_IR_CompilerM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_IR_CompilerM(builtin);
}
#ifdef __cplusplus
}
#endif
