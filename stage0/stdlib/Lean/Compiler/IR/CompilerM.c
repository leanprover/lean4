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
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_SimplePersistentEnvExtension_replayOfFilter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Name_quickLt(lean_object*, lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_getExportNameFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_isDeclMeta(lean_object*, lean_object*);
uint8_t l_Lean_Compiler_LCNF_isDeclPublic(lean_object*, lean_object*);
uint8_t l_Lean_Compiler_LCNF_isBoxedName(lean_object*);
lean_object* l_Lean_Name_getPrefix(lean_object*);
uint8_t l_Lean_isExtern(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_array_uswap(lean_object*, size_t, size_t);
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
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_PersistentEnvExtension_getModuleIREntries___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l_Lean_PersistentEnvExtension_getModuleEntries___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
extern lean_object* l_Lean_regularInitAttr;
lean_object* l_Lean_getInitFnNameForCore_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_Lean_getSymbolStem(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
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
lean_object* l_Lean_IR_Decl_name___boxed(lean_object*);
lean_object* l_Lean_findSortedByNameCore_x3f___redArg(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Std_Format_defWidth;
lean_object* l_Std_Format_pretty(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_builtinInitAttr;
lean_object* l_Lean_Compiler_LCNF_mkBoxedName(lean_object*);
extern lean_object* l___private_Lean_Compiler_ModPkgExt_0__Lean_modPkgExt;
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
static const lean_closure_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findAtSorted_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_IR_Decl_name___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findAtSorted_x3f___closed__0 = (const lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findAtSorted_x3f___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findAtSorted_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findAtSorted_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__0_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__0_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2____boxed(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2___redArg(lean_object*, size_t, size_t, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__1_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__1_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__2_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__4_spec__5___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__4_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__4___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2____boxed(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__4___closed__0_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__4___closed__0_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__4_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__4_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6_spec__8_spec__9___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6_spec__8___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6_spec__9___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__5_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__0_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__0_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2____boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__0_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__0_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__1_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__1_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2____boxed, .m_arity = 4, .m_num_fixed = 1, .m_objs = {((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__0_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value)} };
static const lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__1_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__1_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__2_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__2_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__2_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__2_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__3_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2____boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__3_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__3_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__4_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__4_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2____boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__4_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__4_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__5_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__5_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__5_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__5_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__6_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__6_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__6_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__7_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "declMapExt"};
static const lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__7_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__7_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__8_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__6_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__8_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__8_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value_aux_0),((lean_object*)&l_Lean_IR_log___closed__1_value),LEAN_SCALAR_PTR_LITERAL(225, 220, 115, 150, 240, 139, 111, 12)}};
static const lean_ctor_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__8_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__8_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value_aux_1),((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__7_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(176, 236, 150, 45, 29, 146, 124, 106)}};
static const lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__8_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__8_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__9_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__1_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value)}};
static const lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__9_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__9_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__10_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*4, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_SimplePersistentEnvExtension_replayOfFilter___boxed, .m_arity = 7, .m_num_fixed = 4, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__3_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__5_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value)} };
static const lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__10_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__10_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__11_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__10_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value)}};
static const lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__11_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__11_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__12_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*7 + 8, .m_other = 7, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__8_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__5_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__4_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__2_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__9_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__11_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__12_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__12_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2(lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__4(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6_spec__8(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6_spec__9(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6_spec__8_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_declMapExt;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__0_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__1_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__1_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__2_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_(lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2____boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0___redArg(lean_object*, size_t, size_t, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__4___closed__0_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__4___closed__0_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__4___closed__0_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__4___closed__1_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__4___closed__0_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__4___closed__0_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__4___closed__0_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value)}};
static const lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__4___closed__1_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__4___closed__1_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__4_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__4_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__5_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__5_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2____boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__0_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__0_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__0_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__0_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__1_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__1_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2____boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__1_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__1_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__2_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__2_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__2_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__2_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__3_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2____boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__3_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__3_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__4_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__4_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2____boxed, .m_arity = 4, .m_num_fixed = 1, .m_objs = {((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__3_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value)} };
static const lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__4_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__4_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__5_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__5_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2____boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__5_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__5_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__6_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "sorryDepExt"};
static const lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__6_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__6_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__7_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__6_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__7_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__7_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value_aux_0),((lean_object*)&l_Lean_IR_log___closed__1_value),LEAN_SCALAR_PTR_LITERAL(225, 220, 115, 150, 240, 139, 111, 12)}};
static const lean_ctor_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__7_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__7_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value_aux_1),((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__6_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(66, 157, 135, 25, 110, 99, 180, 249)}};
static const lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__7_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__7_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__8_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__4_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value)}};
static const lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__8_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__8_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__9_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*4, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_SimplePersistentEnvExtension_replayOfFilter___boxed, .m_arity = 7, .m_num_fixed = 4, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__5_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__0_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value)} };
static const lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__9_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__9_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__10_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__9_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value)}};
static const lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__10_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__10_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__11_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*7 + 8, .m_other = 7, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__7_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__0_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__1_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__2_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__8_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__10_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__11_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__11_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__value;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0(lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_go___at___00Lean_findSortedByNameCore_x3f___at___00Lean_IR_findEnvDecl_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_go___at___00Lean_findSortedByNameCore_x3f___at___00Lean_IR_findEnvDecl_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_goUSize___at___00Lean_findSortedByNameCore_x3f___at___00Lean_IR_findEnvDecl_spec__1_spec__3___redArg(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_goUSize___at___00Lean_findSortedByNameCore_x3f___at___00Lean_IR_findEnvDecl_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findSortedByNameCore_x3f___at___00Lean_IR_findEnvDecl_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findSortedByNameCore_x3f___at___00Lean_IR_findEnvDecl_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_go___at___00Lean_findSortedByNameCore_x3f___at___00Lean_IR_findEnvDecl_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_go___at___00Lean_findSortedByNameCore_x3f___at___00Lean_IR_findEnvDecl_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_goUSize___at___00Lean_findSortedByNameCore_x3f___at___00Lean_IR_findEnvDecl_spec__1_spec__3(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_goUSize___at___00Lean_findSortedByNameCore_x3f___at___00Lean_IR_findEnvDecl_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
v___x_174_ = lean_alloc_ctor(4, 2, 0);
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
v___x_221_ = lean_alloc_ctor(10, 3, 0);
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
v___x_254_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_254_, 0, v___x_253_);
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
lean_object* v___y_419_; lean_object* v_f_422_; 
v_f_422_ = lean_ctor_get(v_a_416_, 0);
v___y_419_ = v_f_422_;
goto v___jp_418_;
v___jp_418_:
{
lean_object* v_f_420_; uint8_t v___x_421_; 
v_f_420_ = lean_ctor_get(v_b_417_, 0);
v___x_421_ = l_Lean_Name_quickLt(v___y_419_, v_f_420_);
return v___x_421_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_declLt___boxed(lean_object* v_a_423_, lean_object* v_b_424_){
_start:
{
uint8_t v_res_425_; lean_object* v_r_426_; 
v_res_425_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_declLt(v_a_423_, v_b_424_);
lean_dec_ref(v_b_424_);
lean_dec_ref(v_a_423_);
v_r_426_ = lean_box(v_res_425_);
return v_r_426_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_sortDecls(lean_object* v_decls_428_){
_start:
{
lean_object* v___x_429_; lean_object* v___x_430_; uint8_t v___x_431_; 
v___x_429_ = lean_array_get_size(v_decls_428_);
v___x_430_ = lean_unsigned_to_nat(0u);
v___x_431_ = lean_nat_dec_eq(v___x_429_, v___x_430_);
if (v___x_431_ == 0)
{
lean_object* v___x_432_; lean_object* v___y_434_; lean_object* v___y_435_; lean_object* v___x_443_; lean_object* v___x_444_; lean_object* v___y_446_; uint8_t v___x_448_; 
v___x_432_ = ((lean_object*)(l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_sortDecls___closed__0));
v___x_443_ = lean_unsigned_to_nat(1u);
v___x_444_ = lean_nat_sub(v___x_429_, v___x_443_);
v___x_448_ = lean_nat_dec_le(v___x_430_, v___x_444_);
if (v___x_448_ == 0)
{
lean_inc(v___x_444_);
v___y_446_ = v___x_444_;
goto v___jp_445_;
}
else
{
v___y_446_ = v___x_430_;
goto v___jp_445_;
}
v___jp_433_:
{
size_t v___x_436_; lean_object* v___x_437_; uint8_t v___x_438_; 
v___x_436_ = lean_usize_of_nat(v___x_429_);
v___x_437_ = lean_usize_to_nat(v___x_436_);
v___x_438_ = lean_nat_dec_eq(v___x_437_, v___x_429_);
lean_dec(v___x_437_);
if (v___x_438_ == 0)
{
lean_object* v___x_439_; 
v___x_439_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___x_432_, v___x_429_, v_decls_428_, v___y_434_, v___y_435_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_435_);
return v___x_439_;
}
else
{
size_t v_lo_440_; size_t v_hi_441_; lean_object* v___x_442_; 
v_lo_440_ = lean_usize_of_nat(v___y_434_);
lean_dec(v___y_434_);
v_hi_441_ = lean_usize_of_nat(v___y_435_);
lean_dec(v___y_435_);
v___x_442_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort(lean_box(0), v___x_432_, v___x_429_, v_decls_428_, v_lo_440_, v_hi_441_, v_lo_440_, v_lo_440_, lean_box(0), lean_box(0), lean_box(0), lean_box(0));
return v___x_442_;
}
}
v___jp_445_:
{
uint8_t v___x_447_; 
v___x_447_ = lean_nat_dec_le(v___y_446_, v___x_444_);
if (v___x_447_ == 0)
{
lean_dec(v___x_444_);
lean_inc(v___y_446_);
v___y_434_ = v___y_446_;
v___y_435_ = v___y_446_;
goto v___jp_433_;
}
else
{
v___y_434_ = v___y_446_;
v___y_435_ = v___x_444_;
goto v___jp_433_;
}
}
}
else
{
return v_decls_428_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findAtSorted_x3f(lean_object* v_decls_450_, lean_object* v_declName_451_){
_start:
{
lean_object* v___x_452_; lean_object* v___x_453_; 
v___x_452_ = ((lean_object*)(l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findAtSorted_x3f___closed__0));
v___x_453_ = l_Lean_findSortedByNameCore_x3f___redArg(v___x_452_, v_decls_450_, v_declName_451_);
return v___x_453_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findAtSorted_x3f___boxed(lean_object* v_decls_454_, lean_object* v_declName_455_){
_start:
{
lean_object* v_res_456_; 
v_res_456_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findAtSorted_x3f(v_decls_454_, v_declName_455_);
lean_dec(v_declName_455_);
lean_dec_ref(v_decls_454_);
return v_res_456_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__0_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(lean_object* v___y_457_, lean_object* v___y_458_){
_start:
{
lean_object* v___y_460_; lean_object* v_f_463_; 
v_f_463_ = lean_ctor_get(v___y_457_, 0);
v___y_460_ = v_f_463_;
goto v___jp_459_;
v___jp_459_:
{
lean_object* v_f_461_; uint8_t v___x_462_; 
v_f_461_ = lean_ctor_get(v___y_458_, 0);
v___x_462_ = l_Lean_Name_quickLt(v___y_460_, v_f_461_);
return v___x_462_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__0_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2____boxed(lean_object* v___y_464_, lean_object* v___y_465_){
_start:
{
uint8_t v_res_466_; lean_object* v_r_467_; 
v_res_466_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__0_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(v___y_464_, v___y_465_);
lean_dec_ref(v___y_465_);
lean_dec_ref(v___y_464_);
v_r_467_ = lean_box(v_res_466_);
return v_r_467_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0_spec__0(lean_object* v_env_474_, lean_object* v_as_475_, size_t v_i_476_, size_t v_stop_477_, lean_object* v_b_478_){
_start:
{
lean_object* v___y_480_; lean_object* v___y_485_; lean_object* v___y_486_; lean_object* v___y_487_; uint8_t v___x_491_; 
v___x_491_ = lean_usize_dec_eq(v_i_476_, v_stop_477_);
if (v___x_491_ == 0)
{
lean_object* v___x_492_; lean_object* v___y_508_; lean_object* v_f_516_; 
v___x_492_ = lean_array_uget_borrowed(v_as_475_, v_i_476_);
v_f_516_ = lean_ctor_get(v___x_492_, 0);
lean_inc(v_f_516_);
v___y_508_ = v_f_516_;
goto v___jp_507_;
v___jp_493_:
{
if (lean_obj_tag(v___x_492_) == 0)
{
lean_object* v_f_494_; lean_object* v_xs_495_; lean_object* v_type_496_; lean_object* v___x_497_; 
v_f_494_ = lean_ctor_get(v___x_492_, 0);
v_xs_495_ = lean_ctor_get(v___x_492_, 1);
v_type_496_ = lean_ctor_get(v___x_492_, 2);
lean_inc(v_f_494_);
v___x_497_ = l_Lean_getExportNameFor_x3f(v_env_474_, v_f_494_);
if (lean_obj_tag(v___x_497_) == 1)
{
lean_object* v_val_498_; 
v_val_498_ = lean_ctor_get(v___x_497_, 0);
lean_inc(v_val_498_);
lean_dec_ref_known(v___x_497_, 1);
if (lean_obj_tag(v_val_498_) == 1)
{
lean_object* v_str_499_; lean_object* v___x_500_; lean_object* v___x_501_; lean_object* v___x_502_; lean_object* v___x_503_; lean_object* v___x_504_; lean_object* v___x_505_; 
v_str_499_ = lean_ctor_get(v_val_498_, 1);
lean_inc_ref(v_str_499_);
lean_dec_ref_known(v_val_498_, 2);
v___x_500_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0_spec__0___closed__2));
v___x_501_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_501_, 0, v___x_500_);
lean_ctor_set(v___x_501_, 1, v_str_499_);
v___x_502_ = lean_box(0);
v___x_503_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_503_, 0, v___x_501_);
lean_ctor_set(v___x_503_, 1, v___x_502_);
lean_inc(v_type_496_);
lean_inc_ref(v_xs_495_);
lean_inc(v_f_494_);
v___x_504_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_504_, 0, v_f_494_);
lean_ctor_set(v___x_504_, 1, v_xs_495_);
lean_ctor_set(v___x_504_, 2, v_type_496_);
lean_ctor_set(v___x_504_, 3, v___x_503_);
v___x_505_ = lean_array_push(v_b_478_, v___x_504_);
v___y_480_ = v___x_505_;
goto v___jp_479_;
}
else
{
lean_dec(v_val_498_);
lean_inc(v_type_496_);
lean_inc_ref(v_xs_495_);
lean_inc(v_f_494_);
v___y_485_ = v_f_494_;
v___y_486_ = v_xs_495_;
v___y_487_ = v_type_496_;
goto v___jp_484_;
}
}
else
{
lean_dec(v___x_497_);
lean_inc(v_type_496_);
lean_inc_ref(v_xs_495_);
lean_inc(v_f_494_);
v___y_485_ = v_f_494_;
v___y_486_ = v_xs_495_;
v___y_487_ = v_type_496_;
goto v___jp_484_;
}
}
else
{
lean_object* v___x_506_; 
lean_inc(v___x_492_);
v___x_506_ = lean_array_push(v_b_478_, v___x_492_);
v___y_480_ = v___x_506_;
goto v___jp_479_;
}
}
v___jp_507_:
{
uint8_t v___x_509_; 
v___x_509_ = l_Lean_isDeclMeta(v_env_474_, v___y_508_);
if (v___x_509_ == 0)
{
uint8_t v___x_510_; 
v___x_510_ = l_Lean_Compiler_LCNF_isDeclPublic(v_env_474_, v___y_508_);
if (v___x_510_ == 0)
{
lean_dec(v___y_508_);
v___y_480_ = v_b_478_;
goto v___jp_479_;
}
else
{
uint8_t v___x_511_; 
v___x_511_ = l_Lean_Compiler_LCNF_isBoxedName(v___y_508_);
if (v___x_511_ == 0)
{
lean_dec(v___y_508_);
goto v___jp_493_;
}
else
{
lean_object* v___x_512_; uint8_t v___x_513_; 
v___x_512_ = l_Lean_Name_getPrefix(v___y_508_);
lean_dec(v___y_508_);
v___x_513_ = l_Lean_isExtern(v_env_474_, v___x_512_);
if (v___x_513_ == 0)
{
goto v___jp_493_;
}
else
{
lean_object* v___x_514_; 
lean_inc(v___x_492_);
v___x_514_ = lean_array_push(v_b_478_, v___x_492_);
v___y_480_ = v___x_514_;
goto v___jp_479_;
}
}
}
}
else
{
lean_object* v___x_515_; 
lean_dec(v___y_508_);
lean_inc(v___x_492_);
v___x_515_ = lean_array_push(v_b_478_, v___x_492_);
v___y_480_ = v___x_515_;
goto v___jp_479_;
}
}
}
else
{
return v_b_478_;
}
v___jp_479_:
{
size_t v___x_481_; size_t v___x_482_; 
v___x_481_ = ((size_t)1ULL);
v___x_482_ = lean_usize_add(v_i_476_, v___x_481_);
v_i_476_ = v___x_482_;
v_b_478_ = v___y_480_;
goto _start;
}
v___jp_484_:
{
lean_object* v___x_488_; lean_object* v___x_489_; lean_object* v___x_490_; 
v___x_488_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0_spec__0___closed__0));
v___x_489_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_489_, 0, v___y_485_);
lean_ctor_set(v___x_489_, 1, v___y_486_);
lean_ctor_set(v___x_489_, 2, v___y_487_);
lean_ctor_set(v___x_489_, 3, v___x_488_);
v___x_490_ = lean_array_push(v_b_478_, v___x_489_);
v___y_480_ = v___x_490_;
goto v___jp_479_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object* v_env_517_, lean_object* v_as_518_, lean_object* v_i_519_, lean_object* v_stop_520_, lean_object* v_b_521_){
_start:
{
size_t v_i_boxed_522_; size_t v_stop_boxed_523_; lean_object* v_res_524_; 
v_i_boxed_522_ = lean_unbox_usize(v_i_519_);
lean_dec(v_i_519_);
v_stop_boxed_523_ = lean_unbox_usize(v_stop_520_);
lean_dec(v_stop_520_);
v_res_524_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0_spec__0(v_env_517_, v_as_518_, v_i_boxed_522_, v_stop_boxed_523_, v_b_521_);
lean_dec_ref(v_as_518_);
lean_dec_ref(v_env_517_);
return v_res_524_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0(lean_object* v_env_527_, lean_object* v_as_528_, lean_object* v_start_529_, lean_object* v_stop_530_){
_start:
{
lean_object* v___x_531_; uint8_t v___x_532_; 
v___x_531_ = ((lean_object*)(l_Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0___closed__0));
v___x_532_ = lean_nat_dec_lt(v_start_529_, v_stop_530_);
if (v___x_532_ == 0)
{
return v___x_531_;
}
else
{
lean_object* v___x_533_; uint8_t v___x_534_; 
v___x_533_ = lean_array_get_size(v_as_528_);
v___x_534_ = lean_nat_dec_le(v_stop_530_, v___x_533_);
if (v___x_534_ == 0)
{
uint8_t v___x_535_; 
v___x_535_ = lean_nat_dec_lt(v_start_529_, v___x_533_);
if (v___x_535_ == 0)
{
return v___x_531_;
}
else
{
size_t v___x_536_; size_t v___x_537_; lean_object* v___x_538_; 
v___x_536_ = lean_usize_of_nat(v_start_529_);
v___x_537_ = lean_usize_of_nat(v___x_533_);
v___x_538_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0_spec__0(v_env_527_, v_as_528_, v___x_536_, v___x_537_, v___x_531_);
return v___x_538_;
}
}
else
{
size_t v___x_539_; size_t v___x_540_; lean_object* v___x_541_; 
v___x_539_ = lean_usize_of_nat(v_start_529_);
v___x_540_ = lean_usize_of_nat(v_stop_530_);
v___x_541_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0_spec__0(v_env_527_, v_as_528_, v___x_539_, v___x_540_, v___x_531_);
return v___x_541_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0___boxed(lean_object* v_env_542_, lean_object* v_as_543_, lean_object* v_start_544_, lean_object* v_stop_545_){
_start:
{
lean_object* v_res_546_; 
v_res_546_ = l_Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0(v_env_542_, v_as_543_, v_start_544_, v_stop_545_);
lean_dec(v_stop_545_);
lean_dec(v_start_544_);
lean_dec_ref(v_as_543_);
lean_dec_ref(v_env_542_);
return v_res_546_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__1(lean_object* v_x_547_, lean_object* v_x_548_){
_start:
{
if (!lean_is_scalar(v_x_548_))
{
lean_object* v_head_549_; lean_object* v_tail_550_; lean_object* v___x_551_; 
v_head_549_ = lean_ctor_get(v_x_548_, 0);
lean_inc(v_head_549_);
v_tail_550_ = lean_ctor_get(v_x_548_, 1);
lean_inc(v_tail_550_);
lean_dec_ref_known(v_x_548_, 2);
v___x_551_ = lean_array_push(v_x_547_, v_head_549_);
v_x_547_ = v___x_551_;
v_x_548_ = v_tail_550_;
goto _start;
}
else
{
return v_x_547_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2___redArg(lean_object* v_as_553_, size_t v_lo_554_, size_t v_hi_555_, size_t v_i_556_, size_t v_k_557_){
_start:
{
uint8_t v___x_558_; 
v___x_558_ = lean_usize_dec_lt(v_k_557_, v_hi_555_);
if (v___x_558_ == 0)
{
uint8_t v___x_559_; 
v___x_559_ = lean_usize_dec_eq(v_lo_554_, v_hi_555_);
if (v___x_559_ == 0)
{
lean_object* v_as_560_; uint8_t v___x_561_; 
v_as_560_ = lean_array_uswap(v_as_553_, v_i_556_, v_hi_555_);
v___x_561_ = lean_usize_dec_le(v_hi_555_, v_i_556_);
if (v___x_561_ == 0)
{
lean_object* v___x_562_; size_t v___x_563_; size_t v___x_564_; 
v___x_562_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2___redArg(v_as_560_, v_lo_554_, v_i_556_, v_lo_554_, v_lo_554_);
v___x_563_ = ((size_t)1ULL);
v___x_564_ = lean_usize_add(v_i_556_, v___x_563_);
v_as_553_ = v___x_562_;
v_lo_554_ = v___x_564_;
v_i_556_ = v___x_564_;
v_k_557_ = v___x_564_;
goto _start;
}
else
{
return v_as_560_;
}
}
else
{
return v_as_553_;
}
}
else
{
lean_object* v___y_567_; uint8_t v___x_579_; 
v___x_579_ = lean_usize_dec_eq(v_k_557_, v_lo_554_);
if (v___x_579_ == 0)
{
v___y_567_ = v_as_553_;
goto v___jp_566_;
}
else
{
size_t v___x_580_; size_t v___x_581_; size_t v___x_582_; size_t v_mid_583_; lean_object* v___y_585_; lean_object* v___y_591_; lean_object* v___x_596_; lean_object* v___x_597_; uint8_t v___x_598_; 
v___x_580_ = lean_usize_sub(v_hi_555_, v_lo_554_);
v___x_581_ = ((size_t)1ULL);
v___x_582_ = lean_usize_shift_right(v___x_580_, v___x_581_);
v_mid_583_ = lean_usize_add(v_lo_554_, v___x_582_);
v___x_596_ = lean_array_uget_borrowed(v_as_553_, v_mid_583_);
v___x_597_ = lean_array_uget_borrowed(v_as_553_, v_lo_554_);
v___x_598_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__0_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(v___x_596_, v___x_597_);
if (v___x_598_ == 0)
{
v___y_591_ = v_as_553_;
goto v___jp_590_;
}
else
{
lean_object* v___x_599_; 
v___x_599_ = lean_array_uswap(v_as_553_, v_lo_554_, v_mid_583_);
v___y_591_ = v___x_599_;
goto v___jp_590_;
}
v___jp_584_:
{
lean_object* v___x_586_; lean_object* v___x_587_; uint8_t v___x_588_; 
v___x_586_ = lean_array_uget_borrowed(v___y_585_, v_mid_583_);
v___x_587_ = lean_array_uget_borrowed(v___y_585_, v_hi_555_);
v___x_588_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__0_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(v___x_586_, v___x_587_);
if (v___x_588_ == 0)
{
v___y_567_ = v___y_585_;
goto v___jp_566_;
}
else
{
lean_object* v___x_589_; 
v___x_589_ = lean_array_uswap(v___y_585_, v_mid_583_, v_hi_555_);
v___y_567_ = v___x_589_;
goto v___jp_566_;
}
}
v___jp_590_:
{
lean_object* v___x_592_; lean_object* v___x_593_; uint8_t v___x_594_; 
v___x_592_ = lean_array_uget_borrowed(v___y_591_, v_hi_555_);
v___x_593_ = lean_array_uget_borrowed(v___y_591_, v_lo_554_);
v___x_594_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__0_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(v___x_592_, v___x_593_);
if (v___x_594_ == 0)
{
v___y_585_ = v___y_591_;
goto v___jp_584_;
}
else
{
lean_object* v___x_595_; 
v___x_595_ = lean_array_uswap(v___y_591_, v_lo_554_, v_hi_555_);
v___y_585_ = v___x_595_;
goto v___jp_584_;
}
}
}
v___jp_566_:
{
lean_object* v___x_568_; lean_object* v___x_569_; uint8_t v___x_570_; 
v___x_568_ = lean_array_uget_borrowed(v___y_567_, v_k_557_);
v___x_569_ = lean_array_uget_borrowed(v___y_567_, v_hi_555_);
v___x_570_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__0_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(v___x_568_, v___x_569_);
if (v___x_570_ == 0)
{
size_t v___x_571_; size_t v___x_572_; 
v___x_571_ = ((size_t)1ULL);
v___x_572_ = lean_usize_add(v_k_557_, v___x_571_);
v_as_553_ = v___y_567_;
v_k_557_ = v___x_572_;
goto _start;
}
else
{
lean_object* v___x_574_; size_t v___x_575_; size_t v___x_576_; size_t v___x_577_; 
v___x_574_ = lean_array_uswap(v___y_567_, v_i_556_, v_k_557_);
v___x_575_ = ((size_t)1ULL);
v___x_576_ = lean_usize_add(v_i_556_, v___x_575_);
v___x_577_ = lean_usize_add(v_k_557_, v___x_575_);
v_as_553_ = v___x_574_;
v_i_556_ = v___x_576_;
v_k_557_ = v___x_577_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2___redArg___boxed(lean_object* v_as_600_, lean_object* v_lo_601_, lean_object* v_hi_602_, lean_object* v_i_603_, lean_object* v_k_604_){
_start:
{
size_t v_lo_boxed_605_; size_t v_hi_boxed_606_; size_t v_i_boxed_607_; size_t v_k_boxed_608_; lean_object* v_res_609_; 
v_lo_boxed_605_ = lean_unbox_usize(v_lo_601_);
lean_dec(v_lo_601_);
v_hi_boxed_606_ = lean_unbox_usize(v_hi_602_);
lean_dec(v_hi_602_);
v_i_boxed_607_ = lean_unbox_usize(v_i_603_);
lean_dec(v_i_603_);
v_k_boxed_608_ = lean_unbox_usize(v_k_604_);
lean_dec(v_k_604_);
v_res_609_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2___redArg(v_as_600_, v_lo_boxed_605_, v_hi_boxed_606_, v_i_boxed_607_, v_k_boxed_608_);
return v_res_609_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__1_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(lean_object* v___f_610_, lean_object* v_env_611_, lean_object* v_s_612_, lean_object* v_entries_613_){
_start:
{
lean_object* v___y_615_; lean_object* v___x_623_; lean_object* v___x_624_; lean_object* v_decls_625_; lean_object* v___x_626_; lean_object* v___y_628_; lean_object* v___y_629_; uint8_t v___x_637_; 
v___x_623_ = lean_unsigned_to_nat(0u);
v___x_624_ = ((lean_object*)(l_Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0___closed__0));
v_decls_625_ = l_List_foldl___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__1(v___x_624_, v_entries_613_);
v___x_626_ = lean_array_get_size(v_decls_625_);
v___x_637_ = lean_nat_dec_eq(v___x_626_, v___x_623_);
if (v___x_637_ == 0)
{
lean_object* v___x_638_; lean_object* v___x_639_; lean_object* v___y_641_; uint8_t v___x_643_; 
v___x_638_ = lean_unsigned_to_nat(1u);
v___x_639_ = lean_nat_sub(v___x_626_, v___x_638_);
v___x_643_ = lean_nat_dec_le(v___x_623_, v___x_639_);
if (v___x_643_ == 0)
{
lean_inc(v___x_639_);
v___y_641_ = v___x_639_;
goto v___jp_640_;
}
else
{
v___y_641_ = v___x_623_;
goto v___jp_640_;
}
v___jp_640_:
{
uint8_t v___x_642_; 
v___x_642_ = lean_nat_dec_le(v___y_641_, v___x_639_);
if (v___x_642_ == 0)
{
lean_dec(v___x_639_);
lean_inc(v___y_641_);
v___y_628_ = v___y_641_;
v___y_629_ = v___y_641_;
goto v___jp_627_;
}
else
{
v___y_628_ = v___y_641_;
v___y_629_ = v___x_639_;
goto v___jp_627_;
}
}
}
else
{
lean_dec_ref(v___f_610_);
v___y_615_ = v_decls_625_;
goto v___jp_614_;
}
v___jp_614_:
{
lean_object* v___x_616_; uint8_t v_isModule_617_; 
v___x_616_ = l_Lean_Environment_header(v_env_611_);
v_isModule_617_ = lean_ctor_get_uint8(v___x_616_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_616_);
if (v_isModule_617_ == 0)
{
lean_object* v___x_618_; 
lean_inc_ref_n(v___y_615_, 2);
v___x_618_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_618_, 0, v___y_615_);
lean_ctor_set(v___x_618_, 1, v___y_615_);
lean_ctor_set(v___x_618_, 2, v___y_615_);
return v___x_618_;
}
else
{
lean_object* v___x_619_; lean_object* v___x_620_; lean_object* v___x_621_; lean_object* v___x_622_; 
v___x_619_ = lean_unsigned_to_nat(0u);
v___x_620_ = lean_array_get_size(v___y_615_);
v___x_621_ = l_Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0(v_env_611_, v___y_615_, v___x_619_, v___x_620_);
lean_dec_ref(v___y_615_);
lean_inc_ref_n(v___x_621_, 2);
v___x_622_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_622_, 0, v___x_621_);
lean_ctor_set(v___x_622_, 1, v___x_621_);
lean_ctor_set(v___x_622_, 2, v___x_621_);
return v___x_622_;
}
}
v___jp_627_:
{
size_t v___x_630_; lean_object* v___x_631_; uint8_t v___x_632_; 
v___x_630_ = lean_usize_of_nat(v___x_626_);
v___x_631_ = lean_usize_to_nat(v___x_630_);
v___x_632_ = lean_nat_dec_eq(v___x_631_, v___x_626_);
lean_dec(v___x_631_);
if (v___x_632_ == 0)
{
lean_object* v___x_633_; 
v___x_633_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_610_, v___x_626_, v_decls_625_, v___y_628_, v___y_629_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_629_);
v___y_615_ = v___x_633_;
goto v___jp_614_;
}
else
{
size_t v_lo_634_; size_t v_hi_635_; lean_object* v___x_636_; 
lean_dec_ref(v___f_610_);
v_lo_634_ = lean_usize_of_nat(v___y_628_);
lean_dec(v___y_628_);
v_hi_635_ = lean_usize_of_nat(v___y_629_);
lean_dec(v___y_629_);
v___x_636_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2___redArg(v_decls_625_, v_lo_634_, v_hi_635_, v_lo_634_, v_lo_634_);
v___y_615_ = v___x_636_;
goto v___jp_614_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__1_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2____boxed(lean_object* v___f_644_, lean_object* v_env_645_, lean_object* v_s_646_, lean_object* v_entries_647_){
_start:
{
lean_object* v_res_648_; 
v_res_648_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__1_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(v___f_644_, v_env_645_, v_s_646_, v_entries_647_);
lean_dec_ref(v_s_646_);
lean_dec_ref(v_env_645_);
return v_res_648_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__2_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(lean_object* v_es_649_){
_start:
{
lean_object* v___x_650_; 
v___x_650_ = lean_array_mk(v_es_649_);
return v___x_650_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__4_spec__5___redArg(lean_object* v_keys_651_, lean_object* v_k_652_, uint8_t v_miss_653_, size_t v_i_654_){
_start:
{
size_t v___x_655_; uint8_t v___x_656_; 
v___x_655_ = lean_array_size(v_keys_651_);
v___x_656_ = lean_usize_dec_lt(v_i_654_, v___x_655_);
if (v___x_656_ == 0)
{
return v_miss_653_;
}
else
{
lean_object* v_key_657_; uint8_t v___x_658_; 
v_key_657_ = lean_array_uget_borrowed(v_keys_651_, v_i_654_);
v___x_658_ = lean_name_eq(v_k_652_, v_key_657_);
if (v___x_658_ == 0)
{
size_t v___x_659_; size_t v___x_660_; 
v___x_659_ = ((size_t)1ULL);
v___x_660_ = lean_usize_add(v_i_654_, v___x_659_);
v_i_654_ = v___x_660_;
goto _start;
}
else
{
return v___x_658_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__4_spec__5___redArg___boxed(lean_object* v_keys_662_, lean_object* v_k_663_, lean_object* v_miss_664_, lean_object* v_i_665_){
_start:
{
uint8_t v_miss_boxed_666_; size_t v_i_boxed_667_; uint8_t v_res_668_; lean_object* v_r_669_; 
v_miss_boxed_666_ = lean_unbox(v_miss_664_);
v_i_boxed_667_ = lean_unbox_usize(v_i_665_);
lean_dec(v_i_665_);
v_res_668_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__4_spec__5___redArg(v_keys_662_, v_k_663_, v_miss_boxed_666_, v_i_boxed_667_);
lean_dec(v_k_663_);
lean_dec_ref(v_keys_662_);
v_r_669_ = lean_box(v_res_668_);
return v_r_669_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__4___redArg(lean_object* v_x_670_, size_t v_x_671_, lean_object* v_x_672_){
_start:
{
if (lean_ptr_tag(v_x_670_) == 0)
{
lean_object* v_es_673_; lean_object* v___x_674_; size_t v___x_675_; size_t v___x_676_; lean_object* v_j_677_; lean_object* v___x_678_; 
v_es_673_ = lean_ctor_get(v_x_670_, 0);
v___x_674_ = lean_box(2);
v___x_675_ = ((size_t)31ULL);
v___x_676_ = lean_usize_land(v_x_671_, v___x_675_);
v_j_677_ = lean_usize_to_nat(v___x_676_);
v___x_678_ = lean_array_get_borrowed(v___x_674_, v_es_673_, v_j_677_);
lean_dec(v_j_677_);
switch(lean_obj_tag(v___x_678_))
{
case 0:
{
lean_object* v_key_679_; uint8_t v___x_680_; 
v_key_679_ = lean_ctor_get(v___x_678_, 0);
v___x_680_ = lean_name_eq(v_x_672_, v_key_679_);
return v___x_680_;
}
case 1:
{
lean_object* v_node_681_; size_t v___x_682_; size_t v___x_683_; 
v_node_681_ = lean_ctor_get(v___x_678_, 0);
v___x_682_ = ((size_t)5ULL);
v___x_683_ = lean_usize_shift_right(v_x_671_, v___x_682_);
v_x_670_ = v_node_681_;
v_x_671_ = v___x_683_;
goto _start;
}
case 2:
{
uint8_t v___x_685_; 
v___x_685_ = 0;
return v___x_685_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_686_; uint8_t v___x_687_; size_t v_i_688_; uint8_t v___x_689_; 
v_ks_686_ = lean_ctor_get(v_x_670_, 0);
v___x_687_ = 0;
v_i_688_ = ((size_t)0ULL);
v___x_689_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__4_spec__5___redArg(v_ks_686_, v_x_672_, v___x_687_, v_i_688_);
return v___x_689_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__4___redArg___boxed(lean_object* v_x_690_, lean_object* v_x_691_, lean_object* v_x_692_){
_start:
{
size_t v_x_1981__boxed_693_; uint8_t v_res_694_; lean_object* v_r_695_; 
v_x_1981__boxed_693_ = lean_unbox_usize(v_x_691_);
lean_dec(v_x_691_);
v_res_694_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__4___redArg(v_x_690_, v_x_1981__boxed_693_, v_x_692_);
lean_dec(v_x_692_);
lean_dec_ref(v_x_690_);
v_r_695_ = lean_box(v_res_694_);
return v_r_695_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3___redArg(lean_object* v_x_696_, lean_object* v_x_697_){
_start:
{
uint64_t v___y_699_; 
if (lean_obj_tag(v_x_697_) == 0)
{
uint64_t v___x_702_; 
v___x_702_ = 1723ULL;
v___y_699_ = v___x_702_;
goto v___jp_698_;
}
else
{
uint64_t v_hash_703_; 
v_hash_703_ = lean_ctor_get_uint64(v_x_697_, sizeof(void*)*2);
v___y_699_ = v_hash_703_;
goto v___jp_698_;
}
v___jp_698_:
{
size_t v___x_700_; uint8_t v___x_701_; 
v___x_700_ = lean_uint64_to_usize(v___y_699_);
v___x_701_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__4___redArg(v_x_696_, v___x_700_, v_x_697_);
return v___x_701_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3___redArg___boxed(lean_object* v_x_704_, lean_object* v_x_705_){
_start:
{
uint8_t v_res_706_; lean_object* v_r_707_; 
v_res_706_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3___redArg(v_x_704_, v_x_705_);
lean_dec(v_x_705_);
lean_dec_ref(v_x_704_);
v_r_707_ = lean_box(v_res_706_);
return v_r_707_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(lean_object* v_x1_708_, lean_object* v_x2_709_){
_start:
{
lean_object* v___y_711_; lean_object* v_f_715_; 
v_f_715_ = lean_ctor_get(v_x2_709_, 0);
v___y_711_ = v_f_715_;
goto v___jp_710_;
v___jp_710_:
{
uint8_t v___x_712_; 
v___x_712_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3___redArg(v_x1_708_, v___y_711_);
if (v___x_712_ == 0)
{
uint8_t v___x_713_; 
v___x_713_ = 1;
return v___x_713_;
}
else
{
uint8_t v___x_714_; 
v___x_714_ = 0;
return v___x_714_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2____boxed(lean_object* v_x1_716_, lean_object* v_x2_717_){
_start:
{
uint8_t v_res_718_; lean_object* v_r_719_; 
v_res_718_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(v_x1_716_, v_x2_717_);
lean_dec_ref(v_x2_717_);
lean_dec_ref(v_x1_716_);
v_r_719_ = lean_box(v_res_718_);
return v_r_719_;
}
}
static lean_object* _init_l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__4___closed__0_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_720_; lean_object* v___x_721_; 
v___x_720_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__0);
v___x_721_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_721_, 0, v___x_720_);
return v___x_721_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__4_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(lean_object* v_x_722_){
_start:
{
lean_object* v___x_723_; 
v___x_723_ = lean_obj_once(&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__4___closed__0_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_, &l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__4___closed__0_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__4___closed__0_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_);
return v___x_723_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__4_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2____boxed(lean_object* v_x_724_){
_start:
{
lean_object* v_res_725_; 
v_res_725_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__4_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(v_x_724_);
lean_dec_ref(v_x_724_);
return v_res_725_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6_spec__8_spec__9___redArg(lean_object* v_x_726_, lean_object* v_x_727_, lean_object* v_x_728_, lean_object* v_x_729_){
_start:
{
lean_object* v_ks_730_; lean_object* v_vs_731_; lean_object* v___x_733_; uint8_t v_isShared_734_; uint8_t v_isSharedCheck_755_; 
v_ks_730_ = lean_ctor_get(v_x_726_, 0);
v_vs_731_ = lean_ctor_get(v_x_726_, 1);
v_isSharedCheck_755_ = !lean_is_exclusive(v_x_726_);
if (v_isSharedCheck_755_ == 0)
{
v___x_733_ = v_x_726_;
v_isShared_734_ = v_isSharedCheck_755_;
goto v_resetjp_732_;
}
else
{
lean_inc(v_vs_731_);
lean_inc(v_ks_730_);
lean_dec(v_x_726_);
v___x_733_ = lean_box(0);
v_isShared_734_ = v_isSharedCheck_755_;
goto v_resetjp_732_;
}
v_resetjp_732_:
{
lean_object* v___x_735_; uint8_t v___x_736_; 
v___x_735_ = lean_array_get_size(v_ks_730_);
v___x_736_ = lean_nat_dec_lt(v_x_727_, v___x_735_);
if (v___x_736_ == 0)
{
lean_object* v___x_737_; lean_object* v___x_738_; lean_object* v___x_740_; 
lean_dec(v_x_727_);
v___x_737_ = lean_array_push(v_ks_730_, v_x_728_);
v___x_738_ = lean_array_push(v_vs_731_, v_x_729_);
if (v_isShared_734_ == 0)
{
lean_ctor_set(v___x_733_, 1, v___x_738_);
lean_ctor_set(v___x_733_, 0, v___x_737_);
v___x_740_ = v___x_733_;
goto v_reusejp_739_;
}
else
{
lean_object* v_reuseFailAlloc_741_; 
v_reuseFailAlloc_741_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_741_, 0, v___x_737_);
lean_ctor_set(v_reuseFailAlloc_741_, 1, v___x_738_);
v___x_740_ = v_reuseFailAlloc_741_;
goto v_reusejp_739_;
}
v_reusejp_739_:
{
return v___x_740_;
}
}
else
{
lean_object* v_k_x27_742_; uint8_t v___x_743_; 
v_k_x27_742_ = lean_array_fget_borrowed(v_ks_730_, v_x_727_);
v___x_743_ = lean_name_eq(v_x_728_, v_k_x27_742_);
if (v___x_743_ == 0)
{
lean_object* v___x_745_; 
if (v_isShared_734_ == 0)
{
v___x_745_ = v___x_733_;
goto v_reusejp_744_;
}
else
{
lean_object* v_reuseFailAlloc_749_; 
v_reuseFailAlloc_749_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_749_, 0, v_ks_730_);
lean_ctor_set(v_reuseFailAlloc_749_, 1, v_vs_731_);
v___x_745_ = v_reuseFailAlloc_749_;
goto v_reusejp_744_;
}
v_reusejp_744_:
{
lean_object* v___x_746_; lean_object* v___x_747_; 
v___x_746_ = lean_unsigned_to_nat(1u);
v___x_747_ = lean_nat_add(v_x_727_, v___x_746_);
lean_dec(v_x_727_);
v_x_726_ = v___x_745_;
v_x_727_ = v___x_747_;
goto _start;
}
}
else
{
lean_object* v___x_750_; lean_object* v___x_751_; lean_object* v___x_753_; 
v___x_750_ = lean_array_fset(v_ks_730_, v_x_727_, v_x_728_);
v___x_751_ = lean_array_fset(v_vs_731_, v_x_727_, v_x_729_);
lean_dec(v_x_727_);
if (v_isShared_734_ == 0)
{
lean_ctor_set(v___x_733_, 1, v___x_751_);
lean_ctor_set(v___x_733_, 0, v___x_750_);
v___x_753_ = v___x_733_;
goto v_reusejp_752_;
}
else
{
lean_object* v_reuseFailAlloc_754_; 
v_reuseFailAlloc_754_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_754_, 0, v___x_750_);
lean_ctor_set(v_reuseFailAlloc_754_, 1, v___x_751_);
v___x_753_ = v_reuseFailAlloc_754_;
goto v_reusejp_752_;
}
v_reusejp_752_:
{
return v___x_753_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6_spec__8___redArg(lean_object* v_n_756_, lean_object* v_k_757_, lean_object* v_v_758_){
_start:
{
lean_object* v___x_759_; lean_object* v___x_760_; 
v___x_759_ = lean_unsigned_to_nat(0u);
v___x_760_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6_spec__8_spec__9___redArg(v_n_756_, v___x_759_, v_k_757_, v_v_758_);
return v___x_760_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6___redArg___closed__0(void){
_start:
{
lean_object* v___x_761_; 
v___x_761_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_761_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6___redArg(lean_object* v_x_762_, size_t v_x_763_, size_t v_x_764_, lean_object* v_x_765_, lean_object* v_x_766_){
_start:
{
if (lean_ptr_tag(v_x_762_) == 0)
{
lean_object* v_es_767_; size_t v___x_768_; size_t v___x_769_; lean_object* v_j_770_; lean_object* v___x_771_; uint8_t v___x_772_; 
v_es_767_ = lean_ctor_get(v_x_762_, 0);
v___x_768_ = ((size_t)31ULL);
v___x_769_ = lean_usize_land(v_x_763_, v___x_768_);
v_j_770_ = lean_usize_to_nat(v___x_769_);
v___x_771_ = lean_array_get_size(v_es_767_);
v___x_772_ = lean_nat_dec_lt(v_j_770_, v___x_771_);
if (v___x_772_ == 0)
{
lean_dec(v_j_770_);
lean_dec(v_x_766_);
lean_dec(v_x_765_);
return v_x_762_;
}
else
{
lean_object* v___x_774_; uint8_t v_isShared_775_; uint8_t v_isSharedCheck_812_; 
lean_inc_ref(v_es_767_);
v_isSharedCheck_812_ = !lean_is_exclusive(v_x_762_);
if (v_isSharedCheck_812_ == 0)
{
lean_object* v_unused_813_; 
v_unused_813_ = lean_ctor_get(v_x_762_, 0);
lean_dec(v_unused_813_);
v___x_774_ = v_x_762_;
v_isShared_775_ = v_isSharedCheck_812_;
goto v_resetjp_773_;
}
else
{
lean_dec(v_x_762_);
v___x_774_ = lean_box(0);
v_isShared_775_ = v_isSharedCheck_812_;
goto v_resetjp_773_;
}
v_resetjp_773_:
{
lean_object* v_xs_776_; lean_object* v_v_777_; lean_object* v___x_778_; lean_object* v_xs_x27_779_; lean_object* v___y_781_; 
v_xs_776_ = lean_ensure_exclusive_array(v_es_767_);
v_v_777_ = lean_array_fget_borrowed(v_xs_776_, v_j_770_);
v___x_778_ = lean_box(0);
v_xs_x27_779_ = lean_array_fset_exclusive_no_dec(v_xs_776_, v_j_770_, v___x_778_);
switch(lean_obj_tag(v_v_777_))
{
case 0:
{
lean_object* v_key_786_; lean_object* v_val_787_; lean_object* v___x_789_; uint8_t v_isShared_790_; uint8_t v_isSharedCheck_797_; 
v_key_786_ = lean_ctor_get(v_v_777_, 0);
v_val_787_ = lean_ctor_get(v_v_777_, 1);
v_isSharedCheck_797_ = !lean_is_exclusive(v_v_777_);
if (v_isSharedCheck_797_ == 0)
{
v___x_789_ = v_v_777_;
v_isShared_790_ = v_isSharedCheck_797_;
goto v_resetjp_788_;
}
else
{
lean_inc(v_val_787_);
lean_inc(v_key_786_);
lean_dec(v_v_777_);
v___x_789_ = lean_box(0);
v_isShared_790_ = v_isSharedCheck_797_;
goto v_resetjp_788_;
}
v_resetjp_788_:
{
uint8_t v___x_791_; 
v___x_791_ = lean_name_eq(v_x_765_, v_key_786_);
if (v___x_791_ == 0)
{
lean_object* v___x_792_; lean_object* v___x_793_; 
lean_del_object(v___x_789_);
v___x_792_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_786_, v_val_787_, v_x_765_, v_x_766_);
v___x_793_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_793_, 0, v___x_792_);
v___y_781_ = v___x_793_;
goto v___jp_780_;
}
else
{
lean_object* v___x_795_; 
lean_dec(v_val_787_);
lean_dec(v_key_786_);
if (v_isShared_790_ == 0)
{
lean_ctor_set(v___x_789_, 1, v_x_766_);
lean_ctor_set(v___x_789_, 0, v_x_765_);
v___x_795_ = v___x_789_;
goto v_reusejp_794_;
}
else
{
lean_object* v_reuseFailAlloc_796_; 
v_reuseFailAlloc_796_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_796_, 0, v_x_765_);
lean_ctor_set(v_reuseFailAlloc_796_, 1, v_x_766_);
v___x_795_ = v_reuseFailAlloc_796_;
goto v_reusejp_794_;
}
v_reusejp_794_:
{
v___y_781_ = v___x_795_;
goto v___jp_780_;
}
}
}
}
case 1:
{
lean_object* v_node_798_; lean_object* v___x_800_; uint8_t v_isShared_801_; uint8_t v_isSharedCheck_810_; 
v_node_798_ = lean_ctor_get(v_v_777_, 0);
v_isSharedCheck_810_ = !lean_is_exclusive(v_v_777_);
if (v_isSharedCheck_810_ == 0)
{
v___x_800_ = v_v_777_;
v_isShared_801_ = v_isSharedCheck_810_;
goto v_resetjp_799_;
}
else
{
lean_inc(v_node_798_);
lean_dec(v_v_777_);
v___x_800_ = lean_box(0);
v_isShared_801_ = v_isSharedCheck_810_;
goto v_resetjp_799_;
}
v_resetjp_799_:
{
size_t v___x_802_; size_t v___x_803_; size_t v___x_804_; size_t v___x_805_; lean_object* v___x_806_; lean_object* v___x_808_; 
v___x_802_ = ((size_t)5ULL);
v___x_803_ = lean_usize_shift_right(v_x_763_, v___x_802_);
v___x_804_ = ((size_t)1ULL);
v___x_805_ = lean_usize_add(v_x_764_, v___x_804_);
v___x_806_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6___redArg(v_node_798_, v___x_803_, v___x_805_, v_x_765_, v_x_766_);
if (v_isShared_801_ == 0)
{
lean_ctor_set(v___x_800_, 0, v___x_806_);
v___x_808_ = v___x_800_;
goto v_reusejp_807_;
}
else
{
lean_object* v_reuseFailAlloc_809_; 
v_reuseFailAlloc_809_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_809_, 0, v___x_806_);
v___x_808_ = v_reuseFailAlloc_809_;
goto v_reusejp_807_;
}
v_reusejp_807_:
{
v___y_781_ = v___x_808_;
goto v___jp_780_;
}
}
}
case 2:
{
lean_object* v___x_811_; 
v___x_811_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_811_, 0, v_x_765_);
lean_ctor_set(v___x_811_, 1, v_x_766_);
v___y_781_ = v___x_811_;
goto v___jp_780_;
}
default: LEAN_UNREACHABLE();
}
v___jp_780_:
{
lean_object* v___x_782_; lean_object* v___x_784_; 
v___x_782_ = lean_array_fset(v_xs_x27_779_, v_j_770_, v___y_781_);
lean_dec(v_j_770_);
if (v_isShared_775_ == 0)
{
lean_ctor_set(v___x_774_, 0, v___x_782_);
v___x_784_ = v___x_774_;
goto v_reusejp_783_;
}
else
{
lean_object* v_reuseFailAlloc_785_; 
v_reuseFailAlloc_785_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_785_, 0, v___x_782_);
v___x_784_ = v_reuseFailAlloc_785_;
goto v_reusejp_783_;
}
v_reusejp_783_:
{
return v___x_784_;
}
}
}
}
}
else
{
lean_object* v_ks_814_; lean_object* v_vs_815_; lean_object* v___x_817_; uint8_t v_isShared_818_; uint8_t v_isSharedCheck_833_; 
v_ks_814_ = lean_ctor_get(v_x_762_, 0);
v_vs_815_ = lean_ctor_get(v_x_762_, 1);
v_isSharedCheck_833_ = !lean_is_exclusive(v_x_762_);
if (v_isSharedCheck_833_ == 0)
{
v___x_817_ = v_x_762_;
v_isShared_818_ = v_isSharedCheck_833_;
goto v_resetjp_816_;
}
else
{
lean_inc(v_vs_815_);
lean_inc(v_ks_814_);
lean_dec(v_x_762_);
v___x_817_ = lean_box(0);
v_isShared_818_ = v_isSharedCheck_833_;
goto v_resetjp_816_;
}
v_resetjp_816_:
{
lean_object* v___x_820_; 
if (v_isShared_818_ == 0)
{
v___x_820_ = v___x_817_;
goto v_reusejp_819_;
}
else
{
lean_object* v_reuseFailAlloc_832_; 
v_reuseFailAlloc_832_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_832_, 0, v_ks_814_);
lean_ctor_set(v_reuseFailAlloc_832_, 1, v_vs_815_);
v___x_820_ = v_reuseFailAlloc_832_;
goto v_reusejp_819_;
}
v_reusejp_819_:
{
lean_object* v_newNode_821_; size_t v___x_822_; uint8_t v___x_823_; 
v_newNode_821_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6_spec__8___redArg(v___x_820_, v_x_765_, v_x_766_);
v___x_822_ = ((size_t)7ULL);
v___x_823_ = lean_usize_dec_le(v___x_822_, v_x_764_);
if (v___x_823_ == 0)
{
lean_object* v___x_824_; lean_object* v___x_825_; uint8_t v___x_826_; 
v___x_824_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_821_);
v___x_825_ = lean_unsigned_to_nat(4u);
v___x_826_ = lean_nat_dec_lt(v___x_824_, v___x_825_);
lean_dec(v___x_824_);
if (v___x_826_ == 0)
{
lean_object* v_ks_827_; lean_object* v_vs_828_; lean_object* v___x_829_; lean_object* v___x_830_; lean_object* v___x_831_; 
v_ks_827_ = lean_ctor_get(v_newNode_821_, 0);
lean_inc_ref(v_ks_827_);
v_vs_828_ = lean_ctor_get(v_newNode_821_, 1);
lean_inc_ref(v_vs_828_);
lean_dec_ref(v_newNode_821_);
v___x_829_ = lean_unsigned_to_nat(0u);
v___x_830_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6___redArg___closed__0);
v___x_831_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6_spec__9___redArg(v_x_764_, v_ks_827_, v_vs_828_, v___x_829_, v___x_830_);
lean_dec_ref(v_vs_828_);
lean_dec_ref(v_ks_827_);
return v___x_831_;
}
else
{
return v_newNode_821_;
}
}
else
{
return v_newNode_821_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6_spec__9___redArg(size_t v_depth_834_, lean_object* v_keys_835_, lean_object* v_vals_836_, lean_object* v_i_837_, lean_object* v_entries_838_){
_start:
{
lean_object* v___x_839_; uint8_t v___x_840_; 
v___x_839_ = lean_array_get_size(v_keys_835_);
v___x_840_ = lean_nat_dec_lt(v_i_837_, v___x_839_);
if (v___x_840_ == 0)
{
lean_dec(v_i_837_);
return v_entries_838_;
}
else
{
lean_object* v_k_841_; lean_object* v_v_842_; uint64_t v___y_844_; 
v_k_841_ = lean_array_fget_borrowed(v_keys_835_, v_i_837_);
v_v_842_ = lean_array_fget_borrowed(v_vals_836_, v_i_837_);
if (lean_obj_tag(v_k_841_) == 0)
{
uint64_t v___x_855_; 
v___x_855_ = 1723ULL;
v___y_844_ = v___x_855_;
goto v___jp_843_;
}
else
{
uint64_t v_hash_856_; 
v_hash_856_ = lean_ctor_get_uint64(v_k_841_, sizeof(void*)*2);
v___y_844_ = v_hash_856_;
goto v___jp_843_;
}
v___jp_843_:
{
size_t v_h_845_; size_t v___x_846_; lean_object* v___x_847_; size_t v___x_848_; size_t v___x_849_; size_t v___x_850_; size_t v_h_851_; lean_object* v___x_852_; lean_object* v___x_853_; 
v_h_845_ = lean_uint64_to_usize(v___y_844_);
v___x_846_ = ((size_t)5ULL);
v___x_847_ = lean_unsigned_to_nat(1u);
v___x_848_ = ((size_t)1ULL);
v___x_849_ = lean_usize_sub(v_depth_834_, v___x_848_);
v___x_850_ = lean_usize_mul(v___x_846_, v___x_849_);
v_h_851_ = lean_usize_shift_right(v_h_845_, v___x_850_);
v___x_852_ = lean_nat_add(v_i_837_, v___x_847_);
lean_dec(v_i_837_);
lean_inc(v_v_842_);
lean_inc(v_k_841_);
v___x_853_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6___redArg(v_entries_838_, v_h_851_, v_depth_834_, v_k_841_, v_v_842_);
v_i_837_ = v___x_852_;
v_entries_838_ = v___x_853_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6_spec__9___redArg___boxed(lean_object* v_depth_857_, lean_object* v_keys_858_, lean_object* v_vals_859_, lean_object* v_i_860_, lean_object* v_entries_861_){
_start:
{
size_t v_depth_boxed_862_; lean_object* v_res_863_; 
v_depth_boxed_862_ = lean_unbox_usize(v_depth_857_);
lean_dec(v_depth_857_);
v_res_863_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6_spec__9___redArg(v_depth_boxed_862_, v_keys_858_, v_vals_859_, v_i_860_, v_entries_861_);
lean_dec_ref(v_vals_859_);
lean_dec_ref(v_keys_858_);
return v_res_863_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6___redArg___boxed(lean_object* v_x_864_, lean_object* v_x_865_, lean_object* v_x_866_, lean_object* v_x_867_, lean_object* v_x_868_){
_start:
{
size_t v_x_2154__boxed_869_; size_t v_x_2155__boxed_870_; lean_object* v_res_871_; 
v_x_2154__boxed_869_ = lean_unbox_usize(v_x_865_);
lean_dec(v_x_865_);
v_x_2155__boxed_870_ = lean_unbox_usize(v_x_866_);
lean_dec(v_x_866_);
v_res_871_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6___redArg(v_x_864_, v_x_2154__boxed_869_, v_x_2155__boxed_870_, v_x_867_, v_x_868_);
return v_res_871_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4___redArg(lean_object* v_x_872_, lean_object* v_x_873_, lean_object* v_x_874_){
_start:
{
uint64_t v___y_876_; 
if (lean_obj_tag(v_x_873_) == 0)
{
uint64_t v___x_880_; 
v___x_880_ = 1723ULL;
v___y_876_ = v___x_880_;
goto v___jp_875_;
}
else
{
uint64_t v_hash_881_; 
v_hash_881_ = lean_ctor_get_uint64(v_x_873_, sizeof(void*)*2);
v___y_876_ = v_hash_881_;
goto v___jp_875_;
}
v___jp_875_:
{
size_t v___x_877_; size_t v___x_878_; lean_object* v___x_879_; 
v___x_877_ = lean_uint64_to_usize(v___y_876_);
v___x_878_ = ((size_t)1ULL);
v___x_879_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6___redArg(v_x_872_, v___x_877_, v___x_878_, v_x_873_, v_x_874_);
return v___x_879_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__5_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(lean_object* v_s_882_, lean_object* v_d_883_){
_start:
{
lean_object* v_f_884_; lean_object* v___x_885_; 
v_f_884_ = lean_ctor_get(v_d_883_, 0);
lean_inc(v_f_884_);
v___x_885_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4___redArg(v_s_882_, v_f_884_, v_d_883_);
return v___x_885_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_916_; lean_object* v___x_917_; 
v___x_916_ = ((lean_object*)(l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__12_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_));
v___x_917_ = l_Lean_registerSimplePersistentEnvExtension___redArg(v___x_916_);
return v___x_917_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2____boxed(lean_object* v_a_918_){
_start:
{
lean_object* v_res_919_; 
v_res_919_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_();
return v_res_919_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2(lean_object* v_n_920_, lean_object* v_as_921_, size_t v_lo_922_, size_t v_hi_923_, size_t v_i_924_, size_t v_k_925_, lean_object* v_hli_926_, lean_object* v_hik_927_, lean_object* v_hkh_928_, lean_object* v_hhn_929_){
_start:
{
lean_object* v___x_930_; 
v___x_930_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2___redArg(v_as_921_, v_lo_922_, v_hi_923_, v_i_924_, v_k_925_);
return v___x_930_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2___boxed(lean_object* v_n_931_, lean_object* v_as_932_, lean_object* v_lo_933_, lean_object* v_hi_934_, lean_object* v_i_935_, lean_object* v_k_936_, lean_object* v_hli_937_, lean_object* v_hik_938_, lean_object* v_hkh_939_, lean_object* v_hhn_940_){
_start:
{
size_t v_lo_boxed_941_; size_t v_hi_boxed_942_; size_t v_i_boxed_943_; size_t v_k_boxed_944_; lean_object* v_res_945_; 
v_lo_boxed_941_ = lean_unbox_usize(v_lo_933_);
lean_dec(v_lo_933_);
v_hi_boxed_942_ = lean_unbox_usize(v_hi_934_);
lean_dec(v_hi_934_);
v_i_boxed_943_ = lean_unbox_usize(v_i_935_);
lean_dec(v_i_935_);
v_k_boxed_944_ = lean_unbox_usize(v_k_936_);
lean_dec(v_k_936_);
v_res_945_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2(v_n_931_, v_as_932_, v_lo_boxed_941_, v_hi_boxed_942_, v_i_boxed_943_, v_k_boxed_944_, v_hli_937_, v_hik_938_, v_hkh_939_, v_hhn_940_);
lean_dec(v_n_931_);
return v_res_945_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3(lean_object* v_00_u03b2_946_, lean_object* v_x_947_, lean_object* v_x_948_){
_start:
{
uint8_t v___x_949_; 
v___x_949_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3___redArg(v_x_947_, v_x_948_);
return v___x_949_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3___boxed(lean_object* v_00_u03b2_950_, lean_object* v_x_951_, lean_object* v_x_952_){
_start:
{
uint8_t v_res_953_; lean_object* v_r_954_; 
v_res_953_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3(v_00_u03b2_950_, v_x_951_, v_x_952_);
lean_dec(v_x_952_);
lean_dec_ref(v_x_951_);
v_r_954_ = lean_box(v_res_953_);
return v_r_954_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4(lean_object* v_00_u03b2_955_, lean_object* v_x_956_, lean_object* v_x_957_, lean_object* v_x_958_){
_start:
{
lean_object* v___x_959_; 
v___x_959_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4___redArg(v_x_956_, v_x_957_, v_x_958_);
return v___x_959_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__4(lean_object* v_00_u03b2_960_, lean_object* v_x_961_, size_t v_x_962_, lean_object* v_x_963_){
_start:
{
uint8_t v___x_964_; 
v___x_964_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__4___redArg(v_x_961_, v_x_962_, v_x_963_);
return v___x_964_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__4___boxed(lean_object* v_00_u03b2_965_, lean_object* v_x_966_, lean_object* v_x_967_, lean_object* v_x_968_){
_start:
{
size_t v_x_2454__boxed_969_; uint8_t v_res_970_; lean_object* v_r_971_; 
v_x_2454__boxed_969_ = lean_unbox_usize(v_x_967_);
lean_dec(v_x_967_);
v_res_970_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__4(v_00_u03b2_965_, v_x_966_, v_x_2454__boxed_969_, v_x_968_);
lean_dec(v_x_968_);
lean_dec_ref(v_x_966_);
v_r_971_ = lean_box(v_res_970_);
return v_r_971_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6(lean_object* v_00_u03b2_972_, lean_object* v_x_973_, size_t v_x_974_, size_t v_x_975_, lean_object* v_x_976_, lean_object* v_x_977_){
_start:
{
lean_object* v___x_978_; 
v___x_978_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6___redArg(v_x_973_, v_x_974_, v_x_975_, v_x_976_, v_x_977_);
return v___x_978_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6___boxed(lean_object* v_00_u03b2_979_, lean_object* v_x_980_, lean_object* v_x_981_, lean_object* v_x_982_, lean_object* v_x_983_, lean_object* v_x_984_){
_start:
{
size_t v_x_2465__boxed_985_; size_t v_x_2466__boxed_986_; lean_object* v_res_987_; 
v_x_2465__boxed_985_ = lean_unbox_usize(v_x_981_);
lean_dec(v_x_981_);
v_x_2466__boxed_986_ = lean_unbox_usize(v_x_982_);
lean_dec(v_x_982_);
v_res_987_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6(v_00_u03b2_979_, v_x_980_, v_x_2465__boxed_985_, v_x_2466__boxed_986_, v_x_983_, v_x_984_);
return v_res_987_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__4_spec__5(lean_object* v_00_u03b2_988_, lean_object* v_keys_989_, lean_object* v_vals_990_, lean_object* v_heq_991_, lean_object* v_k_992_, uint8_t v_miss_993_, size_t v_i_994_){
_start:
{
uint8_t v___x_995_; 
v___x_995_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__4_spec__5___redArg(v_keys_989_, v_k_992_, v_miss_993_, v_i_994_);
return v___x_995_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__4_spec__5___boxed(lean_object* v_00_u03b2_996_, lean_object* v_keys_997_, lean_object* v_vals_998_, lean_object* v_heq_999_, lean_object* v_k_1000_, lean_object* v_miss_1001_, lean_object* v_i_1002_){
_start:
{
uint8_t v_miss_boxed_1003_; size_t v_i_boxed_1004_; uint8_t v_res_1005_; lean_object* v_r_1006_; 
v_miss_boxed_1003_ = lean_unbox(v_miss_1001_);
v_i_boxed_1004_ = lean_unbox_usize(v_i_1002_);
lean_dec(v_i_1002_);
v_res_1005_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__4_spec__5(v_00_u03b2_996_, v_keys_997_, v_vals_998_, v_heq_999_, v_k_1000_, v_miss_boxed_1003_, v_i_boxed_1004_);
lean_dec(v_k_1000_);
lean_dec_ref(v_vals_998_);
lean_dec_ref(v_keys_997_);
v_r_1006_ = lean_box(v_res_1005_);
return v_r_1006_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6_spec__8(lean_object* v_00_u03b2_1007_, lean_object* v_n_1008_, lean_object* v_k_1009_, lean_object* v_v_1010_){
_start:
{
lean_object* v___x_1011_; 
v___x_1011_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6_spec__8___redArg(v_n_1008_, v_k_1009_, v_v_1010_);
return v___x_1011_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6_spec__9(lean_object* v_00_u03b2_1012_, size_t v_depth_1013_, lean_object* v_keys_1014_, lean_object* v_vals_1015_, lean_object* v_heq_1016_, lean_object* v_i_1017_, lean_object* v_entries_1018_){
_start:
{
lean_object* v___x_1019_; 
v___x_1019_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6_spec__9___redArg(v_depth_1013_, v_keys_1014_, v_vals_1015_, v_i_1017_, v_entries_1018_);
return v___x_1019_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6_spec__9___boxed(lean_object* v_00_u03b2_1020_, lean_object* v_depth_1021_, lean_object* v_keys_1022_, lean_object* v_vals_1023_, lean_object* v_heq_1024_, lean_object* v_i_1025_, lean_object* v_entries_1026_){
_start:
{
size_t v_depth_boxed_1027_; lean_object* v_res_1028_; 
v_depth_boxed_1027_ = lean_unbox_usize(v_depth_1021_);
lean_dec(v_depth_1021_);
v_res_1028_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6_spec__9(v_00_u03b2_1020_, v_depth_boxed_1027_, v_keys_1022_, v_vals_1023_, v_heq_1024_, v_i_1025_, v_entries_1026_);
lean_dec_ref(v_vals_1023_);
lean_dec_ref(v_keys_1022_);
return v_res_1028_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6_spec__8_spec__9(lean_object* v_00_u03b2_1029_, lean_object* v_x_1030_, lean_object* v_x_1031_, lean_object* v_x_1032_, lean_object* v_x_1033_){
_start:
{
lean_object* v___x_1034_; 
v___x_1034_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6_spec__8_spec__9___redArg(v_x_1030_, v_x_1031_, v_x_1032_, v_x_1033_);
return v___x_1034_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__0_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_(lean_object* v_s_1035_, lean_object* v_x_1036_){
_start:
{
lean_object* v_fst_1037_; lean_object* v_snd_1038_; lean_object* v___x_1039_; 
v_fst_1037_ = lean_ctor_get(v_x_1036_, 0);
lean_inc(v_fst_1037_);
v_snd_1038_ = lean_ctor_get(v_x_1036_, 1);
lean_inc(v_snd_1038_);
lean_dec_ref(v_x_1036_);
v___x_1039_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_fst_1037_, v_snd_1038_, v_s_1035_);
return v___x_1039_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__1_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_(lean_object* v_x_1040_){
_start:
{
lean_object* v___x_1041_; 
v___x_1041_ = lean_box(1);
return v___x_1041_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__1_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2____boxed(lean_object* v_x_1042_){
_start:
{
lean_object* v_res_1043_; 
v_res_1043_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__1_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_(v_x_1042_);
lean_dec_ref(v_x_1042_);
return v_res_1043_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__2_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_(lean_object* v_es_1044_){
_start:
{
lean_object* v___x_1045_; 
v___x_1045_ = lean_array_mk(v_es_1044_);
return v___x_1045_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_(lean_object* v_a_1046_, lean_object* v_b_1047_){
_start:
{
lean_object* v_fst_1048_; lean_object* v_fst_1049_; uint8_t v___x_1050_; 
v_fst_1048_ = lean_ctor_get(v_a_1046_, 0);
v_fst_1049_ = lean_ctor_get(v_b_1047_, 0);
v___x_1050_ = l_Lean_Name_quickLt(v_fst_1048_, v_fst_1049_);
return v___x_1050_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2____boxed(lean_object* v_a_1051_, lean_object* v_b_1052_){
_start:
{
uint8_t v_res_1053_; lean_object* v_r_1054_; 
v_res_1053_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_(v_a_1051_, v_b_1052_);
lean_dec_ref(v_b_1052_);
lean_dec_ref(v_a_1051_);
v_r_1054_ = lean_box(v_res_1053_);
return v_r_1054_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0___redArg(lean_object* v_as_1055_, size_t v_lo_1056_, size_t v_hi_1057_, size_t v_i_1058_, size_t v_k_1059_){
_start:
{
uint8_t v___x_1060_; 
v___x_1060_ = lean_usize_dec_lt(v_k_1059_, v_hi_1057_);
if (v___x_1060_ == 0)
{
uint8_t v___x_1061_; 
v___x_1061_ = lean_usize_dec_eq(v_lo_1056_, v_hi_1057_);
if (v___x_1061_ == 0)
{
lean_object* v_as_1062_; uint8_t v___x_1063_; 
v_as_1062_ = lean_array_uswap(v_as_1055_, v_i_1058_, v_hi_1057_);
v___x_1063_ = lean_usize_dec_le(v_hi_1057_, v_i_1058_);
if (v___x_1063_ == 0)
{
lean_object* v___x_1064_; size_t v___x_1065_; size_t v___x_1066_; 
v___x_1064_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0___redArg(v_as_1062_, v_lo_1056_, v_i_1058_, v_lo_1056_, v_lo_1056_);
v___x_1065_ = ((size_t)1ULL);
v___x_1066_ = lean_usize_add(v_i_1058_, v___x_1065_);
v_as_1055_ = v___x_1064_;
v_lo_1056_ = v___x_1066_;
v_i_1058_ = v___x_1066_;
v_k_1059_ = v___x_1066_;
goto _start;
}
else
{
return v_as_1062_;
}
}
else
{
return v_as_1055_;
}
}
else
{
lean_object* v___y_1069_; uint8_t v___x_1081_; 
v___x_1081_ = lean_usize_dec_eq(v_k_1059_, v_lo_1056_);
if (v___x_1081_ == 0)
{
v___y_1069_ = v_as_1055_;
goto v___jp_1068_;
}
else
{
size_t v___x_1082_; size_t v___x_1083_; size_t v___x_1084_; size_t v_mid_1085_; lean_object* v___y_1087_; lean_object* v___y_1093_; lean_object* v___x_1098_; lean_object* v___x_1099_; uint8_t v___x_1100_; 
v___x_1082_ = lean_usize_sub(v_hi_1057_, v_lo_1056_);
v___x_1083_ = ((size_t)1ULL);
v___x_1084_ = lean_usize_shift_right(v___x_1082_, v___x_1083_);
v_mid_1085_ = lean_usize_add(v_lo_1056_, v___x_1084_);
v___x_1098_ = lean_array_uget_borrowed(v_as_1055_, v_mid_1085_);
v___x_1099_ = lean_array_uget_borrowed(v_as_1055_, v_lo_1056_);
v___x_1100_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_(v___x_1098_, v___x_1099_);
if (v___x_1100_ == 0)
{
v___y_1093_ = v_as_1055_;
goto v___jp_1092_;
}
else
{
lean_object* v___x_1101_; 
v___x_1101_ = lean_array_uswap(v_as_1055_, v_lo_1056_, v_mid_1085_);
v___y_1093_ = v___x_1101_;
goto v___jp_1092_;
}
v___jp_1086_:
{
lean_object* v___x_1088_; lean_object* v___x_1089_; uint8_t v___x_1090_; 
v___x_1088_ = lean_array_uget_borrowed(v___y_1087_, v_mid_1085_);
v___x_1089_ = lean_array_uget_borrowed(v___y_1087_, v_hi_1057_);
v___x_1090_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_(v___x_1088_, v___x_1089_);
if (v___x_1090_ == 0)
{
v___y_1069_ = v___y_1087_;
goto v___jp_1068_;
}
else
{
lean_object* v___x_1091_; 
v___x_1091_ = lean_array_uswap(v___y_1087_, v_mid_1085_, v_hi_1057_);
v___y_1069_ = v___x_1091_;
goto v___jp_1068_;
}
}
v___jp_1092_:
{
lean_object* v___x_1094_; lean_object* v___x_1095_; uint8_t v___x_1096_; 
v___x_1094_ = lean_array_uget_borrowed(v___y_1093_, v_hi_1057_);
v___x_1095_ = lean_array_uget_borrowed(v___y_1093_, v_lo_1056_);
v___x_1096_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_(v___x_1094_, v___x_1095_);
if (v___x_1096_ == 0)
{
v___y_1087_ = v___y_1093_;
goto v___jp_1086_;
}
else
{
lean_object* v___x_1097_; 
v___x_1097_ = lean_array_uswap(v___y_1093_, v_lo_1056_, v_hi_1057_);
v___y_1087_ = v___x_1097_;
goto v___jp_1086_;
}
}
}
v___jp_1068_:
{
lean_object* v___x_1070_; lean_object* v___x_1071_; uint8_t v___x_1072_; 
v___x_1070_ = lean_array_uget_borrowed(v___y_1069_, v_k_1059_);
v___x_1071_ = lean_array_uget_borrowed(v___y_1069_, v_hi_1057_);
v___x_1072_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_(v___x_1070_, v___x_1071_);
if (v___x_1072_ == 0)
{
size_t v___x_1073_; size_t v___x_1074_; 
v___x_1073_ = ((size_t)1ULL);
v___x_1074_ = lean_usize_add(v_k_1059_, v___x_1073_);
v_as_1055_ = v___y_1069_;
v_k_1059_ = v___x_1074_;
goto _start;
}
else
{
lean_object* v___x_1076_; size_t v___x_1077_; size_t v___x_1078_; size_t v___x_1079_; 
v___x_1076_ = lean_array_uswap(v___y_1069_, v_i_1058_, v_k_1059_);
v___x_1077_ = ((size_t)1ULL);
v___x_1078_ = lean_usize_add(v_i_1058_, v___x_1077_);
v___x_1079_ = lean_usize_add(v_k_1059_, v___x_1077_);
v_as_1055_ = v___x_1076_;
v_i_1058_ = v___x_1078_;
v_k_1059_ = v___x_1079_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0___redArg___boxed(lean_object* v_as_1102_, lean_object* v_lo_1103_, lean_object* v_hi_1104_, lean_object* v_i_1105_, lean_object* v_k_1106_){
_start:
{
size_t v_lo_boxed_1107_; size_t v_hi_boxed_1108_; size_t v_i_boxed_1109_; size_t v_k_boxed_1110_; lean_object* v_res_1111_; 
v_lo_boxed_1107_ = lean_unbox_usize(v_lo_1103_);
lean_dec(v_lo_1103_);
v_hi_boxed_1108_ = lean_unbox_usize(v_hi_1104_);
lean_dec(v_hi_1104_);
v_i_boxed_1109_ = lean_unbox_usize(v_i_1105_);
lean_dec(v_i_1105_);
v_k_boxed_1110_ = lean_unbox_usize(v_k_1106_);
lean_dec(v_k_1106_);
v_res_1111_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0___redArg(v_as_1102_, v_lo_boxed_1107_, v_hi_boxed_1108_, v_i_boxed_1109_, v_k_boxed_1110_);
return v_res_1111_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__1(lean_object* v_env_1112_, lean_object* v_as_1113_, size_t v_i_1114_, size_t v_stop_1115_, lean_object* v_b_1116_){
_start:
{
lean_object* v___y_1118_; uint8_t v___x_1122_; 
v___x_1122_ = lean_usize_dec_eq(v_i_1114_, v_stop_1115_);
if (v___x_1122_ == 0)
{
lean_object* v___x_1123_; lean_object* v_fst_1124_; uint8_t v___x_1125_; 
v___x_1123_ = lean_array_uget_borrowed(v_as_1113_, v_i_1114_);
v_fst_1124_ = lean_ctor_get(v___x_1123_, 0);
v___x_1125_ = l_Lean_Compiler_LCNF_isDeclPublic(v_env_1112_, v_fst_1124_);
if (v___x_1125_ == 0)
{
v___y_1118_ = v_b_1116_;
goto v___jp_1117_;
}
else
{
lean_object* v___x_1126_; 
lean_inc(v___x_1123_);
v___x_1126_ = lean_array_push(v_b_1116_, v___x_1123_);
v___y_1118_ = v___x_1126_;
goto v___jp_1117_;
}
}
else
{
return v_b_1116_;
}
v___jp_1117_:
{
size_t v___x_1119_; size_t v___x_1120_; 
v___x_1119_ = ((size_t)1ULL);
v___x_1120_ = lean_usize_add(v_i_1114_, v___x_1119_);
v_i_1114_ = v___x_1120_;
v_b_1116_ = v___y_1118_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__1___boxed(lean_object* v_env_1127_, lean_object* v_as_1128_, lean_object* v_i_1129_, lean_object* v_stop_1130_, lean_object* v_b_1131_){
_start:
{
size_t v_i_boxed_1132_; size_t v_stop_boxed_1133_; lean_object* v_res_1134_; 
v_i_boxed_1132_ = lean_unbox_usize(v_i_1129_);
lean_dec(v_i_1129_);
v_stop_boxed_1133_ = lean_unbox_usize(v_stop_1130_);
lean_dec(v_stop_1130_);
v_res_1134_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__1(v_env_1127_, v_as_1128_, v_i_boxed_1132_, v_stop_boxed_1133_, v_b_1131_);
lean_dec_ref(v_as_1128_);
lean_dec_ref(v_env_1127_);
return v_res_1134_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__4_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_(lean_object* v___f_1139_, lean_object* v_env_1140_, lean_object* v_x_1141_, lean_object* v_entries_1142_){
_start:
{
lean_object* v___y_1144_; lean_object* v___y_1145_; lean_object* v___y_1146_; lean_object* v___y_1147_; lean_object* v___y_1158_; lean_object* v___y_1159_; lean_object* v___y_1160_; lean_object* v___y_1161_; lean_object* v___x_1163_; uint8_t v_isModule_1164_; 
v___x_1163_ = l_Lean_Environment_header(v_env_1140_);
v_isModule_1164_ = lean_ctor_get_uint8(v___x_1163_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_1163_);
if (v_isModule_1164_ == 0)
{
lean_object* v___x_1165_; 
lean_dec(v_entries_1142_);
lean_dec_ref(v___f_1139_);
v___x_1165_ = ((lean_object*)(l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__4___closed__1_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_));
return v___x_1165_;
}
else
{
lean_object* v___x_1166_; lean_object* v___x_1167_; lean_object* v___y_1169_; lean_object* v___x_1176_; lean_object* v___x_1177_; uint8_t v___x_1178_; 
v___x_1166_ = lean_array_mk(v_entries_1142_);
v___x_1167_ = lean_unsigned_to_nat(0u);
v___x_1176_ = lean_array_get_size(v___x_1166_);
v___x_1177_ = ((lean_object*)(l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__4___closed__0_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_));
v___x_1178_ = lean_nat_dec_lt(v___x_1167_, v___x_1176_);
if (v___x_1178_ == 0)
{
lean_dec_ref(v___x_1166_);
v___y_1169_ = v___x_1177_;
goto v___jp_1168_;
}
else
{
size_t v___x_1179_; size_t v___x_1180_; lean_object* v___x_1181_; 
v___x_1179_ = ((size_t)0ULL);
v___x_1180_ = lean_usize_of_nat(v___x_1176_);
v___x_1181_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__1(v_env_1140_, v___x_1166_, v___x_1179_, v___x_1180_, v___x_1177_);
lean_dec_ref(v___x_1166_);
v___y_1169_ = v___x_1181_;
goto v___jp_1168_;
}
v___jp_1168_:
{
lean_object* v___x_1170_; uint8_t v___x_1171_; 
v___x_1170_ = lean_array_get_size(v___y_1169_);
v___x_1171_ = lean_nat_dec_eq(v___x_1170_, v___x_1167_);
if (v___x_1171_ == 0)
{
lean_object* v___x_1172_; lean_object* v___x_1173_; uint8_t v___x_1174_; 
v___x_1172_ = lean_unsigned_to_nat(1u);
v___x_1173_ = lean_nat_sub(v___x_1170_, v___x_1172_);
v___x_1174_ = lean_nat_dec_le(v___x_1167_, v___x_1173_);
if (v___x_1174_ == 0)
{
lean_inc(v___x_1173_);
v___y_1158_ = v___x_1170_;
v___y_1159_ = v___x_1173_;
v___y_1160_ = v___y_1169_;
v___y_1161_ = v___x_1173_;
goto v___jp_1157_;
}
else
{
v___y_1158_ = v___x_1170_;
v___y_1159_ = v___x_1173_;
v___y_1160_ = v___y_1169_;
v___y_1161_ = v___x_1167_;
goto v___jp_1157_;
}
}
else
{
lean_object* v___x_1175_; 
lean_dec_ref(v___f_1139_);
lean_inc_ref_n(v___y_1169_, 2);
v___x_1175_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1175_, 0, v___y_1169_);
lean_ctor_set(v___x_1175_, 1, v___y_1169_);
lean_ctor_set(v___x_1175_, 2, v___y_1169_);
return v___x_1175_;
}
}
}
v___jp_1143_:
{
size_t v___x_1148_; lean_object* v___x_1149_; uint8_t v___x_1150_; 
v___x_1148_ = lean_usize_of_nat(v___y_1144_);
v___x_1149_ = lean_usize_to_nat(v___x_1148_);
v___x_1150_ = lean_nat_dec_eq(v___x_1149_, v___y_1144_);
lean_dec(v___x_1149_);
if (v___x_1150_ == 0)
{
lean_object* v___x_1151_; lean_object* v___x_1152_; 
v___x_1151_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_1139_, v___y_1144_, v___y_1146_, v___y_1145_, v___y_1147_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_1147_);
lean_dec(v___y_1144_);
lean_inc_ref_n(v___x_1151_, 2);
v___x_1152_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1152_, 0, v___x_1151_);
lean_ctor_set(v___x_1152_, 1, v___x_1151_);
lean_ctor_set(v___x_1152_, 2, v___x_1151_);
return v___x_1152_;
}
else
{
size_t v_lo_1153_; size_t v_hi_1154_; lean_object* v___x_1155_; lean_object* v___x_1156_; 
lean_dec(v___y_1144_);
lean_dec_ref(v___f_1139_);
v_lo_1153_ = lean_usize_of_nat(v___y_1145_);
lean_dec(v___y_1145_);
v_hi_1154_ = lean_usize_of_nat(v___y_1147_);
lean_dec(v___y_1147_);
v___x_1155_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0___redArg(v___y_1146_, v_lo_1153_, v_hi_1154_, v_lo_1153_, v_lo_1153_);
lean_inc_ref_n(v___x_1155_, 2);
v___x_1156_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1156_, 0, v___x_1155_);
lean_ctor_set(v___x_1156_, 1, v___x_1155_);
lean_ctor_set(v___x_1156_, 2, v___x_1155_);
return v___x_1156_;
}
}
v___jp_1157_:
{
uint8_t v___x_1162_; 
v___x_1162_ = lean_nat_dec_le(v___y_1161_, v___y_1159_);
if (v___x_1162_ == 0)
{
lean_dec(v___y_1159_);
lean_inc(v___y_1161_);
v___y_1144_ = v___y_1158_;
v___y_1145_ = v___y_1161_;
v___y_1146_ = v___y_1160_;
v___y_1147_ = v___y_1161_;
goto v___jp_1143_;
}
else
{
v___y_1144_ = v___y_1158_;
v___y_1145_ = v___y_1161_;
v___y_1146_ = v___y_1160_;
v___y_1147_ = v___y_1159_;
goto v___jp_1143_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__4_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2____boxed(lean_object* v___f_1182_, lean_object* v_env_1183_, lean_object* v_x_1184_, lean_object* v_entries_1185_){
_start:
{
lean_object* v_res_1186_; 
v_res_1186_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__4_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_(v___f_1182_, v_env_1183_, v_x_1184_, v_entries_1185_);
lean_dec(v_x_1184_);
lean_dec_ref(v_env_1183_);
return v_res_1186_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__5_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_(lean_object* v_x1_1187_, lean_object* v_x2_1188_){
_start:
{
lean_object* v_fst_1189_; uint8_t v___x_1190_; 
v_fst_1189_ = lean_ctor_get(v_x2_1188_, 0);
v___x_1190_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(v_fst_1189_, v_x1_1187_);
if (v___x_1190_ == 0)
{
uint8_t v___x_1191_; 
v___x_1191_ = 1;
return v___x_1191_;
}
else
{
uint8_t v___x_1192_; 
v___x_1192_ = 0;
return v___x_1192_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__5_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2____boxed(lean_object* v_x1_1193_, lean_object* v_x2_1194_){
_start:
{
uint8_t v_res_1195_; lean_object* v_r_1196_; 
v_res_1195_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__5_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_(v_x1_1193_, v_x2_1194_);
lean_dec_ref(v_x2_1194_);
lean_dec(v_x1_1193_);
v_r_1196_ = lean_box(v_res_1195_);
return v_r_1196_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_1226_; lean_object* v___x_1227_; 
v___x_1226_ = ((lean_object*)(l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__11_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_));
v___x_1227_ = l_Lean_registerSimplePersistentEnvExtension___redArg(v___x_1226_);
return v___x_1227_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2____boxed(lean_object* v_a_1228_){
_start:
{
lean_object* v_res_1229_; 
v_res_1229_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_();
return v_res_1229_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0(lean_object* v_n_1230_, lean_object* v_as_1231_, size_t v_lo_1232_, size_t v_hi_1233_, size_t v_i_1234_, size_t v_k_1235_, lean_object* v_hli_1236_, lean_object* v_hik_1237_, lean_object* v_hkh_1238_, lean_object* v_hhn_1239_){
_start:
{
lean_object* v___x_1240_; 
v___x_1240_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0___redArg(v_as_1231_, v_lo_1232_, v_hi_1233_, v_i_1234_, v_k_1235_);
return v___x_1240_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0___boxed(lean_object* v_n_1241_, lean_object* v_as_1242_, lean_object* v_lo_1243_, lean_object* v_hi_1244_, lean_object* v_i_1245_, lean_object* v_k_1246_, lean_object* v_hli_1247_, lean_object* v_hik_1248_, lean_object* v_hkh_1249_, lean_object* v_hhn_1250_){
_start:
{
size_t v_lo_boxed_1251_; size_t v_hi_boxed_1252_; size_t v_i_boxed_1253_; size_t v_k_boxed_1254_; lean_object* v_res_1255_; 
v_lo_boxed_1251_ = lean_unbox_usize(v_lo_1243_);
lean_dec(v_lo_1243_);
v_hi_boxed_1252_ = lean_unbox_usize(v_hi_1244_);
lean_dec(v_hi_1244_);
v_i_boxed_1253_ = lean_unbox_usize(v_i_1245_);
lean_dec(v_i_1245_);
v_k_boxed_1254_ = lean_unbox_usize(v_k_1246_);
lean_dec(v_k_1246_);
v_res_1255_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0(v_n_1241_, v_as_1242_, v_lo_boxed_1251_, v_hi_boxed_1252_, v_i_boxed_1253_, v_k_boxed_1254_, v_hli_1247_, v_hik_1248_, v_hkh_1249_, v_hhn_1250_);
lean_dec(v_n_1241_);
return v_res_1255_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_IR_findRecordedSorryDep_x3f_spec__1(lean_object* v_x_1256_, lean_object* v_x_1257_){
_start:
{
if (!lean_is_scalar(v_x_1256_))
{
if (!lean_is_scalar(v_x_1257_))
{
lean_object* v_val_1261_; lean_object* v_val_1262_; uint8_t v___x_1263_; 
v_val_1261_ = lean_ctor_get(v_x_1256_, 0);
v_val_1262_ = lean_ctor_get(v_x_1257_, 0);
v___x_1263_ = lean_nat_dec_eq(v_val_1261_, v_val_1262_);
return v___x_1263_;
}
else
{
uint8_t v___x_1260_; 
v___x_1260_ = 0;
return v___x_1260_;
}
}
else
{
if (!lean_is_scalar(v_x_1257_))
{
uint8_t v___x_1259_; 
v___x_1259_ = 0;
return v___x_1259_;
}
else
{
uint8_t v___x_1258_; 
v___x_1258_ = 1;
return v___x_1258_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_IR_findRecordedSorryDep_x3f_spec__1___boxed(lean_object* v_x_1264_, lean_object* v_x_1265_){
_start:
{
uint8_t v_res_1266_; lean_object* v_r_1267_; 
v_res_1266_ = l_instBEqOption_beq___at___00Lean_IR_findRecordedSorryDep_x3f_spec__1(v_x_1264_, v_x_1265_);
lean_dec(v_x_1265_);
lean_dec(v_x_1264_);
v_r_1267_ = lean_box(v_res_1266_);
return v_r_1267_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_IR_findRecordedSorryDep_x3f_spec__0___redArg(lean_object* v_as_1268_, lean_object* v_k_1269_, lean_object* v_x_1270_, lean_object* v_x_1271_){
_start:
{
lean_object* v___x_1272_; lean_object* v___x_1273_; lean_object* v_m_1274_; lean_object* v_a_1275_; uint8_t v___x_1276_; 
v___x_1272_ = lean_nat_add(v_x_1270_, v_x_1271_);
v___x_1273_ = lean_unsigned_to_nat(1u);
v_m_1274_ = lean_nat_shiftr(v___x_1272_, v___x_1273_);
lean_dec(v___x_1272_);
v_a_1275_ = lean_array_fget_borrowed(v_as_1268_, v_m_1274_);
v___x_1276_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_(v_a_1275_, v_k_1269_);
if (v___x_1276_ == 0)
{
uint8_t v___x_1277_; 
lean_dec(v_x_1271_);
v___x_1277_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_(v_k_1269_, v_a_1275_);
if (v___x_1277_ == 0)
{
lean_object* v___x_1278_; 
lean_dec(v_m_1274_);
lean_dec(v_x_1270_);
lean_inc(v_a_1275_);
v___x_1278_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1278_, 0, v_a_1275_);
return v___x_1278_;
}
else
{
lean_object* v___x_1279_; uint8_t v___x_1280_; 
v___x_1279_ = lean_unsigned_to_nat(0u);
v___x_1280_ = lean_nat_dec_eq(v_m_1274_, v___x_1279_);
if (v___x_1280_ == 0)
{
lean_object* v___x_1281_; uint8_t v___x_1282_; 
v___x_1281_ = lean_nat_sub(v_m_1274_, v___x_1273_);
lean_dec(v_m_1274_);
v___x_1282_ = lean_nat_dec_lt(v___x_1281_, v_x_1270_);
if (v___x_1282_ == 0)
{
v_x_1271_ = v___x_1281_;
goto _start;
}
else
{
lean_object* v___x_1284_; 
lean_dec(v___x_1281_);
lean_dec(v_x_1270_);
v___x_1284_ = lean_box(0);
return v___x_1284_;
}
}
else
{
lean_object* v___x_1285_; 
lean_dec(v_m_1274_);
lean_dec(v_x_1270_);
v___x_1285_ = lean_box(0);
return v___x_1285_;
}
}
}
else
{
uint8_t v___x_1286_; 
lean_dec(v_x_1270_);
v___x_1286_ = lean_nat_dec_lt(v_m_1274_, v_x_1271_);
if (v___x_1286_ == 0)
{
lean_object* v___x_1287_; 
lean_dec(v_m_1274_);
lean_dec(v_x_1271_);
v___x_1287_ = lean_box(0);
return v___x_1287_;
}
else
{
lean_object* v___x_1288_; 
v___x_1288_ = lean_nat_add(v_m_1274_, v___x_1273_);
lean_dec(v_m_1274_);
v_x_1270_ = v___x_1288_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_IR_findRecordedSorryDep_x3f_spec__0___redArg___boxed(lean_object* v_as_1290_, lean_object* v_k_1291_, lean_object* v_x_1292_, lean_object* v_x_1293_){
_start:
{
lean_object* v_res_1294_; 
v_res_1294_ = l_Array_binSearchAux___at___00Lean_IR_findRecordedSorryDep_x3f_spec__0___redArg(v_as_1290_, v_k_1291_, v_x_1292_, v_x_1293_);
lean_dec_ref(v_k_1291_);
lean_dec_ref(v_as_1290_);
return v_res_1294_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findRecordedSorryDep_x3f___lam__0(lean_object* v_declName_1295_, lean_object* v_entries_1296_){
_start:
{
lean_object* v___x_1297_; lean_object* v___x_1298_; lean_object* v___x_1299_; uint8_t v___x_1300_; 
lean_inc(v_declName_1295_);
v___x_1297_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1297_, 0, v_declName_1295_);
lean_ctor_set(v___x_1297_, 1, v_declName_1295_);
v___x_1298_ = lean_unsigned_to_nat(0u);
v___x_1299_ = lean_array_get_size(v_entries_1296_);
v___x_1300_ = lean_nat_dec_lt(v___x_1298_, v___x_1299_);
if (v___x_1300_ == 0)
{
lean_object* v___x_1301_; 
lean_dec_ref_known(v___x_1297_, 2);
v___x_1301_ = lean_box(0);
return v___x_1301_;
}
else
{
lean_object* v___x_1302_; lean_object* v___x_1303_; uint8_t v___x_1304_; 
v___x_1302_ = lean_unsigned_to_nat(1u);
v___x_1303_ = lean_nat_sub(v___x_1299_, v___x_1302_);
v___x_1304_ = lean_nat_dec_le(v___x_1298_, v___x_1303_);
if (v___x_1304_ == 0)
{
lean_object* v___x_1305_; 
lean_dec(v___x_1303_);
lean_dec_ref_known(v___x_1297_, 2);
v___x_1305_ = lean_box(0);
return v___x_1305_;
}
else
{
lean_object* v___x_1306_; 
v___x_1306_ = l_Array_binSearchAux___at___00Lean_IR_findRecordedSorryDep_x3f_spec__0___redArg(v_entries_1296_, v___x_1297_, v___x_1298_, v___x_1303_);
lean_dec_ref_known(v___x_1297_, 2);
if (!lean_is_scalar(v___x_1306_))
{
lean_object* v_val_1308_; lean_object* v___x_1310_; uint8_t v_isShared_1311_; uint8_t v_isSharedCheck_1316_; 
v_val_1308_ = lean_ctor_get(v___x_1306_, 0);
v_isSharedCheck_1316_ = !lean_is_exclusive(v___x_1306_);
if (v_isSharedCheck_1316_ == 0)
{
v___x_1310_ = v___x_1306_;
v_isShared_1311_ = v_isSharedCheck_1316_;
goto v_resetjp_1309_;
}
else
{
lean_inc(v_val_1308_);
lean_dec(v___x_1306_);
v___x_1310_ = lean_box(0);
v_isShared_1311_ = v_isSharedCheck_1316_;
goto v_resetjp_1309_;
}
v_resetjp_1309_:
{
lean_object* v_snd_1312_; lean_object* v___x_1314_; 
v_snd_1312_ = lean_ctor_get(v_val_1308_, 1);
lean_inc(v_snd_1312_);
lean_dec(v_val_1308_);
if (v_isShared_1311_ == 0)
{
lean_ctor_set(v___x_1310_, 0, v_snd_1312_);
v___x_1314_ = v___x_1310_;
goto v_reusejp_1313_;
}
else
{
lean_object* v_reuseFailAlloc_1315_; 
v_reuseFailAlloc_1315_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1315_, 0, v_snd_1312_);
v___x_1314_ = v_reuseFailAlloc_1315_;
goto v_reusejp_1313_;
}
v_reusejp_1313_:
{
return v___x_1314_;
}
}
}
else
{
lean_object* v___x_1307_; 
v___x_1307_ = lean_box(0);
return v___x_1307_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findRecordedSorryDep_x3f___lam__0___boxed(lean_object* v_declName_1317_, lean_object* v_entries_1318_){
_start:
{
lean_object* v_res_1319_; 
v_res_1319_ = l_Lean_IR_findRecordedSorryDep_x3f___lam__0(v_declName_1317_, v_entries_1318_);
lean_dec_ref(v_entries_1318_);
return v_res_1319_;
}
}
static lean_object* _init_l_Lean_IR_findRecordedSorryDep_x3f___closed__0(void){
_start:
{
lean_object* v___x_1320_; lean_object* v___x_1321_; 
v___x_1320_ = lean_box(1);
v___x_1321_ = lean_thunk_pure(v___x_1320_);
return v___x_1321_;
}
}
static lean_object* _init_l_Lean_IR_findRecordedSorryDep_x3f___closed__1(void){
_start:
{
lean_object* v___x_1322_; lean_object* v___x_1323_; lean_object* v___x_1324_; 
v___x_1322_ = lean_obj_once(&l_Lean_IR_findRecordedSorryDep_x3f___closed__0, &l_Lean_IR_findRecordedSorryDep_x3f___closed__0_once, _init_l_Lean_IR_findRecordedSorryDep_x3f___closed__0);
v___x_1323_ = lean_box(0);
v___x_1324_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1324_, 0, v___x_1323_);
lean_ctor_set(v___x_1324_, 1, v___x_1322_);
return v___x_1324_;
}
}
static lean_object* _init_l_Lean_IR_findRecordedSorryDep_x3f___closed__2(void){
_start:
{
lean_object* v___x_1325_; lean_object* v___x_1326_; 
v___x_1325_ = lean_obj_once(&l_Lean_IR_findRecordedSorryDep_x3f___closed__1, &l_Lean_IR_findRecordedSorryDep_x3f___closed__1_once, _init_l_Lean_IR_findRecordedSorryDep_x3f___closed__1);
v___x_1326_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_1325_);
return v___x_1326_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findRecordedSorryDep_x3f(lean_object* v_env_1327_, lean_object* v_declName_1328_, lean_object* v_modIdx_x3f_1329_){
_start:
{
lean_object* v___x_1330_; 
v___x_1330_ = lean_obj_once(&l_Lean_IR_findRecordedSorryDep_x3f___closed__1, &l_Lean_IR_findRecordedSorryDep_x3f___closed__1_once, _init_l_Lean_IR_findRecordedSorryDep_x3f___closed__1);
if (!lean_is_scalar(v_modIdx_x3f_1329_))
{
lean_object* v_val_1342_; lean_object* v___x_1343_; lean_object* v___x_1344_; lean_object* v___x_1345_; 
v_val_1342_ = lean_ctor_get(v_modIdx_x3f_1329_, 0);
v___x_1343_ = l_Lean_IR_sorryDepExt;
v___x_1344_ = l_Lean_PersistentEnvExtension_getModuleIREntries___redArg(v___x_1330_, v___x_1343_, v_env_1327_, v_val_1342_);
lean_inc(v_declName_1328_);
v___x_1345_ = l_Lean_IR_findRecordedSorryDep_x3f___lam__0(v_declName_1328_, v___x_1344_);
lean_dec_ref(v___x_1344_);
if (!lean_is_scalar(v___x_1345_))
{
lean_dec(v_declName_1328_);
return v___x_1345_;
}
else
{
uint8_t v___x_1346_; lean_object* v___x_1347_; lean_object* v___x_1348_; 
v___x_1346_ = 0;
v___x_1347_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_1330_, v___x_1343_, v_env_1327_, v_val_1342_, v___x_1346_);
lean_inc(v_declName_1328_);
v___x_1348_ = l_Lean_IR_findRecordedSorryDep_x3f___lam__0(v_declName_1328_, v___x_1347_);
lean_dec_ref(v___x_1347_);
if (!lean_is_scalar(v___x_1348_))
{
lean_dec(v_declName_1328_);
return v___x_1348_;
}
else
{
lean_object* v___x_1349_; lean_object* v___x_1350_; uint8_t v___x_1351_; 
v___x_1349_ = l_Lean_Environment_mainModule(v_env_1327_);
v___x_1350_ = l_Lean_Environment_getModuleIdx_x3f(v_env_1327_, v___x_1349_);
lean_dec(v___x_1349_);
v___x_1351_ = l_instBEqOption_beq___at___00Lean_IR_findRecordedSorryDep_x3f_spec__1(v___x_1350_, v_modIdx_x3f_1329_);
lean_dec(v___x_1350_);
if (v___x_1351_ == 0)
{
lean_dec(v_declName_1328_);
return v___x_1348_;
}
else
{
lean_object* v_toEnvExtension_1352_; lean_object* v_asyncMode_1353_; lean_object* v___x_1354_; uint8_t v___x_1355_; lean_object* v___x_1356_; lean_object* v___x_1357_; lean_object* v_state_1358_; lean_object* v_snd_1359_; lean_object* v___x_1360_; lean_object* v___x_1361_; 
v_toEnvExtension_1352_ = lean_ctor_get(v___x_1343_, 0);
v_asyncMode_1353_ = lean_ctor_get(v_toEnvExtension_1352_, 2);
v___x_1354_ = lean_box(0);
v___x_1355_ = 0;
v___x_1356_ = lean_obj_once(&l_Lean_IR_findRecordedSorryDep_x3f___closed__2, &l_Lean_IR_findRecordedSorryDep_x3f___closed__2_once, _init_l_Lean_IR_findRecordedSorryDep_x3f___closed__2);
v___x_1357_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1356_, v_toEnvExtension_1352_, v_env_1327_, v_asyncMode_1353_, v___x_1354_, v___x_1355_);
v_state_1358_ = lean_ctor_get(v___x_1357_, 1);
lean_inc(v_state_1358_);
lean_dec(v___x_1357_);
v_snd_1359_ = lean_ctor_get(v_state_1358_, 1);
lean_inc(v_snd_1359_);
lean_dec(v_state_1358_);
v___x_1360_ = lean_thunk_get_own(v_snd_1359_);
lean_dec(v_snd_1359_);
v___x_1361_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___x_1360_, v_declName_1328_);
lean_dec(v_declName_1328_);
lean_dec(v___x_1360_);
return v___x_1361_;
}
}
}
}
else
{
lean_object* v___x_1331_; lean_object* v_toEnvExtension_1332_; lean_object* v_asyncMode_1333_; lean_object* v___x_1334_; uint8_t v___x_1335_; lean_object* v___x_1336_; lean_object* v___x_1337_; lean_object* v_state_1338_; lean_object* v_snd_1339_; lean_object* v___x_1340_; lean_object* v___x_1341_; 
v___x_1331_ = l_Lean_IR_sorryDepExt;
v_toEnvExtension_1332_ = lean_ctor_get(v___x_1331_, 0);
v_asyncMode_1333_ = lean_ctor_get(v_toEnvExtension_1332_, 2);
v___x_1334_ = lean_box(0);
v___x_1335_ = 0;
v___x_1336_ = lean_obj_once(&l_Lean_IR_findRecordedSorryDep_x3f___closed__2, &l_Lean_IR_findRecordedSorryDep_x3f___closed__2_once, _init_l_Lean_IR_findRecordedSorryDep_x3f___closed__2);
v___x_1337_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1336_, v_toEnvExtension_1332_, v_env_1327_, v_asyncMode_1333_, v___x_1334_, v___x_1335_);
v_state_1338_ = lean_ctor_get(v___x_1337_, 1);
lean_inc(v_state_1338_);
lean_dec(v___x_1337_);
v_snd_1339_ = lean_ctor_get(v_state_1338_, 1);
lean_inc(v_snd_1339_);
lean_dec(v_state_1338_);
v___x_1340_ = lean_thunk_get_own(v_snd_1339_);
lean_dec(v_snd_1339_);
v___x_1341_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___x_1340_, v_declName_1328_);
lean_dec(v_declName_1328_);
lean_dec(v___x_1340_);
return v___x_1341_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findRecordedSorryDep_x3f___boxed(lean_object* v_env_1362_, lean_object* v_declName_1363_, lean_object* v_modIdx_x3f_1364_){
_start:
{
lean_object* v_res_1365_; 
v_res_1365_ = l_Lean_IR_findRecordedSorryDep_x3f(v_env_1362_, v_declName_1363_, v_modIdx_x3f_1364_);
lean_dec(v_modIdx_x3f_1364_);
lean_dec_ref(v_env_1362_);
return v_res_1365_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_IR_findRecordedSorryDep_x3f_spec__0(lean_object* v_as_1366_, lean_object* v_k_1367_, lean_object* v_x_1368_, lean_object* v_x_1369_, lean_object* v_x_1370_){
_start:
{
lean_object* v___x_1371_; 
v___x_1371_ = l_Array_binSearchAux___at___00Lean_IR_findRecordedSorryDep_x3f_spec__0___redArg(v_as_1366_, v_k_1367_, v_x_1368_, v_x_1369_);
return v___x_1371_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_IR_findRecordedSorryDep_x3f_spec__0___boxed(lean_object* v_as_1372_, lean_object* v_k_1373_, lean_object* v_x_1374_, lean_object* v_x_1375_, lean_object* v_x_1376_){
_start:
{
lean_object* v_res_1377_; 
v_res_1377_ = l_Array_binSearchAux___at___00Lean_IR_findRecordedSorryDep_x3f_spec__0(v_as_1372_, v_k_1373_, v_x_1374_, v_x_1375_, v_x_1376_);
lean_dec_ref(v_k_1373_);
lean_dec_ref(v_as_1372_);
return v_res_1377_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries_unsafe__1(lean_object* v_irDecls_1378_){
_start:
{
lean_object* v___x_1379_; lean_object* v___x_1380_; uint8_t v___x_1381_; 
v___x_1379_ = lean_array_get_size(v_irDecls_1378_);
v___x_1380_ = lean_unsigned_to_nat(0u);
v___x_1381_ = lean_nat_dec_eq(v___x_1379_, v___x_1380_);
if (v___x_1381_ == 0)
{
lean_object* v___x_1382_; lean_object* v___y_1384_; lean_object* v___y_1385_; lean_object* v___x_1393_; lean_object* v___x_1394_; lean_object* v___y_1396_; uint8_t v___x_1398_; 
v___x_1382_ = ((lean_object*)(l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_sortDecls___closed__0));
v___x_1393_ = lean_unsigned_to_nat(1u);
v___x_1394_ = lean_nat_sub(v___x_1379_, v___x_1393_);
v___x_1398_ = lean_nat_dec_le(v___x_1380_, v___x_1394_);
if (v___x_1398_ == 0)
{
lean_inc(v___x_1394_);
v___y_1396_ = v___x_1394_;
goto v___jp_1395_;
}
else
{
v___y_1396_ = v___x_1380_;
goto v___jp_1395_;
}
v___jp_1383_:
{
size_t v___x_1386_; lean_object* v___x_1387_; uint8_t v___x_1388_; 
v___x_1386_ = lean_usize_of_nat(v___x_1379_);
v___x_1387_ = lean_usize_to_nat(v___x_1386_);
v___x_1388_ = lean_nat_dec_eq(v___x_1387_, v___x_1379_);
lean_dec(v___x_1387_);
if (v___x_1388_ == 0)
{
lean_object* v___x_1389_; 
v___x_1389_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___x_1382_, v___x_1379_, v_irDecls_1378_, v___y_1384_, v___y_1385_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_1385_);
return v___x_1389_;
}
else
{
size_t v_lo_1390_; size_t v_hi_1391_; lean_object* v___x_1392_; 
v_lo_1390_ = lean_usize_of_nat(v___y_1384_);
lean_dec(v___y_1384_);
v_hi_1391_ = lean_usize_of_nat(v___y_1385_);
lean_dec(v___y_1385_);
v___x_1392_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort(lean_box(0), v___x_1382_, v___x_1379_, v_irDecls_1378_, v_lo_1390_, v_hi_1391_, v_lo_1390_, v_lo_1390_, lean_box(0), lean_box(0), lean_box(0), lean_box(0));
return v___x_1392_;
}
}
v___jp_1395_:
{
uint8_t v___x_1397_; 
v___x_1397_ = lean_nat_dec_le(v___y_1396_, v___x_1394_);
if (v___x_1397_ == 0)
{
lean_dec(v___x_1394_);
lean_inc(v___y_1396_);
v___y_1384_ = v___y_1396_;
v___y_1385_ = v___y_1396_;
goto v___jp_1383_;
}
else
{
v___y_1384_ = v___y_1396_;
v___y_1385_ = v___x_1394_;
goto v___jp_1383_;
}
}
}
else
{
return v_irDecls_1378_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries_unsafe__4(lean_object* v_initDecls_1399_){
_start:
{
lean_inc_ref(v_initDecls_1399_);
return v_initDecls_1399_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries_unsafe__4___boxed(lean_object* v_initDecls_1400_){
_start:
{
lean_object* v_res_1401_; 
v_res_1401_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries_unsafe__4(v_initDecls_1400_);
lean_dec_ref(v_initDecls_1400_);
return v_res_1401_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries_unsafe__7(lean_object* v_modPkg_1402_){
_start:
{
lean_inc_ref(v_modPkg_1402_);
return v_modPkg_1402_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries_unsafe__7___boxed(lean_object* v_modPkg_1403_){
_start:
{
lean_object* v_res_1404_; 
v_res_1404_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries_unsafe__7(v_modPkg_1403_);
lean_dec_ref(v_modPkg_1403_);
return v_res_1404_;
}
}
static lean_object* _init_l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0(void){
_start:
{
lean_object* v___x_1405_; 
v___x_1405_ = l_Lean_PersistentHashMap_instInhabited___redArg();
return v___x_1405_;
}
}
static lean_object* _init_l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__2(void){
_start:
{
lean_object* v___x_1409_; lean_object* v___x_1410_; 
v___x_1409_ = ((lean_object*)(l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__1));
v___x_1410_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_1409_);
return v___x_1410_;
}
}
static lean_object* _init_l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__3(void){
_start:
{
lean_object* v___x_1411_; lean_object* v___x_1412_; 
v___x_1411_ = lean_box(0);
v___x_1412_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_1411_);
return v___x_1412_;
}
}
LEAN_EXPORT lean_object* lean_ir_export_entries(lean_object* v_env_1413_){
_start:
{
lean_object* v___x_1414_; lean_object* v_toEnvExtension_1415_; lean_object* v_name_1416_; lean_object* v_asyncMode_1417_; lean_object* v___x_1418_; lean_object* v___y_1420_; lean_object* v___x_1466_; lean_object* v___x_1467_; lean_object* v___x_1468_; lean_object* v_irDecls_1469_; lean_object* v___x_1470_; uint8_t v___x_1471_; 
v___x_1414_ = l_Lean_IR_declMapExt;
v_toEnvExtension_1415_ = lean_ctor_get(v___x_1414_, 0);
v_name_1416_ = lean_ctor_get(v___x_1414_, 1);
v_asyncMode_1417_ = lean_ctor_get(v_toEnvExtension_1415_, 2);
v___x_1418_ = lean_obj_once(&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0, &l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0_once, _init_l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0);
v___x_1466_ = lean_unsigned_to_nat(0u);
v___x_1467_ = ((lean_object*)(l_Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0___closed__0));
v___x_1468_ = l_Lean_SimplePersistentEnvExtension_getEntries___redArg(v___x_1418_, v___x_1414_, v_env_1413_, v_asyncMode_1417_);
v_irDecls_1469_ = l_List_foldl___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__1(v___x_1467_, v___x_1468_);
v___x_1470_ = lean_array_get_size(v_irDecls_1469_);
v___x_1471_ = lean_nat_dec_eq(v___x_1470_, v___x_1466_);
if (v___x_1471_ == 0)
{
lean_object* v___f_1472_; lean_object* v___y_1474_; lean_object* v___y_1475_; lean_object* v___x_1483_; lean_object* v___x_1484_; lean_object* v___y_1486_; uint8_t v___x_1488_; 
v___f_1472_ = ((lean_object*)(l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__0_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_));
v___x_1483_ = lean_unsigned_to_nat(1u);
v___x_1484_ = lean_nat_sub(v___x_1470_, v___x_1483_);
v___x_1488_ = lean_nat_dec_le(v___x_1466_, v___x_1484_);
if (v___x_1488_ == 0)
{
lean_inc(v___x_1484_);
v___y_1486_ = v___x_1484_;
goto v___jp_1485_;
}
else
{
v___y_1486_ = v___x_1466_;
goto v___jp_1485_;
}
v___jp_1473_:
{
size_t v___x_1476_; lean_object* v___x_1477_; uint8_t v___x_1478_; 
v___x_1476_ = lean_usize_of_nat(v___x_1470_);
v___x_1477_ = lean_usize_to_nat(v___x_1476_);
v___x_1478_ = lean_nat_dec_eq(v___x_1477_, v___x_1470_);
lean_dec(v___x_1477_);
if (v___x_1478_ == 0)
{
lean_object* v___x_1479_; 
v___x_1479_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_1472_, v___x_1470_, v_irDecls_1469_, v___y_1474_, v___y_1475_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_1475_);
v___y_1420_ = v___x_1479_;
goto v___jp_1419_;
}
else
{
size_t v_lo_1480_; size_t v_hi_1481_; lean_object* v___x_1482_; 
v_lo_1480_ = lean_usize_of_nat(v___y_1474_);
lean_dec(v___y_1474_);
v_hi_1481_ = lean_usize_of_nat(v___y_1475_);
lean_dec(v___y_1475_);
v___x_1482_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2___redArg(v_irDecls_1469_, v_lo_1480_, v_hi_1481_, v_lo_1480_, v_lo_1480_);
v___y_1420_ = v___x_1482_;
goto v___jp_1419_;
}
}
v___jp_1485_:
{
uint8_t v___x_1487_; 
v___x_1487_ = lean_nat_dec_le(v___y_1486_, v___x_1484_);
if (v___x_1487_ == 0)
{
lean_dec(v___x_1484_);
lean_inc(v___y_1486_);
v___y_1474_ = v___y_1486_;
v___y_1475_ = v___y_1486_;
goto v___jp_1473_;
}
else
{
v___y_1474_ = v___y_1486_;
v___y_1475_ = v___x_1484_;
goto v___jp_1473_;
}
}
}
else
{
v___y_1420_ = v_irDecls_1469_;
goto v___jp_1419_;
}
v___jp_1419_:
{
lean_object* v___x_1421_; lean_object* v_ext_1422_; lean_object* v_toEnvExtension_1423_; lean_object* v_name_1424_; lean_object* v_exportEntriesFn_1425_; lean_object* v_asyncMode_1426_; lean_object* v___x_1427_; uint8_t v___x_1428_; lean_object* v___x_1429_; lean_object* v___x_1430_; lean_object* v_state_1431_; lean_object* v___x_1433_; uint8_t v_isShared_1434_; uint8_t v_isSharedCheck_1464_; 
v___x_1421_ = l_Lean_regularInitAttr;
v_ext_1422_ = lean_ctor_get(v___x_1421_, 1);
v_toEnvExtension_1423_ = lean_ctor_get(v_ext_1422_, 0);
v_name_1424_ = lean_ctor_get(v_ext_1422_, 1);
v_exportEntriesFn_1425_ = lean_ctor_get(v_ext_1422_, 4);
v_asyncMode_1426_ = lean_ctor_get(v_toEnvExtension_1423_, 2);
v___x_1427_ = lean_box(0);
v___x_1428_ = 0;
v___x_1429_ = lean_obj_once(&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__2, &l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__2_once, _init_l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__2);
v___x_1430_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1429_, v_toEnvExtension_1423_, v_env_1413_, v_asyncMode_1426_, v___x_1427_, v___x_1428_);
v_state_1431_ = lean_ctor_get(v___x_1430_, 1);
v_isSharedCheck_1464_ = !lean_is_exclusive(v___x_1430_);
if (v_isSharedCheck_1464_ == 0)
{
lean_object* v_unused_1465_; 
v_unused_1465_ = lean_ctor_get(v___x_1430_, 0);
lean_dec(v_unused_1465_);
v___x_1433_ = v___x_1430_;
v_isShared_1434_ = v_isSharedCheck_1464_;
goto v_resetjp_1432_;
}
else
{
lean_inc(v_state_1431_);
lean_dec(v___x_1430_);
v___x_1433_ = lean_box(0);
v_isShared_1434_ = v_isSharedCheck_1464_;
goto v_resetjp_1432_;
}
v_resetjp_1432_:
{
lean_object* v___x_1435_; lean_object* v_private_1436_; lean_object* v___x_1437_; lean_object* v_toEnvExtension_1438_; lean_object* v_name_1439_; lean_object* v_exportEntriesFn_1440_; lean_object* v_asyncMode_1441_; lean_object* v___x_1442_; lean_object* v___x_1443_; lean_object* v_state_1444_; lean_object* v___x_1446_; uint8_t v_isShared_1447_; uint8_t v_isSharedCheck_1462_; 
lean_inc_ref(v_exportEntriesFn_1425_);
lean_inc_ref(v_env_1413_);
v___x_1435_ = lean_apply_2(v_exportEntriesFn_1425_, v_env_1413_, v_state_1431_);
v_private_1436_ = lean_ctor_get(v___x_1435_, 2);
lean_inc(v_private_1436_);
lean_dec_ref(v___x_1435_);
v___x_1437_ = l___private_Lean_Compiler_ModPkgExt_0__Lean_modPkgExt;
v_toEnvExtension_1438_ = lean_ctor_get(v___x_1437_, 0);
v_name_1439_ = lean_ctor_get(v___x_1437_, 1);
v_exportEntriesFn_1440_ = lean_ctor_get(v___x_1437_, 4);
v_asyncMode_1441_ = lean_ctor_get(v_toEnvExtension_1438_, 2);
v___x_1442_ = lean_obj_once(&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__3, &l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__3_once, _init_l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__3);
v___x_1443_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1442_, v_toEnvExtension_1438_, v_env_1413_, v_asyncMode_1441_, v___x_1427_, v___x_1428_);
v_state_1444_ = lean_ctor_get(v___x_1443_, 1);
v_isSharedCheck_1462_ = !lean_is_exclusive(v___x_1443_);
if (v_isSharedCheck_1462_ == 0)
{
lean_object* v_unused_1463_; 
v_unused_1463_ = lean_ctor_get(v___x_1443_, 0);
lean_dec(v_unused_1463_);
v___x_1446_ = v___x_1443_;
v_isShared_1447_ = v_isSharedCheck_1462_;
goto v_resetjp_1445_;
}
else
{
lean_inc(v_state_1444_);
lean_dec(v___x_1443_);
v___x_1446_ = lean_box(0);
v_isShared_1447_ = v_isSharedCheck_1462_;
goto v_resetjp_1445_;
}
v_resetjp_1445_:
{
lean_object* v___x_1448_; lean_object* v_private_1449_; lean_object* v___x_1451_; 
lean_inc_ref(v_exportEntriesFn_1440_);
v___x_1448_ = lean_apply_2(v_exportEntriesFn_1440_, v_env_1413_, v_state_1444_);
v_private_1449_ = lean_ctor_get(v___x_1448_, 2);
lean_inc(v_private_1449_);
lean_dec_ref(v___x_1448_);
lean_inc(v_name_1416_);
if (v_isShared_1447_ == 0)
{
lean_ctor_set(v___x_1446_, 1, v___y_1420_);
lean_ctor_set(v___x_1446_, 0, v_name_1416_);
v___x_1451_ = v___x_1446_;
goto v_reusejp_1450_;
}
else
{
lean_object* v_reuseFailAlloc_1461_; 
v_reuseFailAlloc_1461_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1461_, 0, v_name_1416_);
lean_ctor_set(v_reuseFailAlloc_1461_, 1, v___y_1420_);
v___x_1451_ = v_reuseFailAlloc_1461_;
goto v_reusejp_1450_;
}
v_reusejp_1450_:
{
lean_object* v___x_1453_; 
lean_inc(v_name_1424_);
if (v_isShared_1434_ == 0)
{
lean_ctor_set(v___x_1433_, 1, v_private_1436_);
lean_ctor_set(v___x_1433_, 0, v_name_1424_);
v___x_1453_ = v___x_1433_;
goto v_reusejp_1452_;
}
else
{
lean_object* v_reuseFailAlloc_1460_; 
v_reuseFailAlloc_1460_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1460_, 0, v_name_1424_);
lean_ctor_set(v_reuseFailAlloc_1460_, 1, v_private_1436_);
v___x_1453_ = v_reuseFailAlloc_1460_;
goto v_reusejp_1452_;
}
v_reusejp_1452_:
{
lean_object* v___x_1454_; lean_object* v___x_1455_; lean_object* v___x_1456_; lean_object* v___x_1457_; lean_object* v___x_1458_; lean_object* v___x_1459_; 
lean_inc(v_name_1439_);
v___x_1454_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1454_, 0, v_name_1439_);
lean_ctor_set(v___x_1454_, 1, v_private_1449_);
v___x_1455_ = lean_unsigned_to_nat(3u);
v___x_1456_ = lean_mk_empty_array_with_capacity(v___x_1455_);
v___x_1457_ = lean_array_push(v___x_1456_, v___x_1451_);
v___x_1458_ = lean_array_push(v___x_1457_, v___x_1453_);
v___x_1459_ = lean_array_push(v___x_1458_, v___x_1454_);
return v___x_1459_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_go___at___00Lean_findSortedByNameCore_x3f___at___00Lean_IR_findEnvDecl_spec__1_spec__2___redArg(lean_object* v_entries_1489_, lean_object* v_declName_1490_, lean_object* v_lo_1491_, lean_object* v_hi_1492_){
_start:
{
lean_object* v___x_1493_; lean_object* v___x_1494_; lean_object* v_m_1495_; lean_object* v_e_1496_; lean_object* v___y_1498_; lean_object* v_f_1512_; 
v___x_1493_ = lean_nat_add(v_lo_1491_, v_hi_1492_);
v___x_1494_ = lean_unsigned_to_nat(1u);
v_m_1495_ = lean_nat_shiftr(v___x_1493_, v___x_1494_);
lean_dec(v___x_1493_);
v_e_1496_ = lean_array_fget_borrowed(v_entries_1489_, v_m_1495_);
v_f_1512_ = lean_ctor_get(v_e_1496_, 0);
v___y_1498_ = v_f_1512_;
goto v___jp_1497_;
v___jp_1497_:
{
uint8_t v___x_1499_; 
v___x_1499_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v___y_1498_, v_declName_1490_);
switch(v___x_1499_)
{
case 0:
{
uint8_t v___x_1500_; 
lean_dec(v_lo_1491_);
v___x_1500_ = lean_nat_dec_lt(v_m_1495_, v_hi_1492_);
if (v___x_1500_ == 0)
{
lean_object* v___x_1501_; 
lean_dec(v_m_1495_);
lean_dec(v_hi_1492_);
v___x_1501_ = lean_box(0);
return v___x_1501_;
}
else
{
lean_object* v___x_1502_; 
v___x_1502_ = lean_nat_add(v_m_1495_, v___x_1494_);
lean_dec(v_m_1495_);
v_lo_1491_ = v___x_1502_;
goto _start;
}
}
case 1:
{
lean_object* v___x_1504_; 
lean_dec(v_m_1495_);
lean_dec(v_hi_1492_);
lean_dec(v_lo_1491_);
lean_inc(v_e_1496_);
v___x_1504_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1504_, 0, v_e_1496_);
return v___x_1504_;
}
case 2:
{
lean_object* v___x_1505_; uint8_t v___x_1506_; 
lean_dec(v_hi_1492_);
v___x_1505_ = lean_unsigned_to_nat(0u);
v___x_1506_ = lean_nat_dec_eq(v_m_1495_, v___x_1505_);
if (v___x_1506_ == 0)
{
lean_object* v___x_1507_; uint8_t v___x_1508_; 
v___x_1507_ = lean_nat_sub(v_m_1495_, v___x_1494_);
lean_dec(v_m_1495_);
v___x_1508_ = lean_nat_dec_lt(v___x_1507_, v_lo_1491_);
if (v___x_1508_ == 0)
{
v_hi_1492_ = v___x_1507_;
goto _start;
}
else
{
lean_object* v___x_1510_; 
lean_dec(v___x_1507_);
lean_dec(v_lo_1491_);
v___x_1510_ = lean_box(0);
return v___x_1510_;
}
}
else
{
lean_object* v___x_1511_; 
lean_dec(v_m_1495_);
lean_dec(v_lo_1491_);
v___x_1511_ = lean_box(0);
return v___x_1511_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_go___at___00Lean_findSortedByNameCore_x3f___at___00Lean_IR_findEnvDecl_spec__1_spec__2___redArg___boxed(lean_object* v_entries_1513_, lean_object* v_declName_1514_, lean_object* v_lo_1515_, lean_object* v_hi_1516_){
_start:
{
lean_object* v_res_1517_; 
v_res_1517_ = l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_go___at___00Lean_findSortedByNameCore_x3f___at___00Lean_IR_findEnvDecl_spec__1_spec__2___redArg(v_entries_1513_, v_declName_1514_, v_lo_1515_, v_hi_1516_);
lean_dec(v_declName_1514_);
lean_dec_ref(v_entries_1513_);
return v_res_1517_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_goUSize___at___00Lean_findSortedByNameCore_x3f___at___00Lean_IR_findEnvDecl_spec__1_spec__3___redArg(lean_object* v_entries_1518_, lean_object* v_declName_1519_, size_t v_lo_1520_, size_t v_hi_1521_){
_start:
{
size_t v___x_1522_; size_t v___x_1523_; size_t v_m_1524_; lean_object* v_e_1525_; lean_object* v___y_1527_; lean_object* v_f_1538_; 
v___x_1522_ = lean_usize_add(v_lo_1520_, v_hi_1521_);
v___x_1523_ = ((size_t)1ULL);
v_m_1524_ = lean_usize_shift_right(v___x_1522_, v___x_1523_);
v_e_1525_ = lean_array_uget_borrowed(v_entries_1518_, v_m_1524_);
v_f_1538_ = lean_ctor_get(v_e_1525_, 0);
v___y_1527_ = v_f_1538_;
goto v___jp_1526_;
v___jp_1526_:
{
uint8_t v___x_1528_; 
v___x_1528_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v___y_1527_, v_declName_1519_);
switch(v___x_1528_)
{
case 0:
{
size_t v___x_1529_; uint8_t v___x_1530_; 
v___x_1529_ = lean_usize_add(v_m_1524_, v___x_1523_);
v___x_1530_ = lean_usize_dec_le(v___x_1529_, v_hi_1521_);
if (v___x_1530_ == 0)
{
lean_object* v___x_1531_; 
v___x_1531_ = lean_box(0);
return v___x_1531_;
}
else
{
v_lo_1520_ = v___x_1529_;
goto _start;
}
}
case 1:
{
lean_object* v___x_1533_; 
lean_inc(v_e_1525_);
v___x_1533_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1533_, 0, v_e_1525_);
return v___x_1533_;
}
case 2:
{
uint8_t v___x_1534_; 
v___x_1534_ = lean_usize_dec_lt(v_lo_1520_, v_m_1524_);
if (v___x_1534_ == 0)
{
lean_object* v___x_1535_; 
v___x_1535_ = lean_box(0);
return v___x_1535_;
}
else
{
size_t v___x_1536_; 
v___x_1536_ = lean_usize_sub(v_m_1524_, v___x_1523_);
v_hi_1521_ = v___x_1536_;
goto _start;
}
}
default: LEAN_UNREACHABLE();
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_goUSize___at___00Lean_findSortedByNameCore_x3f___at___00Lean_IR_findEnvDecl_spec__1_spec__3___redArg___boxed(lean_object* v_entries_1539_, lean_object* v_declName_1540_, lean_object* v_lo_1541_, lean_object* v_hi_1542_){
_start:
{
size_t v_lo_boxed_1543_; size_t v_hi_boxed_1544_; lean_object* v_res_1545_; 
v_lo_boxed_1543_ = lean_unbox_usize(v_lo_1541_);
lean_dec(v_lo_1541_);
v_hi_boxed_1544_ = lean_unbox_usize(v_hi_1542_);
lean_dec(v_hi_1542_);
v_res_1545_ = l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_goUSize___at___00Lean_findSortedByNameCore_x3f___at___00Lean_IR_findEnvDecl_spec__1_spec__3___redArg(v_entries_1539_, v_declName_1540_, v_lo_boxed_1543_, v_hi_boxed_1544_);
lean_dec(v_declName_1540_);
lean_dec_ref(v_entries_1539_);
return v_res_1545_;
}
}
LEAN_EXPORT lean_object* l_Lean_findSortedByNameCore_x3f___at___00Lean_IR_findEnvDecl_spec__1(lean_object* v_entries_1546_, lean_object* v_declName_1547_){
_start:
{
lean_object* v___x_1548_; lean_object* v___x_1549_; uint8_t v___x_1550_; 
v___x_1548_ = lean_unsigned_to_nat(0u);
v___x_1549_ = lean_array_get_size(v_entries_1546_);
v___x_1550_ = lean_nat_dec_lt(v___x_1548_, v___x_1549_);
if (v___x_1550_ == 0)
{
lean_object* v___x_1551_; 
v___x_1551_ = lean_box(0);
return v___x_1551_;
}
else
{
lean_object* v___x_1552_; uint8_t v___x_1553_; 
v___x_1552_ = lean_unsigned_to_nat(2147483647u);
v___x_1553_ = lean_nat_dec_lt(v___x_1549_, v___x_1552_);
if (v___x_1553_ == 0)
{
lean_object* v___x_1554_; lean_object* v___x_1555_; lean_object* v___x_1556_; 
v___x_1554_ = lean_unsigned_to_nat(1u);
v___x_1555_ = lean_nat_sub(v___x_1549_, v___x_1554_);
v___x_1556_ = l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_go___at___00Lean_findSortedByNameCore_x3f___at___00Lean_IR_findEnvDecl_spec__1_spec__2___redArg(v_entries_1546_, v_declName_1547_, v___x_1548_, v___x_1555_);
return v___x_1556_;
}
else
{
size_t v___x_1557_; lean_object* v___x_1558_; lean_object* v___x_1559_; size_t v___x_1560_; lean_object* v___x_1561_; 
v___x_1557_ = ((size_t)0ULL);
v___x_1558_ = lean_unsigned_to_nat(1u);
v___x_1559_ = lean_nat_sub(v___x_1549_, v___x_1558_);
v___x_1560_ = lean_usize_of_nat(v___x_1559_);
lean_dec(v___x_1559_);
v___x_1561_ = l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_goUSize___at___00Lean_findSortedByNameCore_x3f___at___00Lean_IR_findEnvDecl_spec__1_spec__3___redArg(v_entries_1546_, v_declName_1547_, v___x_1557_, v___x_1560_);
return v___x_1561_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_findSortedByNameCore_x3f___at___00Lean_IR_findEnvDecl_spec__1___boxed(lean_object* v_entries_1562_, lean_object* v_declName_1563_){
_start:
{
lean_object* v_res_1564_; 
v_res_1564_ = l_Lean_findSortedByNameCore_x3f___at___00Lean_IR_findEnvDecl_spec__1(v_entries_1562_, v_declName_1563_);
lean_dec(v_declName_1563_);
lean_dec_ref(v_entries_1562_);
return v_res_1564_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_1565_, lean_object* v_vals_1566_, lean_object* v_k_1567_, lean_object* v_miss_1568_, size_t v_i_1569_){
_start:
{
size_t v___x_1570_; uint8_t v___x_1571_; 
v___x_1570_ = lean_array_size(v_keys_1565_);
v___x_1571_ = lean_usize_dec_lt(v_i_1569_, v___x_1570_);
if (v___x_1571_ == 0)
{
lean_inc(v_miss_1568_);
return v_miss_1568_;
}
else
{
lean_object* v_key_1572_; uint8_t v___x_1573_; 
v_key_1572_ = lean_array_uget_borrowed(v_keys_1565_, v_i_1569_);
v___x_1573_ = lean_name_eq(v_k_1567_, v_key_1572_);
if (v___x_1573_ == 0)
{
size_t v___x_1574_; size_t v___x_1575_; 
v___x_1574_ = ((size_t)1ULL);
v___x_1575_ = lean_usize_add(v_i_1569_, v___x_1574_);
v_i_1569_ = v___x_1575_;
goto _start;
}
else
{
lean_object* v___x_1577_; lean_object* v___x_1578_; 
v___x_1577_ = lean_array_uget_borrowed(v_vals_1566_, v_i_1569_);
lean_inc(v___x_1577_);
v___x_1578_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1578_, 0, v___x_1577_);
return v___x_1578_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_1579_, lean_object* v_vals_1580_, lean_object* v_k_1581_, lean_object* v_miss_1582_, lean_object* v_i_1583_){
_start:
{
size_t v_i_boxed_1584_; lean_object* v_res_1585_; 
v_i_boxed_1584_ = lean_unbox_usize(v_i_1583_);
lean_dec(v_i_1583_);
v_res_1585_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0_spec__1___redArg(v_keys_1579_, v_vals_1580_, v_k_1581_, v_miss_1582_, v_i_boxed_1584_);
lean_dec(v_miss_1582_);
lean_dec(v_k_1581_);
lean_dec_ref(v_vals_1580_);
lean_dec_ref(v_keys_1579_);
return v_res_1585_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0___redArg(lean_object* v_x_1586_, size_t v_x_1587_, lean_object* v_x_1588_){
_start:
{
if (lean_ptr_tag(v_x_1586_) == 0)
{
lean_object* v_es_1589_; lean_object* v___x_1590_; size_t v___x_1591_; size_t v___x_1592_; lean_object* v_j_1593_; lean_object* v___x_1594_; 
v_es_1589_ = lean_ctor_get(v_x_1586_, 0);
v___x_1590_ = lean_box(2);
v___x_1591_ = ((size_t)31ULL);
v___x_1592_ = lean_usize_land(v_x_1587_, v___x_1591_);
v_j_1593_ = lean_usize_to_nat(v___x_1592_);
v___x_1594_ = lean_array_get_borrowed(v___x_1590_, v_es_1589_, v_j_1593_);
lean_dec(v_j_1593_);
switch(lean_obj_tag(v___x_1594_))
{
case 0:
{
lean_object* v_key_1595_; lean_object* v_val_1596_; uint8_t v___x_1597_; 
v_key_1595_ = lean_ctor_get(v___x_1594_, 0);
v_val_1596_ = lean_ctor_get(v___x_1594_, 1);
v___x_1597_ = lean_name_eq(v_x_1588_, v_key_1595_);
if (v___x_1597_ == 0)
{
lean_object* v___x_1598_; 
v___x_1598_ = lean_box(0);
return v___x_1598_;
}
else
{
lean_object* v___x_1599_; 
lean_inc(v_val_1596_);
v___x_1599_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1599_, 0, v_val_1596_);
return v___x_1599_;
}
}
case 1:
{
lean_object* v_node_1600_; size_t v___x_1601_; size_t v___x_1602_; 
v_node_1600_ = lean_ctor_get(v___x_1594_, 0);
v___x_1601_ = ((size_t)5ULL);
v___x_1602_ = lean_usize_shift_right(v_x_1587_, v___x_1601_);
v_x_1586_ = v_node_1600_;
v_x_1587_ = v___x_1602_;
goto _start;
}
case 2:
{
lean_object* v___x_1604_; 
v___x_1604_ = lean_box(0);
return v___x_1604_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_1605_; lean_object* v_vs_1606_; lean_object* v___x_1607_; size_t v_i_1608_; lean_object* v___x_1609_; 
v_ks_1605_ = lean_ctor_get(v_x_1586_, 0);
v_vs_1606_ = lean_ctor_get(v_x_1586_, 1);
v___x_1607_ = lean_box(0);
v_i_1608_ = ((size_t)0ULL);
v___x_1609_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0_spec__1___redArg(v_ks_1605_, v_vs_1606_, v_x_1588_, v___x_1607_, v_i_1608_);
return v___x_1609_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0___redArg___boxed(lean_object* v_x_1610_, lean_object* v_x_1611_, lean_object* v_x_1612_){
_start:
{
size_t v_x_503__boxed_1613_; lean_object* v_res_1614_; 
v_x_503__boxed_1613_ = lean_unbox_usize(v_x_1611_);
lean_dec(v_x_1611_);
v_res_1614_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0___redArg(v_x_1610_, v_x_503__boxed_1613_, v_x_1612_);
lean_dec(v_x_1612_);
lean_dec_ref(v_x_1610_);
return v_res_1614_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0___redArg(lean_object* v_x_1615_, lean_object* v_x_1616_){
_start:
{
uint64_t v___y_1618_; 
if (lean_obj_tag(v_x_1616_) == 0)
{
uint64_t v___x_1621_; 
v___x_1621_ = 1723ULL;
v___y_1618_ = v___x_1621_;
goto v___jp_1617_;
}
else
{
uint64_t v_hash_1622_; 
v_hash_1622_ = lean_ctor_get_uint64(v_x_1616_, sizeof(void*)*2);
v___y_1618_ = v_hash_1622_;
goto v___jp_1617_;
}
v___jp_1617_:
{
size_t v___x_1619_; lean_object* v___x_1620_; 
v___x_1619_ = lean_uint64_to_usize(v___y_1618_);
v___x_1620_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0___redArg(v_x_1615_, v___x_1619_, v_x_1616_);
return v___x_1620_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0___redArg___boxed(lean_object* v_x_1623_, lean_object* v_x_1624_){
_start:
{
lean_object* v_res_1625_; 
v_res_1625_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0___redArg(v_x_1623_, v_x_1624_);
lean_dec(v_x_1624_);
lean_dec_ref(v_x_1623_);
return v_res_1625_;
}
}
static lean_object* _init_l_Lean_IR_findEnvDecl___closed__0(void){
_start:
{
lean_object* v___x_1626_; lean_object* v___x_1627_; 
v___x_1626_ = lean_obj_once(&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0, &l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0_once, _init_l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0);
v___x_1627_ = lean_thunk_pure(v___x_1626_);
return v___x_1627_;
}
}
static lean_object* _init_l_Lean_IR_findEnvDecl___closed__1(void){
_start:
{
lean_object* v___x_1628_; lean_object* v___x_1629_; lean_object* v___x_1630_; 
v___x_1628_ = lean_obj_once(&l_Lean_IR_findEnvDecl___closed__0, &l_Lean_IR_findEnvDecl___closed__0_once, _init_l_Lean_IR_findEnvDecl___closed__0);
v___x_1629_ = lean_box(0);
v___x_1630_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1630_, 0, v___x_1629_);
lean_ctor_set(v___x_1630_, 1, v___x_1628_);
return v___x_1630_;
}
}
static lean_object* _init_l_Lean_IR_findEnvDecl___closed__2(void){
_start:
{
lean_object* v___x_1631_; lean_object* v___x_1632_; 
v___x_1631_ = lean_obj_once(&l_Lean_IR_findEnvDecl___closed__1, &l_Lean_IR_findEnvDecl___closed__1_once, _init_l_Lean_IR_findEnvDecl___closed__1);
v___x_1632_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_1631_);
return v___x_1632_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findEnvDecl(lean_object* v_env_1633_, lean_object* v_declName_1634_){
_start:
{
lean_object* v___x_1635_; lean_object* v___x_1636_; lean_object* v___x_1648_; 
v___x_1635_ = lean_obj_once(&l_Lean_IR_findEnvDecl___closed__1, &l_Lean_IR_findEnvDecl___closed__1_once, _init_l_Lean_IR_findEnvDecl___closed__1);
v___x_1636_ = l_Lean_IR_declMapExt;
v___x_1648_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1633_, v_declName_1634_);
if (!lean_is_scalar(v___x_1648_))
{
lean_object* v_val_1649_; lean_object* v___x_1650_; lean_object* v___x_1651_; 
v_val_1649_ = lean_ctor_get(v___x_1648_, 0);
lean_inc(v_val_1649_);
lean_dec_ref_known(v___x_1648_, 1);
v___x_1650_ = l_Lean_PersistentEnvExtension_getModuleIREntries___redArg(v___x_1635_, v___x_1636_, v_env_1633_, v_val_1649_);
v___x_1651_ = l_Lean_findSortedByNameCore_x3f___at___00Lean_IR_findEnvDecl_spec__1(v___x_1650_, v_declName_1634_);
lean_dec_ref(v___x_1650_);
if (!lean_is_scalar(v___x_1651_))
{
lean_dec(v_val_1649_);
return v___x_1651_;
}
else
{
uint8_t v___x_1652_; lean_object* v___x_1653_; lean_object* v___x_1654_; 
v___x_1652_ = 0;
v___x_1653_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_1635_, v___x_1636_, v_env_1633_, v_val_1649_, v___x_1652_);
lean_dec(v_val_1649_);
v___x_1654_ = l_Lean_findSortedByNameCore_x3f___at___00Lean_IR_findEnvDecl_spec__1(v___x_1653_, v_declName_1634_);
lean_dec_ref(v___x_1653_);
if (!lean_is_scalar(v___x_1654_))
{
return v___x_1654_;
}
else
{
goto v___jp_1637_;
}
}
}
else
{
goto v___jp_1637_;
}
v___jp_1637_:
{
lean_object* v_toEnvExtension_1638_; lean_object* v_asyncMode_1639_; lean_object* v___x_1640_; uint8_t v___x_1641_; lean_object* v___x_1642_; lean_object* v___x_1643_; lean_object* v_state_1644_; lean_object* v_snd_1645_; lean_object* v___x_1646_; lean_object* v___x_1647_; 
v_toEnvExtension_1638_ = lean_ctor_get(v___x_1636_, 0);
v_asyncMode_1639_ = lean_ctor_get(v_toEnvExtension_1638_, 2);
v___x_1640_ = lean_box(0);
v___x_1641_ = 0;
v___x_1642_ = lean_obj_once(&l_Lean_IR_findEnvDecl___closed__2, &l_Lean_IR_findEnvDecl___closed__2_once, _init_l_Lean_IR_findEnvDecl___closed__2);
v___x_1643_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1642_, v_toEnvExtension_1638_, v_env_1633_, v_asyncMode_1639_, v___x_1640_, v___x_1641_);
v_state_1644_ = lean_ctor_get(v___x_1643_, 1);
lean_inc(v_state_1644_);
lean_dec(v___x_1643_);
v_snd_1645_ = lean_ctor_get(v_state_1644_, 1);
lean_inc(v_snd_1645_);
lean_dec(v_state_1644_);
v___x_1646_ = lean_thunk_get_own(v_snd_1645_);
lean_dec(v_snd_1645_);
v___x_1647_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0___redArg(v___x_1646_, v_declName_1634_);
lean_dec(v___x_1646_);
return v___x_1647_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findEnvDecl___boxed(lean_object* v_env_1655_, lean_object* v_declName_1656_){
_start:
{
lean_object* v_res_1657_; 
v_res_1657_ = l_Lean_IR_findEnvDecl(v_env_1655_, v_declName_1656_);
lean_dec(v_declName_1656_);
lean_dec_ref(v_env_1655_);
return v_res_1657_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0(lean_object* v_00_u03b2_1658_, lean_object* v_x_1659_, lean_object* v_x_1660_){
_start:
{
lean_object* v___x_1661_; 
v___x_1661_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0___redArg(v_x_1659_, v_x_1660_);
return v___x_1661_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0___boxed(lean_object* v_00_u03b2_1662_, lean_object* v_x_1663_, lean_object* v_x_1664_){
_start:
{
lean_object* v_res_1665_; 
v_res_1665_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0(v_00_u03b2_1662_, v_x_1663_, v_x_1664_);
lean_dec(v_x_1664_);
lean_dec_ref(v_x_1663_);
return v_res_1665_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0(lean_object* v_00_u03b2_1666_, lean_object* v_x_1667_, size_t v_x_1668_, lean_object* v_x_1669_){
_start:
{
lean_object* v___x_1670_; 
v___x_1670_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0___redArg(v_x_1667_, v_x_1668_, v_x_1669_);
return v___x_1670_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1671_, lean_object* v_x_1672_, lean_object* v_x_1673_, lean_object* v_x_1674_){
_start:
{
size_t v_x_630__boxed_1675_; lean_object* v_res_1676_; 
v_x_630__boxed_1675_ = lean_unbox_usize(v_x_1673_);
lean_dec(v_x_1673_);
v_res_1676_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0(v_00_u03b2_1671_, v_x_1672_, v_x_630__boxed_1675_, v_x_1674_);
lean_dec(v_x_1674_);
lean_dec_ref(v_x_1672_);
return v_res_1676_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_go___at___00Lean_findSortedByNameCore_x3f___at___00Lean_IR_findEnvDecl_spec__1_spec__2(lean_object* v_entries_1677_, lean_object* v_declName_1678_, lean_object* v_lo_1679_, lean_object* v_hi_1680_, lean_object* v_hlo_1681_, lean_object* v_hhi_1682_){
_start:
{
lean_object* v___x_1683_; 
v___x_1683_ = l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_go___at___00Lean_findSortedByNameCore_x3f___at___00Lean_IR_findEnvDecl_spec__1_spec__2___redArg(v_entries_1677_, v_declName_1678_, v_lo_1679_, v_hi_1680_);
return v___x_1683_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_go___at___00Lean_findSortedByNameCore_x3f___at___00Lean_IR_findEnvDecl_spec__1_spec__2___boxed(lean_object* v_entries_1684_, lean_object* v_declName_1685_, lean_object* v_lo_1686_, lean_object* v_hi_1687_, lean_object* v_hlo_1688_, lean_object* v_hhi_1689_){
_start:
{
lean_object* v_res_1690_; 
v_res_1690_ = l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_go___at___00Lean_findSortedByNameCore_x3f___at___00Lean_IR_findEnvDecl_spec__1_spec__2(v_entries_1684_, v_declName_1685_, v_lo_1686_, v_hi_1687_, v_hlo_1688_, v_hhi_1689_);
lean_dec(v_declName_1685_);
lean_dec_ref(v_entries_1684_);
return v_res_1690_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_goUSize___at___00Lean_findSortedByNameCore_x3f___at___00Lean_IR_findEnvDecl_spec__1_spec__3(lean_object* v_entries_1691_, lean_object* v_declName_1692_, lean_object* v_hsize_1693_, size_t v_lo_1694_, size_t v_hi_1695_, lean_object* v_hlo_1696_, lean_object* v_hhi_1697_){
_start:
{
lean_object* v___x_1698_; 
v___x_1698_ = l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_goUSize___at___00Lean_findSortedByNameCore_x3f___at___00Lean_IR_findEnvDecl_spec__1_spec__3___redArg(v_entries_1691_, v_declName_1692_, v_lo_1694_, v_hi_1695_);
return v___x_1698_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_goUSize___at___00Lean_findSortedByNameCore_x3f___at___00Lean_IR_findEnvDecl_spec__1_spec__3___boxed(lean_object* v_entries_1699_, lean_object* v_declName_1700_, lean_object* v_hsize_1701_, lean_object* v_lo_1702_, lean_object* v_hi_1703_, lean_object* v_hlo_1704_, lean_object* v_hhi_1705_){
_start:
{
size_t v_lo_boxed_1706_; size_t v_hi_boxed_1707_; lean_object* v_res_1708_; 
v_lo_boxed_1706_ = lean_unbox_usize(v_lo_1702_);
lean_dec(v_lo_1702_);
v_hi_boxed_1707_ = lean_unbox_usize(v_hi_1703_);
lean_dec(v_hi_1703_);
v_res_1708_ = l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_goUSize___at___00Lean_findSortedByNameCore_x3f___at___00Lean_IR_findEnvDecl_spec__1_spec__3(v_entries_1699_, v_declName_1700_, v_hsize_1701_, v_lo_boxed_1706_, v_hi_boxed_1707_, v_hlo_1704_, v_hhi_1705_);
lean_dec(v_declName_1700_);
lean_dec_ref(v_entries_1699_);
return v_res_1708_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1709_, lean_object* v_keys_1710_, lean_object* v_vals_1711_, lean_object* v_heq_1712_, lean_object* v_k_1713_, lean_object* v_miss_1714_, size_t v_i_1715_){
_start:
{
lean_object* v___x_1716_; 
v___x_1716_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0_spec__1___redArg(v_keys_1710_, v_vals_1711_, v_k_1713_, v_miss_1714_, v_i_1715_);
return v___x_1716_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1717_, lean_object* v_keys_1718_, lean_object* v_vals_1719_, lean_object* v_heq_1720_, lean_object* v_k_1721_, lean_object* v_miss_1722_, lean_object* v_i_1723_){
_start:
{
size_t v_i_boxed_1724_; lean_object* v_res_1725_; 
v_i_boxed_1724_ = lean_unbox_usize(v_i_1723_);
lean_dec(v_i_1723_);
v_res_1725_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0_spec__1(v_00_u03b2_1717_, v_keys_1718_, v_vals_1719_, v_heq_1720_, v_k_1721_, v_miss_1722_, v_i_boxed_1724_);
lean_dec(v_miss_1722_);
lean_dec(v_k_1721_);
lean_dec_ref(v_vals_1719_);
lean_dec_ref(v_keys_1718_);
return v_res_1725_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_decodeModIdx(lean_object* v_m_1726_){
_start:
{
lean_object* v___x_1727_; uint8_t v___x_1728_; 
v___x_1727_ = lean_unsigned_to_nat(0u);
v___x_1728_ = lean_nat_dec_eq(v_m_1726_, v___x_1727_);
if (v___x_1728_ == 0)
{
lean_object* v___x_1729_; lean_object* v___x_1730_; lean_object* v___x_1731_; 
v___x_1729_ = lean_unsigned_to_nat(1u);
v___x_1730_ = lean_nat_sub(v_m_1726_, v___x_1729_);
v___x_1731_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1731_, 0, v___x_1730_);
return v___x_1731_;
}
else
{
lean_object* v___x_1732_; 
v___x_1732_ = lean_box(0);
return v___x_1732_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_decodeModIdx___boxed(lean_object* v_m_1733_){
_start:
{
lean_object* v_res_1734_; 
v_res_1734_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_decodeModIdx(v_m_1733_);
lean_dec(v_m_1733_);
return v_res_1734_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findInterpDeclAt(lean_object* v_env_1735_, lean_object* v_modIdx_x3f_1736_, lean_object* v_declName_1737_){
_start:
{
lean_object* v___x_1738_; 
v___x_1738_ = lean_obj_once(&l_Lean_IR_findEnvDecl___closed__1, &l_Lean_IR_findEnvDecl___closed__1_once, _init_l_Lean_IR_findEnvDecl___closed__1);
if (!lean_is_scalar(v_modIdx_x3f_1736_))
{
lean_object* v_val_1750_; lean_object* v___x_1751_; lean_object* v___x_1752_; lean_object* v___x_1753_; 
v_val_1750_ = lean_ctor_get(v_modIdx_x3f_1736_, 0);
v___x_1751_ = l_Lean_IR_declMapExt;
v___x_1752_ = l_Lean_PersistentEnvExtension_getModuleIREntries___redArg(v___x_1738_, v___x_1751_, v_env_1735_, v_val_1750_);
v___x_1753_ = l_Lean_findSortedByNameCore_x3f___at___00Lean_IR_findEnvDecl_spec__1(v___x_1752_, v_declName_1737_);
lean_dec_ref(v___x_1752_);
if (!lean_is_scalar(v___x_1753_))
{
return v___x_1753_;
}
else
{
uint8_t v___x_1754_; lean_object* v___x_1755_; lean_object* v___x_1756_; 
v___x_1754_ = 0;
v___x_1755_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_1738_, v___x_1751_, v_env_1735_, v_val_1750_, v___x_1754_);
v___x_1756_ = l_Lean_findSortedByNameCore_x3f___at___00Lean_IR_findEnvDecl_spec__1(v___x_1755_, v_declName_1737_);
lean_dec_ref(v___x_1755_);
return v___x_1756_;
}
}
else
{
lean_object* v___x_1739_; lean_object* v_toEnvExtension_1740_; lean_object* v_asyncMode_1741_; lean_object* v___x_1742_; uint8_t v___x_1743_; lean_object* v___x_1744_; lean_object* v___x_1745_; lean_object* v_state_1746_; lean_object* v_snd_1747_; lean_object* v___x_1748_; lean_object* v___x_1749_; 
v___x_1739_ = l_Lean_IR_declMapExt;
v_toEnvExtension_1740_ = lean_ctor_get(v___x_1739_, 0);
v_asyncMode_1741_ = lean_ctor_get(v_toEnvExtension_1740_, 2);
v___x_1742_ = lean_box(0);
v___x_1743_ = 0;
v___x_1744_ = lean_obj_once(&l_Lean_IR_findEnvDecl___closed__2, &l_Lean_IR_findEnvDecl___closed__2_once, _init_l_Lean_IR_findEnvDecl___closed__2);
v___x_1745_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1744_, v_toEnvExtension_1740_, v_env_1735_, v_asyncMode_1741_, v___x_1742_, v___x_1743_);
v_state_1746_ = lean_ctor_get(v___x_1745_, 1);
lean_inc(v_state_1746_);
lean_dec(v___x_1745_);
v_snd_1747_ = lean_ctor_get(v_state_1746_, 1);
lean_inc(v_snd_1747_);
lean_dec(v_state_1746_);
v___x_1748_ = lean_thunk_get_own(v_snd_1747_);
lean_dec(v_snd_1747_);
v___x_1749_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0___redArg(v___x_1748_, v_declName_1737_);
lean_dec(v___x_1748_);
return v___x_1749_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findInterpDeclAt___boxed(lean_object* v_env_1757_, lean_object* v_modIdx_x3f_1758_, lean_object* v_declName_1759_){
_start:
{
lean_object* v_res_1760_; 
v_res_1760_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findInterpDeclAt(v_env_1757_, v_modIdx_x3f_1758_, v_declName_1759_);
lean_dec(v_declName_1759_);
lean_dec(v_modIdx_x3f_1758_);
lean_dec_ref(v_env_1757_);
return v_res_1760_;
}
}
LEAN_EXPORT lean_object* lean_ir_find_env_decl(lean_object* v_env_1761_, lean_object* v_declName_1762_){
_start:
{
lean_object* v_modIdx_x3f_1763_; lean_object* v___x_1764_; 
v_modIdx_x3f_1763_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1761_, v_declName_1762_);
v___x_1764_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findInterpDeclAt(v_env_1761_, v_modIdx_x3f_1763_, v_declName_1762_);
if (!lean_is_scalar(v___x_1764_))
{
if (!lean_is_scalar(v_modIdx_x3f_1763_))
{
lean_object* v_val_1776_; lean_object* v_val_1777_; lean_object* v___x_1779_; uint8_t v_isShared_1780_; uint8_t v_isSharedCheck_1787_; 
v_val_1776_ = lean_ctor_get(v___x_1764_, 0);
lean_inc(v_val_1776_);
lean_dec_ref_known(v___x_1764_, 1);
v_val_1777_ = lean_ctor_get(v_modIdx_x3f_1763_, 0);
v_isSharedCheck_1787_ = !lean_is_exclusive(v_modIdx_x3f_1763_);
if (v_isSharedCheck_1787_ == 0)
{
v___x_1779_ = v_modIdx_x3f_1763_;
v_isShared_1780_ = v_isSharedCheck_1787_;
goto v_resetjp_1778_;
}
else
{
lean_inc(v_val_1777_);
lean_dec(v_modIdx_x3f_1763_);
v___x_1779_ = lean_box(0);
v_isShared_1780_ = v_isSharedCheck_1787_;
goto v_resetjp_1778_;
}
v_resetjp_1778_:
{
lean_object* v___x_1781_; lean_object* v___x_1782_; lean_object* v___x_1783_; lean_object* v___x_1785_; 
v___x_1781_ = lean_unsigned_to_nat(1u);
v___x_1782_ = lean_nat_add(v_val_1777_, v___x_1781_);
lean_dec(v_val_1777_);
v___x_1783_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1783_, 0, v_val_1776_);
lean_ctor_set(v___x_1783_, 1, v___x_1782_);
if (v_isShared_1780_ == 0)
{
lean_ctor_set(v___x_1779_, 0, v___x_1783_);
v___x_1785_ = v___x_1779_;
goto v_reusejp_1784_;
}
else
{
lean_object* v_reuseFailAlloc_1786_; 
v_reuseFailAlloc_1786_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1786_, 0, v___x_1783_);
v___x_1785_ = v_reuseFailAlloc_1786_;
goto v_reusejp_1784_;
}
v_reusejp_1784_:
{
return v___x_1785_;
}
}
}
else
{
lean_object* v_val_1766_; lean_object* v___x_1768_; uint8_t v_isShared_1769_; uint8_t v_isSharedCheck_1775_; 
v_val_1766_ = lean_ctor_get(v___x_1764_, 0);
v_isSharedCheck_1775_ = !lean_is_exclusive(v___x_1764_);
if (v_isSharedCheck_1775_ == 0)
{
v___x_1768_ = v___x_1764_;
v_isShared_1769_ = v_isSharedCheck_1775_;
goto v_resetjp_1767_;
}
else
{
lean_inc(v_val_1766_);
lean_dec(v___x_1764_);
v___x_1768_ = lean_box(0);
v_isShared_1769_ = v_isSharedCheck_1775_;
goto v_resetjp_1767_;
}
v_resetjp_1767_:
{
lean_object* v___x_1770_; lean_object* v___x_1771_; lean_object* v___x_1773_; 
v___x_1770_ = lean_unsigned_to_nat(0u);
v___x_1771_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1771_, 0, v_val_1766_);
lean_ctor_set(v___x_1771_, 1, v___x_1770_);
if (v_isShared_1769_ == 0)
{
lean_ctor_set(v___x_1768_, 0, v___x_1771_);
v___x_1773_ = v___x_1768_;
goto v_reusejp_1772_;
}
else
{
lean_object* v_reuseFailAlloc_1774_; 
v_reuseFailAlloc_1774_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1774_, 0, v___x_1771_);
v___x_1773_ = v_reuseFailAlloc_1774_;
goto v_reusejp_1772_;
}
v_reusejp_1772_:
{
return v___x_1773_;
}
}
}
}
else
{
lean_object* v___x_1765_; 
lean_dec(v_modIdx_x3f_1763_);
v___x_1765_ = lean_box(0);
return v___x_1765_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findInterpDecl___boxed(lean_object* v_env_1788_, lean_object* v_declName_1789_){
_start:
{
lean_object* v_res_1790_; 
v_res_1790_ = lean_ir_find_env_decl(v_env_1788_, v_declName_1789_);
lean_dec(v_declName_1789_);
lean_dec_ref(v_env_1788_);
return v_res_1790_;
}
}
LEAN_EXPORT lean_object* lean_ir_find_env_decl_in(lean_object* v_env_1791_, lean_object* v_mod_1792_, lean_object* v_declName_1793_){
_start:
{
lean_object* v___x_1794_; 
v___x_1794_ = l_Lean_Environment_getModuleIdx_x3f(v_env_1791_, v_mod_1792_);
if (!lean_is_scalar(v___x_1794_))
{
lean_object* v_val_1807_; lean_object* v___x_1808_; 
v_val_1807_ = lean_ctor_get(v___x_1794_, 0);
lean_inc(v_val_1807_);
v___x_1808_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findInterpDeclAt(v_env_1791_, v___x_1794_, v_declName_1793_);
lean_dec_ref_known(v___x_1794_, 1);
if (!lean_is_scalar(v___x_1808_))
{
lean_object* v_val_1810_; lean_object* v___x_1812_; uint8_t v_isShared_1813_; uint8_t v_isSharedCheck_1820_; 
v_val_1810_ = lean_ctor_get(v___x_1808_, 0);
v_isSharedCheck_1820_ = !lean_is_exclusive(v___x_1808_);
if (v_isSharedCheck_1820_ == 0)
{
v___x_1812_ = v___x_1808_;
v_isShared_1813_ = v_isSharedCheck_1820_;
goto v_resetjp_1811_;
}
else
{
lean_inc(v_val_1810_);
lean_dec(v___x_1808_);
v___x_1812_ = lean_box(0);
v_isShared_1813_ = v_isSharedCheck_1820_;
goto v_resetjp_1811_;
}
v_resetjp_1811_:
{
lean_object* v___x_1814_; lean_object* v___x_1815_; lean_object* v___x_1816_; lean_object* v___x_1818_; 
v___x_1814_ = lean_unsigned_to_nat(1u);
v___x_1815_ = lean_nat_add(v_val_1807_, v___x_1814_);
lean_dec(v_val_1807_);
v___x_1816_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1816_, 0, v_val_1810_);
lean_ctor_set(v___x_1816_, 1, v___x_1815_);
if (v_isShared_1813_ == 0)
{
lean_ctor_set(v___x_1812_, 0, v___x_1816_);
v___x_1818_ = v___x_1812_;
goto v_reusejp_1817_;
}
else
{
lean_object* v_reuseFailAlloc_1819_; 
v_reuseFailAlloc_1819_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1819_, 0, v___x_1816_);
v___x_1818_ = v_reuseFailAlloc_1819_;
goto v_reusejp_1817_;
}
v_reusejp_1817_:
{
return v___x_1818_;
}
}
}
else
{
lean_object* v___x_1809_; 
lean_dec(v_val_1807_);
v___x_1809_ = lean_box(0);
return v___x_1809_;
}
}
else
{
lean_object* v___x_1795_; 
v___x_1795_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findInterpDeclAt(v_env_1791_, v___x_1794_, v_declName_1793_);
if (!lean_is_scalar(v___x_1795_))
{
lean_object* v_val_1797_; lean_object* v___x_1799_; uint8_t v_isShared_1800_; uint8_t v_isSharedCheck_1806_; 
v_val_1797_ = lean_ctor_get(v___x_1795_, 0);
v_isSharedCheck_1806_ = !lean_is_exclusive(v___x_1795_);
if (v_isSharedCheck_1806_ == 0)
{
v___x_1799_ = v___x_1795_;
v_isShared_1800_ = v_isSharedCheck_1806_;
goto v_resetjp_1798_;
}
else
{
lean_inc(v_val_1797_);
lean_dec(v___x_1795_);
v___x_1799_ = lean_box(0);
v_isShared_1800_ = v_isSharedCheck_1806_;
goto v_resetjp_1798_;
}
v_resetjp_1798_:
{
lean_object* v___x_1801_; lean_object* v___x_1802_; lean_object* v___x_1804_; 
v___x_1801_ = lean_unsigned_to_nat(0u);
v___x_1802_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1802_, 0, v_val_1797_);
lean_ctor_set(v___x_1802_, 1, v___x_1801_);
if (v_isShared_1800_ == 0)
{
lean_ctor_set(v___x_1799_, 0, v___x_1802_);
v___x_1804_ = v___x_1799_;
goto v_reusejp_1803_;
}
else
{
lean_object* v_reuseFailAlloc_1805_; 
v_reuseFailAlloc_1805_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1805_, 0, v___x_1802_);
v___x_1804_ = v_reuseFailAlloc_1805_;
goto v_reusejp_1803_;
}
v_reusejp_1803_:
{
return v___x_1804_;
}
}
}
else
{
lean_object* v___x_1796_; 
v___x_1796_ = lean_box(0);
return v___x_1796_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findInterpDeclIn___boxed(lean_object* v_env_1821_, lean_object* v_mod_1822_, lean_object* v_declName_1823_){
_start:
{
lean_object* v_res_1824_; 
v_res_1824_ = lean_ir_find_env_decl_in(v_env_1821_, v_mod_1822_, v_declName_1823_);
lean_dec(v_declName_1823_);
lean_dec(v_mod_1822_);
lean_dec_ref(v_env_1821_);
return v_res_1824_;
}
}
LEAN_EXPORT lean_object* lean_ir_find_env_decl_boxed_at(lean_object* v_env_1825_, lean_object* v_m_1826_, lean_object* v_declName_1827_){
_start:
{
lean_object* v___x_1828_; lean_object* v___x_1829_; lean_object* v___x_1830_; 
v___x_1828_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_decodeModIdx(v_m_1826_);
lean_inc(v_declName_1827_);
v___x_1829_ = l_Lean_Compiler_LCNF_mkBoxedName(v_declName_1827_);
v___x_1830_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findInterpDeclAt(v_env_1825_, v___x_1828_, v___x_1829_);
lean_dec(v___x_1829_);
lean_dec(v___x_1828_);
return v___x_1830_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findInterpDeclBoxedAt___boxed(lean_object* v_env_1831_, lean_object* v_m_1832_, lean_object* v_declName_1833_){
_start:
{
lean_object* v_res_1834_; 
v_res_1834_ = lean_ir_find_env_decl_boxed_at(v_env_1831_, v_m_1832_, v_declName_1833_);
lean_dec(v_declName_1833_);
lean_dec(v_m_1832_);
lean_dec_ref(v_env_1831_);
return v_res_1834_;
}
}
LEAN_EXPORT lean_object* lean_ir_get_symbol_stem_at(lean_object* v_env_1835_, lean_object* v_m_1836_, lean_object* v_declName_1837_){
_start:
{
lean_object* v___x_1838_; lean_object* v___x_1839_; 
v___x_1838_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_decodeModIdx(v_m_1836_);
v___x_1839_ = l_Lean_getSymbolStem(v_env_1835_, v_declName_1837_, v___x_1838_);
lean_dec(v___x_1838_);
return v___x_1839_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getInterpSymbolStemAt___boxed(lean_object* v_env_1840_, lean_object* v_m_1841_, lean_object* v_declName_1842_){
_start:
{
lean_object* v_res_1843_; 
v_res_1843_ = lean_ir_get_symbol_stem_at(v_env_1840_, v_m_1841_, v_declName_1842_);
lean_dec(v_declName_1842_);
lean_dec(v_m_1841_);
lean_dec_ref(v_env_1840_);
return v_res_1843_;
}
}
LEAN_EXPORT lean_object* lean_ir_get_module_name_at(lean_object* v_env_1844_, lean_object* v_m_1845_){
_start:
{
lean_object* v___x_1846_; 
v___x_1846_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_decodeModIdx(v_m_1845_);
if (!lean_is_scalar(v___x_1846_))
{
lean_object* v_val_1848_; lean_object* v___x_1849_; lean_object* v_moduleNames_1850_; lean_object* v___x_1851_; uint8_t v___x_1852_; 
v_val_1848_ = lean_ctor_get(v___x_1846_, 0);
lean_inc(v_val_1848_);
lean_dec_ref_known(v___x_1846_, 1);
v___x_1849_ = l_Lean_Environment_header(v_env_1844_);
v_moduleNames_1850_ = lean_ctor_get(v___x_1849_, 4);
lean_inc_ref(v_moduleNames_1850_);
lean_dec_ref(v___x_1849_);
v___x_1851_ = lean_array_get_size(v_moduleNames_1850_);
v___x_1852_ = lean_nat_dec_lt(v_val_1848_, v___x_1851_);
if (v___x_1852_ == 0)
{
lean_object* v___x_1853_; 
lean_dec_ref(v_moduleNames_1850_);
lean_dec(v_val_1848_);
v___x_1853_ = lean_box(0);
return v___x_1853_;
}
else
{
lean_object* v___x_1854_; 
v___x_1854_ = lean_array_fget(v_moduleNames_1850_, v_val_1848_);
lean_dec(v_val_1848_);
lean_dec_ref(v_moduleNames_1850_);
return v___x_1854_;
}
}
else
{
lean_object* v___x_1847_; 
v___x_1847_ = lean_box(0);
return v___x_1847_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getModuleNameAt___boxed(lean_object* v_env_1855_, lean_object* v_m_1856_){
_start:
{
lean_object* v_res_1857_; 
v_res_1857_ = lean_ir_get_module_name_at(v_env_1855_, v_m_1856_);
lean_dec(v_m_1856_);
lean_dec_ref(v_env_1855_);
return v_res_1857_;
}
}
LEAN_EXPORT lean_object* lean_ir_get_regular_init_fn_name_at(lean_object* v_env_1858_, lean_object* v_m_1859_, lean_object* v_declName_1860_){
_start:
{
lean_object* v___x_1861_; lean_object* v___x_1862_; lean_object* v___x_1863_; 
v___x_1861_ = l_Lean_regularInitAttr;
v___x_1862_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_decodeModIdx(v_m_1859_);
lean_inc(v_declName_1860_);
v___x_1863_ = l_Lean_getInitFnNameForCore_x3f(v_env_1858_, v___x_1861_, v_declName_1860_, v___x_1862_);
lean_dec(v___x_1862_);
return v___x_1863_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getInterpRegularInitFnNameAt___boxed(lean_object* v_env_1864_, lean_object* v_m_1865_, lean_object* v_declName_1866_){
_start:
{
lean_object* v_res_1867_; 
v_res_1867_ = lean_ir_get_regular_init_fn_name_at(v_env_1864_, v_m_1865_, v_declName_1866_);
lean_dec(v_declName_1866_);
lean_dec(v_m_1865_);
lean_dec_ref(v_env_1864_);
return v_res_1867_;
}
}
LEAN_EXPORT lean_object* lean_ir_get_init_fn_name_at(lean_object* v_env_1868_, lean_object* v_m_1869_, lean_object* v_declName_1870_){
_start:
{
lean_object* v_modIdx_x3f_1871_; lean_object* v___x_1872_; lean_object* v___x_1873_; 
v_modIdx_x3f_1871_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_decodeModIdx(v_m_1869_);
v___x_1872_ = l_Lean_builtinInitAttr;
lean_inc(v_declName_1870_);
v___x_1873_ = l_Lean_getInitFnNameForCore_x3f(v_env_1868_, v___x_1872_, v_declName_1870_, v_modIdx_x3f_1871_);
if (!lean_is_scalar(v___x_1873_))
{
lean_dec(v_modIdx_x3f_1871_);
return v___x_1873_;
}
else
{
lean_object* v___x_1874_; lean_object* v___x_1875_; 
v___x_1874_ = l_Lean_regularInitAttr;
lean_inc(v_declName_1870_);
v___x_1875_ = l_Lean_getInitFnNameForCore_x3f(v_env_1868_, v___x_1874_, v_declName_1870_, v_modIdx_x3f_1871_);
lean_dec(v_modIdx_x3f_1871_);
return v___x_1875_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getInterpInitFnNameAt___boxed(lean_object* v_env_1876_, lean_object* v_m_1877_, lean_object* v_declName_1878_){
_start:
{
lean_object* v_res_1879_; 
v_res_1879_ = lean_ir_get_init_fn_name_at(v_env_1876_, v_m_1877_, v_declName_1878_);
lean_dec(v_declName_1878_);
lean_dec(v_m_1877_);
lean_dec_ref(v_env_1876_);
return v_res_1879_;
}
}
LEAN_EXPORT lean_object* lean_ir_get_export_name_at(lean_object* v_env_1880_, lean_object* v_m_1881_, lean_object* v_declName_1882_){
_start:
{
lean_object* v___x_1883_; lean_object* v___x_1884_; lean_object* v___x_1885_; lean_object* v___x_1886_; 
v___x_1883_ = lean_box(0);
v___x_1884_ = l_Lean_exportAttr;
v___x_1885_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_decodeModIdx(v_m_1881_);
lean_inc(v_declName_1882_);
v___x_1886_ = l_Lean_ParametricAttribute_getParam_x3f___redArg(v___x_1883_, v___x_1884_, v_env_1880_, v_declName_1882_, v___x_1885_);
lean_dec(v___x_1885_);
return v___x_1886_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getInterpExportNameAt___boxed(lean_object* v_env_1887_, lean_object* v_m_1888_, lean_object* v_declName_1889_){
_start:
{
lean_object* v_res_1890_; 
v_res_1890_ = lean_ir_get_export_name_at(v_env_1887_, v_m_1888_, v_declName_1889_);
lean_dec(v_declName_1889_);
lean_dec(v_m_1888_);
lean_dec_ref(v_env_1887_);
return v_res_1890_;
}
}
LEAN_EXPORT lean_object* lean_ir_get_sorry_dep_at(lean_object* v_env_1891_, lean_object* v_m_1892_, lean_object* v_declName_1893_){
_start:
{
lean_object* v___x_1897_; lean_object* v___x_1898_; 
v___x_1897_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_decodeModIdx(v_m_1892_);
v___x_1898_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findInterpDeclAt(v_env_1891_, v___x_1897_, v_declName_1893_);
lean_dec(v___x_1897_);
if (lean_obj_tag(v___x_1898_) == 1)
{
lean_object* v_val_1899_; 
v_val_1899_ = lean_ctor_get(v___x_1898_, 0);
lean_inc(v_val_1899_);
lean_dec_ref_known(v___x_1898_, 1);
if (lean_obj_tag(v_val_1899_) == 0)
{
lean_object* v_info_1900_; lean_object* v_sorryDep_x3f_1901_; 
v_info_1900_ = lean_ctor_get(v_val_1899_, 4);
lean_inc_ref(v_info_1900_);
lean_dec_ref_known(v_val_1899_, 5);
v_sorryDep_x3f_1901_ = lean_ctor_get(v_info_1900_, 0);
lean_inc(v_sorryDep_x3f_1901_);
lean_dec_ref(v_info_1900_);
if (lean_obj_tag(v_sorryDep_x3f_1901_) == 1)
{
return v_sorryDep_x3f_1901_;
}
else
{
lean_dec(v_sorryDep_x3f_1901_);
goto v___jp_1894_;
}
}
else
{
lean_dec(v_val_1899_);
goto v___jp_1894_;
}
}
else
{
lean_dec(v___x_1898_);
goto v___jp_1894_;
}
v___jp_1894_:
{
lean_object* v___x_1895_; lean_object* v___x_1896_; 
v___x_1895_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_decodeModIdx(v_m_1892_);
lean_inc(v_declName_1893_);
v___x_1896_ = l_Lean_IR_findRecordedSorryDep_x3f(v_env_1891_, v_declName_1893_, v___x_1895_);
lean_dec(v___x_1895_);
return v___x_1896_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getInterpSorryDepAt___boxed(lean_object* v_env_1902_, lean_object* v_m_1903_, lean_object* v_declName_1904_){
_start:
{
lean_object* v_res_1905_; 
v_res_1905_ = lean_ir_get_sorry_dep_at(v_env_1902_, v_m_1903_, v_declName_1904_);
lean_dec(v_declName_1904_);
lean_dec(v_m_1903_);
lean_dec_ref(v_env_1902_);
return v_res_1905_;
}
}
LEAN_EXPORT uint8_t lean_has_compile_error(lean_object* v_env_1906_, lean_object* v_constName_1907_){
_start:
{
lean_object* v___x_1908_; 
v___x_1908_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1906_, v_constName_1907_);
if (!lean_is_scalar(v___x_1908_))
{
uint8_t v___x_1921_; 
lean_dec_ref_known(v___x_1908_, 1);
v___x_1921_ = 0;
return v___x_1921_;
}
else
{
lean_object* v___x_1909_; lean_object* v_toEnvExtension_1910_; lean_object* v_asyncMode_1911_; lean_object* v___x_1912_; uint8_t v___x_1913_; lean_object* v___x_1914_; lean_object* v___x_1915_; lean_object* v_state_1916_; lean_object* v_snd_1917_; lean_object* v___x_1918_; uint8_t v___x_1919_; 
v___x_1909_ = l_Lean_IR_declMapExt;
v_toEnvExtension_1910_ = lean_ctor_get(v___x_1909_, 0);
v_asyncMode_1911_ = lean_ctor_get(v_toEnvExtension_1910_, 2);
v___x_1912_ = lean_box(0);
v___x_1913_ = 0;
v___x_1914_ = lean_obj_once(&l_Lean_IR_findEnvDecl___closed__2, &l_Lean_IR_findEnvDecl___closed__2_once, _init_l_Lean_IR_findEnvDecl___closed__2);
v___x_1915_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1914_, v_toEnvExtension_1910_, v_env_1906_, v_asyncMode_1911_, v___x_1912_, v___x_1913_);
v_state_1916_ = lean_ctor_get(v___x_1915_, 1);
lean_inc(v_state_1916_);
lean_dec(v___x_1915_);
v_snd_1917_ = lean_ctor_get(v_state_1916_, 1);
lean_inc(v_snd_1917_);
lean_dec(v_state_1916_);
v___x_1918_ = lean_thunk_get_own(v_snd_1917_);
lean_dec(v_snd_1917_);
v___x_1919_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3___redArg(v___x_1918_, v_constName_1907_);
lean_dec(v___x_1918_);
if (v___x_1919_ == 0)
{
uint8_t v___x_1920_; 
v___x_1920_ = 1;
return v___x_1920_;
}
else
{
return v___x_1913_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_hasCompileError___boxed(lean_object* v_env_1922_, lean_object* v_constName_1923_){
_start:
{
uint8_t v_res_1924_; lean_object* v_r_1925_; 
v_res_1924_ = lean_has_compile_error(v_env_1922_, v_constName_1923_);
lean_dec(v_constName_1923_);
lean_dec_ref(v_env_1922_);
v_r_1925_ = lean_box(v_res_1924_);
return v_r_1925_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findDecl___redArg(lean_object* v_n_1926_, lean_object* v_a_1927_){
_start:
{
lean_object* v___x_1929_; lean_object* v_env_1930_; lean_object* v___x_1931_; lean_object* v___x_1932_; 
v___x_1929_ = lean_st_ref_get(v_a_1927_);
v_env_1930_ = lean_ctor_get(v___x_1929_, 0);
lean_inc_ref(v_env_1930_);
lean_dec(v___x_1929_);
v___x_1931_ = l_Lean_IR_findEnvDecl(v_env_1930_, v_n_1926_);
lean_dec_ref(v_env_1930_);
v___x_1932_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1932_, 0, v___x_1931_);
return v___x_1932_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findDecl___redArg___boxed(lean_object* v_n_1933_, lean_object* v_a_1934_, lean_object* v_a_1935_){
_start:
{
lean_object* v_res_1936_; 
v_res_1936_ = l_Lean_IR_findDecl___redArg(v_n_1933_, v_a_1934_);
lean_dec(v_a_1934_);
lean_dec(v_n_1933_);
return v_res_1936_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findDecl(lean_object* v_n_1937_, lean_object* v_a_1938_, lean_object* v_a_1939_){
_start:
{
lean_object* v___x_1941_; 
v___x_1941_ = l_Lean_IR_findDecl___redArg(v_n_1937_, v_a_1939_);
return v___x_1941_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findDecl___boxed(lean_object* v_n_1942_, lean_object* v_a_1943_, lean_object* v_a_1944_, lean_object* v_a_1945_){
_start:
{
lean_object* v_res_1946_; 
v_res_1946_ = l_Lean_IR_findDecl(v_n_1942_, v_a_1943_, v_a_1944_);
lean_dec(v_a_1944_);
lean_dec_ref(v_a_1943_);
lean_dec(v_n_1942_);
return v_res_1946_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_containsDecl___redArg(lean_object* v_n_1947_, lean_object* v_a_1948_){
_start:
{
lean_object* v___x_1950_; lean_object* v_a_1951_; lean_object* v___x_1953_; uint8_t v_isShared_1954_; uint8_t v_isSharedCheck_1965_; 
v___x_1950_ = l_Lean_IR_findDecl___redArg(v_n_1947_, v_a_1948_);
v_a_1951_ = lean_ctor_get(v___x_1950_, 0);
v_isSharedCheck_1965_ = !lean_is_exclusive(v___x_1950_);
if (v_isSharedCheck_1965_ == 0)
{
v___x_1953_ = v___x_1950_;
v_isShared_1954_ = v_isSharedCheck_1965_;
goto v_resetjp_1952_;
}
else
{
lean_inc(v_a_1951_);
lean_dec(v___x_1950_);
v___x_1953_ = lean_box(0);
v_isShared_1954_ = v_isSharedCheck_1965_;
goto v_resetjp_1952_;
}
v_resetjp_1952_:
{
if (!lean_is_scalar(v_a_1951_))
{
uint8_t v___x_1960_; lean_object* v___x_1961_; lean_object* v___x_1963_; 
lean_dec_ref_known(v_a_1951_, 1);
v___x_1960_ = 1;
v___x_1961_ = lean_box(v___x_1960_);
if (v_isShared_1954_ == 0)
{
lean_ctor_set(v___x_1953_, 0, v___x_1961_);
v___x_1963_ = v___x_1953_;
goto v_reusejp_1962_;
}
else
{
lean_object* v_reuseFailAlloc_1964_; 
v_reuseFailAlloc_1964_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1964_, 0, v___x_1961_);
v___x_1963_ = v_reuseFailAlloc_1964_;
goto v_reusejp_1962_;
}
v_reusejp_1962_:
{
return v___x_1963_;
}
}
else
{
uint8_t v___x_1955_; lean_object* v___x_1956_; lean_object* v___x_1958_; 
v___x_1955_ = 0;
v___x_1956_ = lean_box(v___x_1955_);
if (v_isShared_1954_ == 0)
{
lean_ctor_set(v___x_1953_, 0, v___x_1956_);
v___x_1958_ = v___x_1953_;
goto v_reusejp_1957_;
}
else
{
lean_object* v_reuseFailAlloc_1959_; 
v_reuseFailAlloc_1959_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1959_, 0, v___x_1956_);
v___x_1958_ = v_reuseFailAlloc_1959_;
goto v_reusejp_1957_;
}
v_reusejp_1957_:
{
return v___x_1958_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_containsDecl___redArg___boxed(lean_object* v_n_1966_, lean_object* v_a_1967_, lean_object* v_a_1968_){
_start:
{
lean_object* v_res_1969_; 
v_res_1969_ = l_Lean_IR_containsDecl___redArg(v_n_1966_, v_a_1967_);
lean_dec(v_a_1967_);
lean_dec(v_n_1966_);
return v_res_1969_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_containsDecl(lean_object* v_n_1970_, lean_object* v_a_1971_, lean_object* v_a_1972_){
_start:
{
lean_object* v___x_1974_; 
v___x_1974_ = l_Lean_IR_containsDecl___redArg(v_n_1970_, v_a_1972_);
return v___x_1974_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_containsDecl___boxed(lean_object* v_n_1975_, lean_object* v_a_1976_, lean_object* v_a_1977_, lean_object* v_a_1978_){
_start:
{
lean_object* v_res_1979_; 
v_res_1979_ = l_Lean_IR_containsDecl(v_n_1975_, v_a_1976_, v_a_1977_);
lean_dec(v_a_1977_);
lean_dec_ref(v_a_1976_);
lean_dec(v_n_1975_);
return v_res_1979_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_IR_getDecl_spec__0___redArg(lean_object* v_msg_1980_, lean_object* v___y_1981_, lean_object* v___y_1982_){
_start:
{
lean_object* v_ref_1984_; lean_object* v___x_1985_; lean_object* v_a_1986_; lean_object* v___x_1988_; uint8_t v_isShared_1989_; uint8_t v_isSharedCheck_1994_; 
v_ref_1984_ = lean_ctor_get(v___y_1981_, 2);
v___x_1985_ = l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0(v_msg_1980_, v___y_1981_, v___y_1982_);
v_a_1986_ = lean_ctor_get(v___x_1985_, 0);
v_isSharedCheck_1994_ = !lean_is_exclusive(v___x_1985_);
if (v_isSharedCheck_1994_ == 0)
{
v___x_1988_ = v___x_1985_;
v_isShared_1989_ = v_isSharedCheck_1994_;
goto v_resetjp_1987_;
}
else
{
lean_inc(v_a_1986_);
lean_dec(v___x_1985_);
v___x_1988_ = lean_box(0);
v_isShared_1989_ = v_isSharedCheck_1994_;
goto v_resetjp_1987_;
}
v_resetjp_1987_:
{
lean_object* v___x_1990_; lean_object* v___x_1992_; 
lean_inc(v_ref_1984_);
v___x_1990_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1990_, 0, v_ref_1984_);
lean_ctor_set(v___x_1990_, 1, v_a_1986_);
if (v_isShared_1989_ == 0)
{
lean_ctor_set_tag(v___x_1988_, 1);
lean_ctor_set(v___x_1988_, 0, v___x_1990_);
v___x_1992_ = v___x_1988_;
goto v_reusejp_1991_;
}
else
{
lean_object* v_reuseFailAlloc_1993_; 
v_reuseFailAlloc_1993_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1993_, 0, v___x_1990_);
v___x_1992_ = v_reuseFailAlloc_1993_;
goto v_reusejp_1991_;
}
v_reusejp_1991_:
{
return v___x_1992_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_IR_getDecl_spec__0___redArg___boxed(lean_object* v_msg_1995_, lean_object* v___y_1996_, lean_object* v___y_1997_, lean_object* v___y_1998_){
_start:
{
lean_object* v_res_1999_; 
v_res_1999_ = l_Lean_throwError___at___00Lean_IR_getDecl_spec__0___redArg(v_msg_1995_, v___y_1996_, v___y_1997_);
lean_dec(v___y_1997_);
lean_dec_ref(v___y_1996_);
return v_res_1999_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_getDecl(lean_object* v_n_2002_, lean_object* v_a_2003_, lean_object* v_a_2004_){
_start:
{
lean_object* v___x_2006_; lean_object* v_a_2007_; lean_object* v___x_2009_; uint8_t v_isShared_2010_; uint8_t v_isSharedCheck_2024_; 
v___x_2006_ = l_Lean_IR_findDecl___redArg(v_n_2002_, v_a_2004_);
v_a_2007_ = lean_ctor_get(v___x_2006_, 0);
v_isSharedCheck_2024_ = !lean_is_exclusive(v___x_2006_);
if (v_isSharedCheck_2024_ == 0)
{
v___x_2009_ = v___x_2006_;
v_isShared_2010_ = v_isSharedCheck_2024_;
goto v_resetjp_2008_;
}
else
{
lean_inc(v_a_2007_);
lean_dec(v___x_2006_);
v___x_2009_ = lean_box(0);
v_isShared_2010_ = v_isSharedCheck_2024_;
goto v_resetjp_2008_;
}
v_resetjp_2008_:
{
if (lean_obj_tag(v_a_2007_) == 1)
{
lean_object* v_val_2011_; lean_object* v___x_2013_; 
lean_dec(v_n_2002_);
v_val_2011_ = lean_ctor_get(v_a_2007_, 0);
lean_inc(v_val_2011_);
lean_dec_ref_known(v_a_2007_, 1);
if (v_isShared_2010_ == 0)
{
lean_ctor_set(v___x_2009_, 0, v_val_2011_);
v___x_2013_ = v___x_2009_;
goto v_reusejp_2012_;
}
else
{
lean_object* v_reuseFailAlloc_2014_; 
v_reuseFailAlloc_2014_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2014_, 0, v_val_2011_);
v___x_2013_ = v_reuseFailAlloc_2014_;
goto v_reusejp_2012_;
}
v_reusejp_2012_:
{
return v___x_2013_;
}
}
else
{
lean_object* v___x_2015_; uint8_t v___x_2016_; lean_object* v___x_2017_; lean_object* v___x_2018_; lean_object* v___x_2019_; lean_object* v___x_2020_; lean_object* v___x_2021_; lean_object* v___x_2022_; lean_object* v___x_2023_; 
lean_del_object(v___x_2009_);
lean_dec(v_a_2007_);
v___x_2015_ = ((lean_object*)(l_Lean_IR_getDecl___closed__0));
v___x_2016_ = 1;
v___x_2017_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_n_2002_, v___x_2016_);
v___x_2018_ = lean_string_append(v___x_2015_, v___x_2017_);
lean_dec_ref(v___x_2017_);
v___x_2019_ = ((lean_object*)(l_Lean_IR_getDecl___closed__1));
v___x_2020_ = lean_string_append(v___x_2018_, v___x_2019_);
v___x_2021_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2021_, 0, v___x_2020_);
v___x_2022_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2022_, 0, v___x_2021_);
v___x_2023_ = l_Lean_throwError___at___00Lean_IR_getDecl_spec__0___redArg(v___x_2022_, v_a_2003_, v_a_2004_);
return v___x_2023_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_getDecl___boxed(lean_object* v_n_2025_, lean_object* v_a_2026_, lean_object* v_a_2027_, lean_object* v_a_2028_){
_start:
{
lean_object* v_res_2029_; 
v_res_2029_ = l_Lean_IR_getDecl(v_n_2025_, v_a_2026_, v_a_2027_);
lean_dec(v_a_2027_);
lean_dec_ref(v_a_2026_);
return v_res_2029_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_IR_getDecl_spec__0(lean_object* v_00_u03b1_2030_, lean_object* v_msg_2031_, lean_object* v___y_2032_, lean_object* v___y_2033_){
_start:
{
lean_object* v___x_2035_; 
v___x_2035_ = l_Lean_throwError___at___00Lean_IR_getDecl_spec__0___redArg(v_msg_2031_, v___y_2032_, v___y_2033_);
return v___x_2035_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_IR_getDecl_spec__0___boxed(lean_object* v_00_u03b1_2036_, lean_object* v_msg_2037_, lean_object* v___y_2038_, lean_object* v___y_2039_, lean_object* v___y_2040_){
_start:
{
lean_object* v_res_2041_; 
v_res_2041_ = l_Lean_throwError___at___00Lean_IR_getDecl_spec__0(v_00_u03b1_2036_, v_msg_2037_, v___y_2038_, v___y_2039_);
lean_dec(v___y_2039_);
lean_dec_ref(v___y_2038_);
return v_res_2041_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findLocalDecl___redArg(lean_object* v_n_2042_, lean_object* v_a_2043_){
_start:
{
lean_object* v___x_2045_; lean_object* v_env_2046_; lean_object* v___x_2047_; lean_object* v_toEnvExtension_2048_; lean_object* v_asyncMode_2049_; lean_object* v___x_2050_; uint8_t v___x_2051_; lean_object* v___x_2052_; lean_object* v___x_2053_; lean_object* v_state_2054_; lean_object* v_snd_2055_; lean_object* v___x_2056_; lean_object* v___x_2057_; lean_object* v___x_2058_; 
v___x_2045_ = lean_st_ref_get(v_a_2043_);
v_env_2046_ = lean_ctor_get(v___x_2045_, 0);
lean_inc_ref(v_env_2046_);
lean_dec(v___x_2045_);
v___x_2047_ = l_Lean_IR_declMapExt;
v_toEnvExtension_2048_ = lean_ctor_get(v___x_2047_, 0);
v_asyncMode_2049_ = lean_ctor_get(v_toEnvExtension_2048_, 2);
v___x_2050_ = lean_box(0);
v___x_2051_ = 0;
v___x_2052_ = lean_obj_once(&l_Lean_IR_findEnvDecl___closed__2, &l_Lean_IR_findEnvDecl___closed__2_once, _init_l_Lean_IR_findEnvDecl___closed__2);
v___x_2053_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_2052_, v_toEnvExtension_2048_, v_env_2046_, v_asyncMode_2049_, v___x_2050_, v___x_2051_);
lean_dec_ref(v_env_2046_);
v_state_2054_ = lean_ctor_get(v___x_2053_, 1);
lean_inc(v_state_2054_);
lean_dec(v___x_2053_);
v_snd_2055_ = lean_ctor_get(v_state_2054_, 1);
lean_inc(v_snd_2055_);
lean_dec(v_state_2054_);
v___x_2056_ = lean_thunk_get_own(v_snd_2055_);
lean_dec(v_snd_2055_);
v___x_2057_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0___redArg(v___x_2056_, v_n_2042_);
lean_dec(v___x_2056_);
v___x_2058_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2058_, 0, v___x_2057_);
return v___x_2058_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findLocalDecl___redArg___boxed(lean_object* v_n_2059_, lean_object* v_a_2060_, lean_object* v_a_2061_){
_start:
{
lean_object* v_res_2062_; 
v_res_2062_ = l_Lean_IR_findLocalDecl___redArg(v_n_2059_, v_a_2060_);
lean_dec(v_a_2060_);
lean_dec(v_n_2059_);
return v_res_2062_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findLocalDecl(lean_object* v_n_2063_, lean_object* v_a_2064_, lean_object* v_a_2065_){
_start:
{
lean_object* v___x_2067_; 
v___x_2067_ = l_Lean_IR_findLocalDecl___redArg(v_n_2063_, v_a_2065_);
return v___x_2067_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findLocalDecl___boxed(lean_object* v_n_2068_, lean_object* v_a_2069_, lean_object* v_a_2070_, lean_object* v_a_2071_){
_start:
{
lean_object* v_res_2072_; 
v_res_2072_ = l_Lean_IR_findLocalDecl(v_n_2068_, v_a_2069_, v_a_2070_);
lean_dec(v_a_2070_);
lean_dec_ref(v_a_2069_);
lean_dec(v_n_2068_);
return v_res_2072_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_getDecls(lean_object* v_env_2073_){
_start:
{
lean_object* v___x_2074_; lean_object* v_toEnvExtension_2075_; lean_object* v_asyncMode_2076_; lean_object* v___x_2077_; lean_object* v___x_2078_; 
v___x_2074_ = l_Lean_IR_declMapExt;
v_toEnvExtension_2075_ = lean_ctor_get(v___x_2074_, 0);
v_asyncMode_2076_ = lean_ctor_get(v_toEnvExtension_2075_, 2);
v___x_2077_ = lean_obj_once(&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0, &l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0_once, _init_l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0);
v___x_2078_ = l_Lean_SimplePersistentEnvExtension_getEntries___redArg(v___x_2077_, v___x_2074_, v_env_2073_, v_asyncMode_2076_);
return v___x_2078_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_getDecls___boxed(lean_object* v_env_2079_){
_start:
{
lean_object* v_res_2080_; 
v_res_2080_ = l_Lean_IR_getDecls(v_env_2079_);
lean_dec_ref(v_env_2079_);
return v_res_2080_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_addDecl___redArg___lam__0(lean_object* v_addEntryFn_2081_, lean_object* v___x_2082_, lean_object* v_s_2083_){
_start:
{
lean_object* v_importedEntries_2084_; lean_object* v_state_2085_; lean_object* v___x_2087_; uint8_t v_isShared_2088_; uint8_t v_isSharedCheck_2093_; 
v_importedEntries_2084_ = lean_ctor_get(v_s_2083_, 0);
v_state_2085_ = lean_ctor_get(v_s_2083_, 1);
v_isSharedCheck_2093_ = !lean_is_exclusive(v_s_2083_);
if (v_isSharedCheck_2093_ == 0)
{
v___x_2087_ = v_s_2083_;
v_isShared_2088_ = v_isSharedCheck_2093_;
goto v_resetjp_2086_;
}
else
{
lean_inc(v_state_2085_);
lean_inc(v_importedEntries_2084_);
lean_dec(v_s_2083_);
v___x_2087_ = lean_box(0);
v_isShared_2088_ = v_isSharedCheck_2093_;
goto v_resetjp_2086_;
}
v_resetjp_2086_:
{
lean_object* v_state_2089_; lean_object* v___x_2091_; 
v_state_2089_ = lean_apply_2(v_addEntryFn_2081_, v_state_2085_, v___x_2082_);
if (v_isShared_2088_ == 0)
{
lean_ctor_set(v___x_2087_, 1, v_state_2089_);
v___x_2091_ = v___x_2087_;
goto v_reusejp_2090_;
}
else
{
lean_object* v_reuseFailAlloc_2092_; 
v_reuseFailAlloc_2092_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2092_, 0, v_importedEntries_2084_);
lean_ctor_set(v_reuseFailAlloc_2092_, 1, v_state_2089_);
v___x_2091_ = v_reuseFailAlloc_2092_;
goto v_reusejp_2090_;
}
v_reusejp_2090_:
{
return v___x_2091_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_addDecl___redArg___lam__1(lean_object* v_addEntryFn_2094_, lean_object* v_decl_2095_, lean_object* v_s_2096_){
_start:
{
lean_object* v_importedEntries_2097_; lean_object* v_state_2098_; lean_object* v___x_2100_; uint8_t v_isShared_2101_; uint8_t v_isSharedCheck_2106_; 
v_importedEntries_2097_ = lean_ctor_get(v_s_2096_, 0);
v_state_2098_ = lean_ctor_get(v_s_2096_, 1);
v_isSharedCheck_2106_ = !lean_is_exclusive(v_s_2096_);
if (v_isSharedCheck_2106_ == 0)
{
v___x_2100_ = v_s_2096_;
v_isShared_2101_ = v_isSharedCheck_2106_;
goto v_resetjp_2099_;
}
else
{
lean_inc(v_state_2098_);
lean_inc(v_importedEntries_2097_);
lean_dec(v_s_2096_);
v___x_2100_ = lean_box(0);
v_isShared_2101_ = v_isSharedCheck_2106_;
goto v_resetjp_2099_;
}
v_resetjp_2099_:
{
lean_object* v_state_2102_; lean_object* v___x_2104_; 
v_state_2102_ = lean_apply_2(v_addEntryFn_2094_, v_state_2098_, v_decl_2095_);
if (v_isShared_2101_ == 0)
{
lean_ctor_set(v___x_2100_, 1, v_state_2102_);
v___x_2104_ = v___x_2100_;
goto v_reusejp_2103_;
}
else
{
lean_object* v_reuseFailAlloc_2105_; 
v_reuseFailAlloc_2105_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2105_, 0, v_importedEntries_2097_);
lean_ctor_set(v_reuseFailAlloc_2105_, 1, v_state_2102_);
v___x_2104_ = v_reuseFailAlloc_2105_;
goto v_reusejp_2103_;
}
v_reusejp_2103_:
{
return v___x_2104_;
}
}
}
}
static lean_object* _init_l_Lean_IR_addDecl___redArg___closed__0(void){
_start:
{
lean_object* v___x_2107_; lean_object* v___x_2108_; 
v___x_2107_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__0);
v___x_2108_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2108_, 0, v___x_2107_);
return v___x_2108_;
}
}
static lean_object* _init_l_Lean_IR_addDecl___redArg___closed__1(void){
_start:
{
lean_object* v___x_2109_; lean_object* v___x_2110_; 
v___x_2109_ = lean_obj_once(&l_Lean_IR_addDecl___redArg___closed__0, &l_Lean_IR_addDecl___redArg___closed__0_once, _init_l_Lean_IR_addDecl___redArg___closed__0);
v___x_2110_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2110_, 0, v___x_2109_);
lean_ctor_set(v___x_2110_, 1, v___x_2109_);
return v___x_2110_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_addDecl___redArg(lean_object* v_decl_2111_, lean_object* v_a_2112_){
_start:
{
lean_object* v___y_2115_; lean_object* v___y_2116_; lean_object* v_nextMacroScope_2117_; lean_object* v_ngen_2118_; lean_object* v_auxDeclNGen_2119_; lean_object* v_traceState_2120_; lean_object* v_recordedDeps_2121_; lean_object* v_messages_2122_; lean_object* v_infoState_2123_; lean_object* v_snapshotTasks_2124_; lean_object* v___y_2125_; lean_object* v___x_2132_; lean_object* v_env_2133_; lean_object* v_nextMacroScope_2134_; lean_object* v_ngen_2135_; lean_object* v_auxDeclNGen_2136_; lean_object* v_traceState_2137_; lean_object* v_recordedDeps_2138_; lean_object* v_messages_2139_; lean_object* v_infoState_2140_; lean_object* v_snapshotTasks_2141_; lean_object* v___x_2143_; uint8_t v_isShared_2144_; uint8_t v_isSharedCheck_2190_; 
v___x_2132_ = lean_st_ref_take(v_a_2112_);
v_env_2133_ = lean_ctor_get(v___x_2132_, 0);
v_nextMacroScope_2134_ = lean_ctor_get(v___x_2132_, 1);
v_ngen_2135_ = lean_ctor_get(v___x_2132_, 2);
v_auxDeclNGen_2136_ = lean_ctor_get(v___x_2132_, 3);
v_traceState_2137_ = lean_ctor_get(v___x_2132_, 4);
v_recordedDeps_2138_ = lean_ctor_get(v___x_2132_, 6);
v_messages_2139_ = lean_ctor_get(v___x_2132_, 7);
v_infoState_2140_ = lean_ctor_get(v___x_2132_, 8);
v_snapshotTasks_2141_ = lean_ctor_get(v___x_2132_, 9);
v_isSharedCheck_2190_ = !lean_is_exclusive(v___x_2132_);
if (v_isSharedCheck_2190_ == 0)
{
lean_object* v_unused_2191_; 
v_unused_2191_ = lean_ctor_get(v___x_2132_, 5);
lean_dec(v_unused_2191_);
v___x_2143_ = v___x_2132_;
v_isShared_2144_ = v_isSharedCheck_2190_;
goto v_resetjp_2142_;
}
else
{
lean_inc(v_snapshotTasks_2141_);
lean_inc(v_infoState_2140_);
lean_inc(v_messages_2139_);
lean_inc(v_recordedDeps_2138_);
lean_inc(v_traceState_2137_);
lean_inc(v_auxDeclNGen_2136_);
lean_inc(v_ngen_2135_);
lean_inc(v_nextMacroScope_2134_);
lean_inc(v_env_2133_);
lean_dec(v___x_2132_);
v___x_2143_ = lean_box(0);
v_isShared_2144_ = v_isSharedCheck_2190_;
goto v_resetjp_2142_;
}
v___jp_2114_:
{
lean_object* v___x_2126_; lean_object* v___x_2127_; lean_object* v___x_2128_; 
lean_inc_ref(v___y_2116_);
v___x_2126_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_2126_, 0, v___y_2125_);
lean_ctor_set(v___x_2126_, 1, v_nextMacroScope_2117_);
lean_ctor_set(v___x_2126_, 2, v_ngen_2118_);
lean_ctor_set(v___x_2126_, 3, v_auxDeclNGen_2119_);
lean_ctor_set(v___x_2126_, 4, v_traceState_2120_);
lean_ctor_set(v___x_2126_, 5, v___y_2116_);
lean_ctor_set(v___x_2126_, 6, v_recordedDeps_2121_);
lean_ctor_set(v___x_2126_, 7, v_messages_2122_);
lean_ctor_set(v___x_2126_, 8, v_infoState_2123_);
lean_ctor_set(v___x_2126_, 9, v_snapshotTasks_2124_);
v___x_2127_ = lean_st_ref_put(v_a_2112_, v___x_2126_);
v___x_2128_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2128_, 0, v___y_2115_);
return v___x_2128_;
}
v___jp_2129_:
{
lean_object* v___x_2130_; lean_object* v___x_2131_; 
v___x_2130_ = lean_box(0);
v___x_2131_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2131_, 0, v___x_2130_);
return v___x_2131_;
}
v_resetjp_2142_:
{
lean_object* v___y_2146_; lean_object* v___x_2179_; lean_object* v_toEnvExtension_2180_; lean_object* v_addEntryFn_2181_; lean_object* v_asyncMode_2182_; uint8_t v_logWrites_2183_; lean_object* v___f_2184_; lean_object* v___x_2185_; uint8_t v___x_2186_; 
v___x_2179_ = l_Lean_IR_declMapExt;
v_toEnvExtension_2180_ = lean_ctor_get(v___x_2179_, 0);
v_addEntryFn_2181_ = lean_ctor_get(v___x_2179_, 3);
v_asyncMode_2182_ = lean_ctor_get(v_toEnvExtension_2180_, 2);
v_logWrites_2183_ = lean_ctor_get_uint8(v_toEnvExtension_2180_, sizeof(void*)*6);
lean_inc_ref(v_decl_2111_);
lean_inc(v_addEntryFn_2181_);
v___f_2184_ = lean_alloc_closure((void*)(l_Lean_IR_addDecl___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2184_, 0, v_addEntryFn_2181_);
lean_closure_set(v___f_2184_, 1, v_decl_2111_);
v___x_2185_ = lean_box(0);
v___x_2186_ = 1;
if (v_logWrites_2183_ == 0)
{
lean_object* v___x_2187_; 
lean_inc_ref(v_toEnvExtension_2180_);
v___x_2187_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2180_, v_env_2133_, v___f_2184_, v_asyncMode_2182_, v___x_2185_, v___x_2186_);
v___y_2146_ = v___x_2187_;
goto v___jp_2145_;
}
else
{
lean_object* v___x_2188_; lean_object* v___x_2189_; 
lean_inc_ref_n(v_toEnvExtension_2180_, 2);
v___x_2188_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_2180_, v_env_2133_);
lean_dec_ref(v_env_2133_);
v___x_2189_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2180_, v___x_2188_, v___f_2184_, v_asyncMode_2182_, v___x_2185_, v___x_2186_);
v___y_2146_ = v___x_2189_;
goto v___jp_2145_;
}
v___jp_2145_:
{
lean_object* v___x_2147_; lean_object* v___x_2149_; 
v___x_2147_ = lean_obj_once(&l_Lean_IR_addDecl___redArg___closed__1, &l_Lean_IR_addDecl___redArg___closed__1_once, _init_l_Lean_IR_addDecl___redArg___closed__1);
if (v_isShared_2144_ == 0)
{
lean_ctor_set(v___x_2143_, 5, v___x_2147_);
lean_ctor_set(v___x_2143_, 0, v___y_2146_);
v___x_2149_ = v___x_2143_;
goto v_reusejp_2148_;
}
else
{
lean_object* v_reuseFailAlloc_2178_; 
v_reuseFailAlloc_2178_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2178_, 0, v___y_2146_);
lean_ctor_set(v_reuseFailAlloc_2178_, 1, v_nextMacroScope_2134_);
lean_ctor_set(v_reuseFailAlloc_2178_, 2, v_ngen_2135_);
lean_ctor_set(v_reuseFailAlloc_2178_, 3, v_auxDeclNGen_2136_);
lean_ctor_set(v_reuseFailAlloc_2178_, 4, v_traceState_2137_);
lean_ctor_set(v_reuseFailAlloc_2178_, 5, v___x_2147_);
lean_ctor_set(v_reuseFailAlloc_2178_, 6, v_recordedDeps_2138_);
lean_ctor_set(v_reuseFailAlloc_2178_, 7, v_messages_2139_);
lean_ctor_set(v_reuseFailAlloc_2178_, 8, v_infoState_2140_);
lean_ctor_set(v_reuseFailAlloc_2178_, 9, v_snapshotTasks_2141_);
v___x_2149_ = v_reuseFailAlloc_2178_;
goto v_reusejp_2148_;
}
v_reusejp_2148_:
{
lean_object* v___x_2150_; 
v___x_2150_ = lean_st_ref_put(v_a_2112_, v___x_2149_);
if (lean_ptr_tag(v_decl_2111_) == 0)
{
lean_object* v_info_2151_; lean_object* v_sorryDep_x3f_2152_; 
v_info_2151_ = lean_ctor_get(v_decl_2111_, 4);
v_sorryDep_x3f_2152_ = lean_ctor_get(v_info_2151_, 0);
lean_inc(v_sorryDep_x3f_2152_);
if (lean_obj_tag(v_sorryDep_x3f_2152_) == 1)
{
lean_object* v_f_2153_; lean_object* v_val_2154_; lean_object* v___x_2155_; lean_object* v_env_2156_; lean_object* v_nextMacroScope_2157_; lean_object* v_ngen_2158_; lean_object* v_auxDeclNGen_2159_; lean_object* v_traceState_2160_; lean_object* v_recordedDeps_2161_; lean_object* v_messages_2162_; lean_object* v_infoState_2163_; lean_object* v_snapshotTasks_2164_; lean_object* v___x_2165_; lean_object* v_toEnvExtension_2166_; lean_object* v_addEntryFn_2167_; lean_object* v_asyncMode_2168_; uint8_t v_logWrites_2169_; lean_object* v___x_2170_; lean_object* v___x_2171_; lean_object* v___f_2172_; lean_object* v___x_2173_; uint8_t v___x_2174_; 
v_f_2153_ = lean_ctor_get(v_decl_2111_, 0);
lean_inc(v_f_2153_);
lean_dec_ref_known(v_decl_2111_, 5);
v_val_2154_ = lean_ctor_get(v_sorryDep_x3f_2152_, 0);
lean_inc(v_val_2154_);
lean_dec_ref_known(v_sorryDep_x3f_2152_, 1);
v___x_2155_ = lean_st_ref_take(v_a_2112_);
v_env_2156_ = lean_ctor_get(v___x_2155_, 0);
lean_inc_ref(v_env_2156_);
v_nextMacroScope_2157_ = lean_ctor_get(v___x_2155_, 1);
lean_inc(v_nextMacroScope_2157_);
v_ngen_2158_ = lean_ctor_get(v___x_2155_, 2);
lean_inc_ref(v_ngen_2158_);
v_auxDeclNGen_2159_ = lean_ctor_get(v___x_2155_, 3);
lean_inc_ref(v_auxDeclNGen_2159_);
v_traceState_2160_ = lean_ctor_get(v___x_2155_, 4);
lean_inc_ref(v_traceState_2160_);
v_recordedDeps_2161_ = lean_ctor_get(v___x_2155_, 6);
lean_inc_ref(v_recordedDeps_2161_);
v_messages_2162_ = lean_ctor_get(v___x_2155_, 7);
lean_inc_ref(v_messages_2162_);
v_infoState_2163_ = lean_ctor_get(v___x_2155_, 8);
lean_inc_ref(v_infoState_2163_);
v_snapshotTasks_2164_ = lean_ctor_get(v___x_2155_, 9);
lean_inc_ref(v_snapshotTasks_2164_);
lean_dec(v___x_2155_);
v___x_2165_ = l_Lean_IR_sorryDepExt;
v_toEnvExtension_2166_ = lean_ctor_get(v___x_2165_, 0);
v_addEntryFn_2167_ = lean_ctor_get(v___x_2165_, 3);
v_asyncMode_2168_ = lean_ctor_get(v_toEnvExtension_2166_, 2);
v_logWrites_2169_ = lean_ctor_get_uint8(v_toEnvExtension_2166_, sizeof(void*)*6);
v___x_2170_ = lean_box(0);
v___x_2171_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2171_, 0, v_f_2153_);
lean_ctor_set(v___x_2171_, 1, v_val_2154_);
lean_inc(v_addEntryFn_2167_);
v___f_2172_ = lean_alloc_closure((void*)(l_Lean_IR_addDecl___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2172_, 0, v_addEntryFn_2167_);
lean_closure_set(v___f_2172_, 1, v___x_2171_);
v___x_2173_ = lean_box(0);
v___x_2174_ = 1;
if (v_logWrites_2169_ == 0)
{
lean_object* v___x_2175_; 
lean_inc_ref(v_toEnvExtension_2166_);
v___x_2175_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2166_, v_env_2156_, v___f_2172_, v_asyncMode_2168_, v___x_2173_, v___x_2174_);
v___y_2115_ = v___x_2170_;
v___y_2116_ = v___x_2147_;
v_nextMacroScope_2117_ = v_nextMacroScope_2157_;
v_ngen_2118_ = v_ngen_2158_;
v_auxDeclNGen_2119_ = v_auxDeclNGen_2159_;
v_traceState_2120_ = v_traceState_2160_;
v_recordedDeps_2121_ = v_recordedDeps_2161_;
v_messages_2122_ = v_messages_2162_;
v_infoState_2123_ = v_infoState_2163_;
v_snapshotTasks_2124_ = v_snapshotTasks_2164_;
v___y_2125_ = v___x_2175_;
goto v___jp_2114_;
}
else
{
lean_object* v___x_2176_; lean_object* v___x_2177_; 
lean_inc_ref_n(v_toEnvExtension_2166_, 2);
v___x_2176_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_2166_, v_env_2156_);
lean_dec_ref(v_env_2156_);
v___x_2177_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2166_, v___x_2176_, v___f_2172_, v_asyncMode_2168_, v___x_2173_, v___x_2174_);
v___y_2115_ = v___x_2170_;
v___y_2116_ = v___x_2147_;
v_nextMacroScope_2117_ = v_nextMacroScope_2157_;
v_ngen_2118_ = v_ngen_2158_;
v_auxDeclNGen_2119_ = v_auxDeclNGen_2159_;
v_traceState_2120_ = v_traceState_2160_;
v_recordedDeps_2121_ = v_recordedDeps_2161_;
v_messages_2122_ = v_messages_2162_;
v_infoState_2123_ = v_infoState_2163_;
v_snapshotTasks_2124_ = v_snapshotTasks_2164_;
v___y_2125_ = v___x_2177_;
goto v___jp_2114_;
}
}
else
{
lean_dec(v_sorryDep_x3f_2152_);
lean_dec_ref_known(v_decl_2111_, 5);
goto v___jp_2129_;
}
}
else
{
lean_dec_ref(v_decl_2111_);
goto v___jp_2129_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_addDecl___redArg___boxed(lean_object* v_decl_2192_, lean_object* v_a_2193_, lean_object* v_a_2194_){
_start:
{
lean_object* v_res_2195_; 
v_res_2195_ = l_Lean_IR_addDecl___redArg(v_decl_2192_, v_a_2193_);
lean_dec(v_a_2193_);
return v_res_2195_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_addDecl(lean_object* v_decl_2196_, lean_object* v_a_2197_, lean_object* v_a_2198_){
_start:
{
lean_object* v___x_2200_; 
v___x_2200_ = l_Lean_IR_addDecl___redArg(v_decl_2196_, v_a_2198_);
return v___x_2200_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_addDecl___boxed(lean_object* v_decl_2201_, lean_object* v_a_2202_, lean_object* v_a_2203_, lean_object* v_a_2204_){
_start:
{
lean_object* v_res_2205_; 
v_res_2205_ = l_Lean_IR_addDecl(v_decl_2201_, v_a_2202_, v_a_2203_);
lean_dec(v_a_2203_);
lean_dec_ref(v_a_2202_);
return v_res_2205_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_addDecls_spec__0___redArg(lean_object* v_as_2206_, size_t v_i_2207_, size_t v_stop_2208_, lean_object* v_b_2209_, lean_object* v___y_2210_){
_start:
{
uint8_t v___x_2212_; 
v___x_2212_ = lean_usize_dec_eq(v_i_2207_, v_stop_2208_);
if (v___x_2212_ == 0)
{
lean_object* v___x_2213_; lean_object* v___x_2214_; 
v___x_2213_ = lean_array_uget_borrowed(v_as_2206_, v_i_2207_);
lean_inc(v___x_2213_);
v___x_2214_ = l_Lean_IR_addDecl___redArg(v___x_2213_, v___y_2210_);
if (lean_ptr_tag(v___x_2214_) == 0)
{
lean_object* v_a_2215_; size_t v___x_2216_; size_t v___x_2217_; 
v_a_2215_ = lean_ctor_get(v___x_2214_, 0);
lean_inc(v_a_2215_);
lean_dec_ref_known(v___x_2214_, 1);
v___x_2216_ = ((size_t)1ULL);
v___x_2217_ = lean_usize_add(v_i_2207_, v___x_2216_);
v_i_2207_ = v___x_2217_;
v_b_2209_ = v_a_2215_;
goto _start;
}
else
{
return v___x_2214_;
}
}
else
{
lean_object* v___x_2219_; 
v___x_2219_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2219_, 0, v_b_2209_);
return v___x_2219_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_addDecls_spec__0___redArg___boxed(lean_object* v_as_2220_, lean_object* v_i_2221_, lean_object* v_stop_2222_, lean_object* v_b_2223_, lean_object* v___y_2224_, lean_object* v___y_2225_){
_start:
{
size_t v_i_boxed_2226_; size_t v_stop_boxed_2227_; lean_object* v_res_2228_; 
v_i_boxed_2226_ = lean_unbox_usize(v_i_2221_);
lean_dec(v_i_2221_);
v_stop_boxed_2227_ = lean_unbox_usize(v_stop_2222_);
lean_dec(v_stop_2222_);
v_res_2228_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_addDecls_spec__0___redArg(v_as_2220_, v_i_boxed_2226_, v_stop_boxed_2227_, v_b_2223_, v___y_2224_);
lean_dec(v___y_2224_);
lean_dec_ref(v_as_2220_);
return v_res_2228_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_addDecls(lean_object* v_decls_2229_, lean_object* v_a_2230_, lean_object* v_a_2231_){
_start:
{
lean_object* v___x_2233_; lean_object* v___x_2234_; lean_object* v___x_2235_; uint8_t v___x_2236_; 
v___x_2233_ = lean_unsigned_to_nat(0u);
v___x_2234_ = lean_array_get_size(v_decls_2229_);
v___x_2235_ = lean_box(0);
v___x_2236_ = lean_nat_dec_lt(v___x_2233_, v___x_2234_);
if (v___x_2236_ == 0)
{
lean_object* v___x_2237_; 
v___x_2237_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2237_, 0, v___x_2235_);
return v___x_2237_;
}
else
{
size_t v___x_2238_; size_t v___x_2239_; lean_object* v___x_2240_; 
v___x_2238_ = ((size_t)0ULL);
v___x_2239_ = lean_usize_of_nat(v___x_2234_);
v___x_2240_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_addDecls_spec__0___redArg(v_decls_2229_, v___x_2238_, v___x_2239_, v___x_2235_, v_a_2231_);
return v___x_2240_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_addDecls___boxed(lean_object* v_decls_2241_, lean_object* v_a_2242_, lean_object* v_a_2243_, lean_object* v_a_2244_){
_start:
{
lean_object* v_res_2245_; 
v_res_2245_ = l_Lean_IR_addDecls(v_decls_2241_, v_a_2242_, v_a_2243_);
lean_dec(v_a_2243_);
lean_dec_ref(v_a_2242_);
lean_dec_ref(v_decls_2241_);
return v_res_2245_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_addDecls_spec__0(lean_object* v_as_2246_, size_t v_i_2247_, size_t v_stop_2248_, lean_object* v_b_2249_, lean_object* v___y_2250_, lean_object* v___y_2251_){
_start:
{
lean_object* v___x_2253_; 
v___x_2253_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_addDecls_spec__0___redArg(v_as_2246_, v_i_2247_, v_stop_2248_, v_b_2249_, v___y_2251_);
return v___x_2253_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_addDecls_spec__0___boxed(lean_object* v_as_2254_, lean_object* v_i_2255_, lean_object* v_stop_2256_, lean_object* v_b_2257_, lean_object* v___y_2258_, lean_object* v___y_2259_, lean_object* v___y_2260_){
_start:
{
size_t v_i_boxed_2261_; size_t v_stop_boxed_2262_; lean_object* v_res_2263_; 
v_i_boxed_2261_ = lean_unbox_usize(v_i_2255_);
lean_dec(v_i_2255_);
v_stop_boxed_2262_ = lean_unbox_usize(v_stop_2256_);
lean_dec(v_stop_2256_);
v_res_2263_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_addDecls_spec__0(v_as_2254_, v_i_boxed_2261_, v_stop_boxed_2262_, v_b_2257_, v___y_2258_, v___y_2259_);
lean_dec(v___y_2259_);
lean_dec_ref(v___y_2258_);
lean_dec_ref(v_as_2254_);
return v_res_2263_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_IR_findEnvDecl_x27_spec__0(lean_object* v_n_2267_, lean_object* v_as_2268_, size_t v_sz_2269_, size_t v_i_2270_, lean_object* v_b_2271_){
_start:
{
uint8_t v___x_2272_; 
v___x_2272_ = lean_usize_dec_lt(v_i_2270_, v_sz_2269_);
if (v___x_2272_ == 0)
{
lean_inc_ref(v_b_2271_);
return v_b_2271_;
}
else
{
lean_object* v___x_2273_; lean_object* v___x_2274_; lean_object* v_a_2275_; uint8_t v___y_2277_; lean_object* v_f_2284_; uint8_t v___x_2285_; 
v___x_2273_ = lean_box(0);
v___x_2274_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_IR_findEnvDecl_x27_spec__0___closed__0));
v_a_2275_ = lean_array_uget_borrowed(v_as_2268_, v_i_2270_);
v_f_2284_ = lean_ctor_get(v_a_2275_, 0);
v___x_2285_ = lean_name_eq(v_f_2284_, v_n_2267_);
v___y_2277_ = v___x_2285_;
goto v___jp_2276_;
v___jp_2276_:
{
if (v___y_2277_ == 0)
{
size_t v___x_2278_; size_t v___x_2279_; 
v___x_2278_ = ((size_t)1ULL);
v___x_2279_ = lean_usize_add(v_i_2270_, v___x_2278_);
v_i_2270_ = v___x_2279_;
v_b_2271_ = v___x_2274_;
goto _start;
}
else
{
lean_object* v___x_2281_; lean_object* v___x_2282_; lean_object* v___x_2283_; 
lean_inc(v_a_2275_);
v___x_2281_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2281_, 0, v_a_2275_);
v___x_2282_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2282_, 0, v___x_2281_);
v___x_2283_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2283_, 0, v___x_2282_);
lean_ctor_set(v___x_2283_, 1, v___x_2273_);
return v___x_2283_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_IR_findEnvDecl_x27_spec__0___boxed(lean_object* v_n_2286_, lean_object* v_as_2287_, lean_object* v_sz_2288_, lean_object* v_i_2289_, lean_object* v_b_2290_){
_start:
{
size_t v_sz_boxed_2291_; size_t v_i_boxed_2292_; lean_object* v_res_2293_; 
v_sz_boxed_2291_ = lean_unbox_usize(v_sz_2288_);
lean_dec(v_sz_2288_);
v_i_boxed_2292_ = lean_unbox_usize(v_i_2289_);
lean_dec(v_i_2289_);
v_res_2293_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_IR_findEnvDecl_x27_spec__0(v_n_2286_, v_as_2287_, v_sz_boxed_2291_, v_i_boxed_2292_, v_b_2290_);
lean_dec_ref(v_b_2290_);
lean_dec_ref(v_as_2287_);
lean_dec(v_n_2286_);
return v_res_2293_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findEnvDecl_x27(lean_object* v_env_2294_, lean_object* v_n_2295_, lean_object* v_decls_2296_){
_start:
{
lean_object* v___x_2297_; size_t v_sz_2298_; size_t v___x_2299_; lean_object* v___x_2300_; lean_object* v_fst_2301_; 
v___x_2297_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_IR_findEnvDecl_x27_spec__0___closed__0));
v_sz_2298_ = lean_array_size(v_decls_2296_);
v___x_2299_ = ((size_t)0ULL);
v___x_2300_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_IR_findEnvDecl_x27_spec__0(v_n_2295_, v_decls_2296_, v_sz_2298_, v___x_2299_, v___x_2297_);
v_fst_2301_ = lean_ctor_get(v___x_2300_, 0);
lean_inc(v_fst_2301_);
lean_dec_ref(v___x_2300_);
if (!lean_is_scalar(v_fst_2301_))
{
lean_object* v_val_2303_; 
v_val_2303_ = lean_ctor_get(v_fst_2301_, 0);
lean_inc(v_val_2303_);
lean_dec_ref_known(v_fst_2301_, 1);
if (!lean_is_scalar(v_val_2303_))
{
return v_val_2303_;
}
else
{
lean_object* v___x_2304_; 
v___x_2304_ = l_Lean_IR_findEnvDecl(v_env_2294_, v_n_2295_);
return v___x_2304_;
}
}
else
{
lean_object* v___x_2302_; 
v___x_2302_ = l_Lean_IR_findEnvDecl(v_env_2294_, v_n_2295_);
return v___x_2302_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findEnvDecl_x27___boxed(lean_object* v_env_2305_, lean_object* v_n_2306_, lean_object* v_decls_2307_){
_start:
{
lean_object* v_res_2308_; 
v_res_2308_ = l_Lean_IR_findEnvDecl_x27(v_env_2305_, v_n_2306_, v_decls_2307_);
lean_dec_ref(v_decls_2307_);
lean_dec(v_n_2306_);
lean_dec_ref(v_env_2305_);
return v_res_2308_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findDecl_x27___redArg(lean_object* v_n_2309_, lean_object* v_decls_2310_, lean_object* v_a_2311_){
_start:
{
lean_object* v___x_2313_; lean_object* v_env_2314_; lean_object* v___x_2315_; lean_object* v___x_2316_; 
v___x_2313_ = lean_st_ref_get(v_a_2311_);
v_env_2314_ = lean_ctor_get(v___x_2313_, 0);
lean_inc_ref(v_env_2314_);
lean_dec(v___x_2313_);
v___x_2315_ = l_Lean_IR_findEnvDecl_x27(v_env_2314_, v_n_2309_, v_decls_2310_);
lean_dec_ref(v_env_2314_);
v___x_2316_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2316_, 0, v___x_2315_);
return v___x_2316_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findDecl_x27___redArg___boxed(lean_object* v_n_2317_, lean_object* v_decls_2318_, lean_object* v_a_2319_, lean_object* v_a_2320_){
_start:
{
lean_object* v_res_2321_; 
v_res_2321_ = l_Lean_IR_findDecl_x27___redArg(v_n_2317_, v_decls_2318_, v_a_2319_);
lean_dec(v_a_2319_);
lean_dec_ref(v_decls_2318_);
lean_dec(v_n_2317_);
return v_res_2321_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findDecl_x27(lean_object* v_n_2322_, lean_object* v_decls_2323_, lean_object* v_a_2324_, lean_object* v_a_2325_){
_start:
{
lean_object* v___x_2327_; 
v___x_2327_ = l_Lean_IR_findDecl_x27___redArg(v_n_2322_, v_decls_2323_, v_a_2325_);
return v___x_2327_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findDecl_x27___boxed(lean_object* v_n_2328_, lean_object* v_decls_2329_, lean_object* v_a_2330_, lean_object* v_a_2331_, lean_object* v_a_2332_){
_start:
{
lean_object* v_res_2333_; 
v_res_2333_ = l_Lean_IR_findDecl_x27(v_n_2328_, v_decls_2329_, v_a_2330_, v_a_2331_);
lean_dec(v_a_2331_);
lean_dec_ref(v_a_2330_);
lean_dec_ref(v_decls_2329_);
lean_dec(v_n_2328_);
return v_res_2333_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_IR_containsDecl_x27_spec__0(lean_object* v_n_2334_, lean_object* v_as_2335_, size_t v_i_2336_, size_t v_stop_2337_){
_start:
{
uint8_t v___x_2338_; 
v___x_2338_ = lean_usize_dec_eq(v_i_2336_, v_stop_2337_);
if (v___x_2338_ == 0)
{
uint8_t v___x_2339_; uint8_t v___y_2341_; lean_object* v___x_2345_; lean_object* v_f_2346_; uint8_t v___x_2347_; 
v___x_2339_ = 1;
v___x_2345_ = lean_array_uget_borrowed(v_as_2335_, v_i_2336_);
v_f_2346_ = lean_ctor_get(v___x_2345_, 0);
v___x_2347_ = lean_name_eq(v_f_2346_, v_n_2334_);
v___y_2341_ = v___x_2347_;
goto v___jp_2340_;
v___jp_2340_:
{
if (v___y_2341_ == 0)
{
size_t v___x_2342_; size_t v___x_2343_; 
v___x_2342_ = ((size_t)1ULL);
v___x_2343_ = lean_usize_add(v_i_2336_, v___x_2342_);
v_i_2336_ = v___x_2343_;
goto _start;
}
else
{
return v___x_2339_;
}
}
}
else
{
uint8_t v___x_2348_; 
v___x_2348_ = 0;
return v___x_2348_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_IR_containsDecl_x27_spec__0___boxed(lean_object* v_n_2349_, lean_object* v_as_2350_, lean_object* v_i_2351_, lean_object* v_stop_2352_){
_start:
{
size_t v_i_boxed_2353_; size_t v_stop_boxed_2354_; uint8_t v_res_2355_; lean_object* v_r_2356_; 
v_i_boxed_2353_ = lean_unbox_usize(v_i_2351_);
lean_dec(v_i_2351_);
v_stop_boxed_2354_ = lean_unbox_usize(v_stop_2352_);
lean_dec(v_stop_2352_);
v_res_2355_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_IR_containsDecl_x27_spec__0(v_n_2349_, v_as_2350_, v_i_boxed_2353_, v_stop_boxed_2354_);
lean_dec_ref(v_as_2350_);
lean_dec(v_n_2349_);
v_r_2356_ = lean_box(v_res_2355_);
return v_r_2356_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_containsDecl_x27___redArg(lean_object* v_n_2357_, lean_object* v_decls_2358_, lean_object* v_a_2359_){
_start:
{
lean_object* v___x_2361_; lean_object* v___x_2362_; uint8_t v___x_2363_; 
v___x_2361_ = lean_unsigned_to_nat(0u);
v___x_2362_ = lean_array_get_size(v_decls_2358_);
v___x_2363_ = lean_nat_dec_lt(v___x_2361_, v___x_2362_);
if (v___x_2363_ == 0)
{
lean_object* v___x_2364_; 
v___x_2364_ = l_Lean_IR_containsDecl___redArg(v_n_2357_, v_a_2359_);
return v___x_2364_;
}
else
{
if (v___x_2363_ == 0)
{
lean_object* v___x_2365_; 
v___x_2365_ = l_Lean_IR_containsDecl___redArg(v_n_2357_, v_a_2359_);
return v___x_2365_;
}
else
{
size_t v___x_2366_; size_t v___x_2367_; uint8_t v___x_2368_; 
v___x_2366_ = ((size_t)0ULL);
v___x_2367_ = lean_usize_of_nat(v___x_2362_);
v___x_2368_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_IR_containsDecl_x27_spec__0(v_n_2357_, v_decls_2358_, v___x_2366_, v___x_2367_);
if (v___x_2368_ == 0)
{
lean_object* v___x_2369_; 
v___x_2369_ = l_Lean_IR_containsDecl___redArg(v_n_2357_, v_a_2359_);
return v___x_2369_;
}
else
{
lean_object* v___x_2370_; lean_object* v___x_2371_; 
v___x_2370_ = lean_box(v___x_2363_);
v___x_2371_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2371_, 0, v___x_2370_);
return v___x_2371_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_containsDecl_x27___redArg___boxed(lean_object* v_n_2372_, lean_object* v_decls_2373_, lean_object* v_a_2374_, lean_object* v_a_2375_){
_start:
{
lean_object* v_res_2376_; 
v_res_2376_ = l_Lean_IR_containsDecl_x27___redArg(v_n_2372_, v_decls_2373_, v_a_2374_);
lean_dec(v_a_2374_);
lean_dec_ref(v_decls_2373_);
lean_dec(v_n_2372_);
return v_res_2376_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_containsDecl_x27(lean_object* v_n_2377_, lean_object* v_decls_2378_, lean_object* v_a_2379_, lean_object* v_a_2380_){
_start:
{
lean_object* v___x_2382_; 
v___x_2382_ = l_Lean_IR_containsDecl_x27___redArg(v_n_2377_, v_decls_2378_, v_a_2380_);
return v___x_2382_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_containsDecl_x27___boxed(lean_object* v_n_2383_, lean_object* v_decls_2384_, lean_object* v_a_2385_, lean_object* v_a_2386_, lean_object* v_a_2387_){
_start:
{
lean_object* v_res_2388_; 
v_res_2388_ = l_Lean_IR_containsDecl_x27(v_n_2383_, v_decls_2384_, v_a_2385_, v_a_2386_);
lean_dec(v_a_2386_);
lean_dec_ref(v_a_2385_);
lean_dec_ref(v_decls_2384_);
lean_dec(v_n_2383_);
return v_res_2388_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_getDecl_x27(lean_object* v_n_2389_, lean_object* v_decls_2390_, lean_object* v_a_2391_, lean_object* v_a_2392_){
_start:
{
lean_object* v___x_2394_; lean_object* v_a_2395_; lean_object* v___x_2397_; uint8_t v_isShared_2398_; uint8_t v_isSharedCheck_2412_; 
v___x_2394_ = l_Lean_IR_findDecl_x27___redArg(v_n_2389_, v_decls_2390_, v_a_2392_);
v_a_2395_ = lean_ctor_get(v___x_2394_, 0);
v_isSharedCheck_2412_ = !lean_is_exclusive(v___x_2394_);
if (v_isSharedCheck_2412_ == 0)
{
v___x_2397_ = v___x_2394_;
v_isShared_2398_ = v_isSharedCheck_2412_;
goto v_resetjp_2396_;
}
else
{
lean_inc(v_a_2395_);
lean_dec(v___x_2394_);
v___x_2397_ = lean_box(0);
v_isShared_2398_ = v_isSharedCheck_2412_;
goto v_resetjp_2396_;
}
v_resetjp_2396_:
{
if (lean_obj_tag(v_a_2395_) == 1)
{
lean_object* v_val_2399_; lean_object* v___x_2401_; 
lean_dec(v_n_2389_);
v_val_2399_ = lean_ctor_get(v_a_2395_, 0);
lean_inc(v_val_2399_);
lean_dec_ref_known(v_a_2395_, 1);
if (v_isShared_2398_ == 0)
{
lean_ctor_set(v___x_2397_, 0, v_val_2399_);
v___x_2401_ = v___x_2397_;
goto v_reusejp_2400_;
}
else
{
lean_object* v_reuseFailAlloc_2402_; 
v_reuseFailAlloc_2402_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2402_, 0, v_val_2399_);
v___x_2401_ = v_reuseFailAlloc_2402_;
goto v_reusejp_2400_;
}
v_reusejp_2400_:
{
return v___x_2401_;
}
}
else
{
lean_object* v___x_2403_; uint8_t v___x_2404_; lean_object* v___x_2405_; lean_object* v___x_2406_; lean_object* v___x_2407_; lean_object* v___x_2408_; lean_object* v___x_2409_; lean_object* v___x_2410_; lean_object* v___x_2411_; 
lean_del_object(v___x_2397_);
lean_dec(v_a_2395_);
v___x_2403_ = ((lean_object*)(l_Lean_IR_getDecl___closed__0));
v___x_2404_ = 1;
v___x_2405_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_n_2389_, v___x_2404_);
v___x_2406_ = lean_string_append(v___x_2403_, v___x_2405_);
lean_dec_ref(v___x_2405_);
v___x_2407_ = ((lean_object*)(l_Lean_IR_getDecl___closed__1));
v___x_2408_ = lean_string_append(v___x_2406_, v___x_2407_);
v___x_2409_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2409_, 0, v___x_2408_);
v___x_2410_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2410_, 0, v___x_2409_);
v___x_2411_ = l_Lean_throwError___at___00Lean_IR_getDecl_spec__0___redArg(v___x_2410_, v_a_2391_, v_a_2392_);
return v___x_2411_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_getDecl_x27___boxed(lean_object* v_n_2413_, lean_object* v_decls_2414_, lean_object* v_a_2415_, lean_object* v_a_2416_, lean_object* v_a_2417_){
_start:
{
lean_object* v_res_2418_; 
v_res_2418_ = l_Lean_IR_getDecl_x27(v_n_2413_, v_decls_2414_, v_a_2415_, v_a_2416_);
lean_dec(v_a_2416_);
lean_dec_ref(v_a_2415_);
lean_dec_ref(v_decls_2414_);
return v_res_2418_;
}
}
LEAN_EXPORT lean_object* lean_decl_get_sorry_dep(lean_object* v_env_2419_, lean_object* v_declName_2420_){
_start:
{
lean_object* v___x_2424_; 
v___x_2424_ = l_Lean_IR_findEnvDecl(v_env_2419_, v_declName_2420_);
if (lean_obj_tag(v___x_2424_) == 1)
{
lean_object* v_val_2425_; 
v_val_2425_ = lean_ctor_get(v___x_2424_, 0);
lean_inc(v_val_2425_);
lean_dec_ref_known(v___x_2424_, 1);
if (lean_obj_tag(v_val_2425_) == 0)
{
lean_object* v_info_2426_; lean_object* v_sorryDep_x3f_2427_; 
v_info_2426_ = lean_ctor_get(v_val_2425_, 4);
lean_inc_ref(v_info_2426_);
lean_dec_ref_known(v_val_2425_, 5);
v_sorryDep_x3f_2427_ = lean_ctor_get(v_info_2426_, 0);
lean_inc(v_sorryDep_x3f_2427_);
lean_dec_ref(v_info_2426_);
if (lean_obj_tag(v_sorryDep_x3f_2427_) == 1)
{
return v_sorryDep_x3f_2427_;
}
else
{
lean_dec(v_sorryDep_x3f_2427_);
goto v___jp_2421_;
}
}
else
{
lean_dec(v_val_2425_);
goto v___jp_2421_;
}
}
else
{
lean_dec(v___x_2424_);
goto v___jp_2421_;
}
v___jp_2421_:
{
lean_object* v___x_2422_; lean_object* v___x_2423_; 
v___x_2422_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_2419_, v_declName_2420_);
lean_inc(v_declName_2420_);
v___x_2423_ = l_Lean_IR_findRecordedSorryDep_x3f(v_env_2419_, v_declName_2420_, v___x_2422_);
lean_dec(v___x_2422_);
return v___x_2423_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_getSorryDep___boxed(lean_object* v_env_2428_, lean_object* v_declName_2429_){
_start:
{
lean_object* v_res_2430_; 
v_res_2430_ = lean_decl_get_sorry_dep(v_env_2428_, v_declName_2429_);
lean_dec(v_declName_2429_);
lean_dec_ref(v_env_2428_);
return v_res_2430_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getIRExtraConstNames_spec__1(uint8_t v_level_2431_, lean_object* v_env_2432_, uint8_t v_includeDecls_2433_, lean_object* v_as_2434_, size_t v_i_2435_, size_t v_stop_2436_, lean_object* v_b_2437_){
_start:
{
lean_object* v___y_2439_; uint8_t v___x_2443_; 
v___x_2443_ = lean_usize_dec_eq(v_i_2435_, v_stop_2436_);
if (v___x_2443_ == 0)
{
lean_object* v___x_2444_; 
v___x_2444_ = lean_array_uget_borrowed(v_as_2434_, v_i_2435_);
if (v_includeDecls_2433_ == 0)
{
uint8_t v___x_2455_; uint8_t v___x_2456_; 
v___x_2455_ = 1;
v___x_2456_ = l_Lean_Environment_contains(v_env_2432_, v___x_2444_, v___x_2455_);
if (v___x_2456_ == 0)
{
goto v___jp_2445_;
}
else
{
v___y_2439_ = v_b_2437_;
goto v___jp_2438_;
}
}
else
{
goto v___jp_2445_;
}
v___jp_2445_:
{
lean_object* v___x_2446_; lean_object* v___x_2447_; lean_object* v___x_2448_; uint8_t v___x_2449_; 
v___x_2446_ = lean_box(v_level_2431_);
v___x_2447_ = lean_obj_tag_nat(v___x_2446_);
lean_dec(v___x_2446_);
v___x_2448_ = lean_unsigned_to_nat(2u);
v___x_2449_ = lean_nat_dec_eq(v___x_2447_, v___x_2448_);
if (v___x_2449_ == 0)
{
uint8_t v___x_2450_; 
v___x_2450_ = l_Lean_Compiler_LCNF_isDeclPublic(v_env_2432_, v___x_2444_);
if (v___x_2450_ == 0)
{
uint8_t v___x_2451_; 
v___x_2451_ = l_Lean_isDeclMeta(v_env_2432_, v___x_2444_);
if (v___x_2451_ == 0)
{
v___y_2439_ = v_b_2437_;
goto v___jp_2438_;
}
else
{
lean_object* v___x_2452_; 
lean_inc(v___x_2444_);
v___x_2452_ = lean_array_push(v_b_2437_, v___x_2444_);
v___y_2439_ = v___x_2452_;
goto v___jp_2438_;
}
}
else
{
lean_object* v___x_2453_; 
lean_inc(v___x_2444_);
v___x_2453_ = lean_array_push(v_b_2437_, v___x_2444_);
v___y_2439_ = v___x_2453_;
goto v___jp_2438_;
}
}
else
{
lean_object* v___x_2454_; 
lean_inc(v___x_2444_);
v___x_2454_ = lean_array_push(v_b_2437_, v___x_2444_);
v___y_2439_ = v___x_2454_;
goto v___jp_2438_;
}
}
}
else
{
return v_b_2437_;
}
v___jp_2438_:
{
size_t v___x_2440_; size_t v___x_2441_; 
v___x_2440_ = ((size_t)1ULL);
v___x_2441_ = lean_usize_add(v_i_2435_, v___x_2440_);
v_i_2435_ = v___x_2441_;
v_b_2437_ = v___y_2439_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getIRExtraConstNames_spec__1___boxed(lean_object* v_level_2457_, lean_object* v_env_2458_, lean_object* v_includeDecls_2459_, lean_object* v_as_2460_, lean_object* v_i_2461_, lean_object* v_stop_2462_, lean_object* v_b_2463_){
_start:
{
uint8_t v_level_boxed_2464_; uint8_t v_includeDecls_boxed_2465_; size_t v_i_boxed_2466_; size_t v_stop_boxed_2467_; lean_object* v_res_2468_; 
v_level_boxed_2464_ = lean_unbox(v_level_2457_);
v_includeDecls_boxed_2465_ = lean_unbox(v_includeDecls_2459_);
v_i_boxed_2466_ = lean_unbox_usize(v_i_2461_);
lean_dec(v_i_2461_);
v_stop_boxed_2467_ = lean_unbox_usize(v_stop_2462_);
lean_dec(v_stop_2462_);
v_res_2468_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getIRExtraConstNames_spec__1(v_level_boxed_2464_, v_env_2458_, v_includeDecls_boxed_2465_, v_as_2460_, v_i_boxed_2466_, v_stop_boxed_2467_, v_b_2463_);
lean_dec_ref(v_as_2460_);
lean_dec_ref(v_env_2458_);
return v_res_2468_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getIRExtraConstNames_spec__0(size_t v_sz_2469_, size_t v_i_2470_, lean_object* v_bs_2471_){
_start:
{
uint8_t v___x_2472_; 
v___x_2472_ = lean_usize_dec_lt(v_i_2470_, v_sz_2469_);
if (v___x_2472_ == 0)
{
return v_bs_2471_;
}
else
{
lean_object* v_v_2473_; lean_object* v___x_2474_; lean_object* v_bs_x27_2475_; lean_object* v___y_2477_; lean_object* v_f_2482_; 
v_v_2473_ = lean_array_uget(v_bs_2471_, v_i_2470_);
v___x_2474_ = lean_unsigned_to_nat(0u);
v_bs_x27_2475_ = lean_array_uset(v_bs_2471_, v_i_2470_, v___x_2474_);
v_f_2482_ = lean_ctor_get(v_v_2473_, 0);
lean_inc(v_f_2482_);
lean_dec(v_v_2473_);
v___y_2477_ = v_f_2482_;
goto v___jp_2476_;
v___jp_2476_:
{
size_t v___x_2478_; size_t v___x_2479_; lean_object* v___x_2480_; 
v___x_2478_ = ((size_t)1ULL);
v___x_2479_ = lean_usize_add(v_i_2470_, v___x_2478_);
v___x_2480_ = lean_array_uset(v_bs_x27_2475_, v_i_2470_, v___y_2477_);
v_i_2470_ = v___x_2479_;
v_bs_2471_ = v___x_2480_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getIRExtraConstNames_spec__0___boxed(lean_object* v_sz_2483_, lean_object* v_i_2484_, lean_object* v_bs_2485_){
_start:
{
size_t v_sz_boxed_2486_; size_t v_i_boxed_2487_; lean_object* v_res_2488_; 
v_sz_boxed_2486_ = lean_unbox_usize(v_sz_2483_);
lean_dec(v_sz_2483_);
v_i_boxed_2487_ = lean_unbox_usize(v_i_2484_);
lean_dec(v_i_2484_);
v_res_2488_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getIRExtraConstNames_spec__0(v_sz_boxed_2486_, v_i_boxed_2487_, v_bs_2485_);
return v_res_2488_;
}
}
LEAN_EXPORT lean_object* lean_get_ir_extra_const_names(lean_object* v_env_2491_, uint8_t v_level_2492_, uint8_t v_includeDecls_2493_){
_start:
{
lean_object* v___x_2494_; lean_object* v_toEnvExtension_2495_; lean_object* v_asyncMode_2496_; lean_object* v___x_2497_; lean_object* v___x_2498_; lean_object* v___x_2499_; lean_object* v___x_2500_; uint8_t v___x_2501_; lean_object* v_env_2502_; lean_object* v___x_2503_; lean_object* v___x_2504_; size_t v_sz_2505_; size_t v___x_2506_; lean_object* v___x_2507_; lean_object* v___x_2508_; lean_object* v___x_2509_; uint8_t v___x_2510_; 
v___x_2494_ = l_Lean_IR_declMapExt;
v_toEnvExtension_2495_ = lean_ctor_get(v___x_2494_, 0);
v_asyncMode_2496_ = lean_ctor_get(v_toEnvExtension_2495_, 2);
v___x_2497_ = lean_obj_once(&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0, &l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0_once, _init_l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0);
v___x_2498_ = lean_box(v_level_2492_);
v___x_2499_ = lean_obj_tag_nat(v___x_2498_);
lean_dec(v___x_2498_);
v___x_2500_ = lean_unsigned_to_nat(0u);
v___x_2501_ = lean_nat_dec_eq(v___x_2499_, v___x_2500_);
v_env_2502_ = l_Lean_Environment_setExporting(v_env_2491_, v___x_2501_);
v___x_2503_ = l_Lean_SimplePersistentEnvExtension_getEntries___redArg(v___x_2497_, v___x_2494_, v_env_2502_, v_asyncMode_2496_);
v___x_2504_ = lean_array_mk(v___x_2503_);
v_sz_2505_ = lean_array_size(v___x_2504_);
v___x_2506_ = ((size_t)0ULL);
v___x_2507_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getIRExtraConstNames_spec__0(v_sz_2505_, v___x_2506_, v___x_2504_);
v___x_2508_ = lean_array_get_size(v___x_2507_);
v___x_2509_ = ((lean_object*)(l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getIRExtraConstNames___closed__0));
v___x_2510_ = lean_nat_dec_lt(v___x_2500_, v___x_2508_);
if (v___x_2510_ == 0)
{
lean_dec_ref(v___x_2507_);
lean_dec_ref(v_env_2502_);
return v___x_2509_;
}
else
{
size_t v___x_2511_; lean_object* v___x_2512_; 
v___x_2511_ = lean_usize_of_nat(v___x_2508_);
v___x_2512_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getIRExtraConstNames_spec__1(v_level_2492_, v_env_2502_, v_includeDecls_2493_, v___x_2507_, v___x_2506_, v___x_2511_, v___x_2509_);
lean_dec_ref(v___x_2507_);
lean_dec_ref(v_env_2502_);
return v___x_2512_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getIRExtraConstNames___boxed(lean_object* v_env_2513_, lean_object* v_level_2514_, lean_object* v_includeDecls_2515_){
_start:
{
uint8_t v_level_boxed_2516_; uint8_t v_includeDecls_boxed_2517_; lean_object* v_res_2518_; 
v_level_boxed_2516_ = lean_unbox(v_level_2514_);
v_includeDecls_boxed_2517_ = lean_unbox(v_includeDecls_2515_);
v_res_2518_ = lean_get_ir_extra_const_names(v_env_2513_, v_level_boxed_2516_, v_includeDecls_boxed_2517_);
return v_res_2518_;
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
