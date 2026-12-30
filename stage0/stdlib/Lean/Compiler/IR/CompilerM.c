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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_registerSimplePersistentEnvExtension___redArg(lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00Lean_IR_log_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_IR_log_spec__0___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_IR_log_spec__0___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00Lean_IR_log_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_IR_log_spec__0___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00Lean_IR_log_spec__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_IR_log_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_IR_log_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_IR_log___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Compiler"};
static const lean_object* l_Lean_IR_log___closed__0 = (const lean_object*)&l_Lean_IR_log___closed__0_value;
static const lean_string_object l_Lean_IR_log___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "IR"};
static const lean_object* l_Lean_IR_log___closed__1 = (const lean_object*)&l_Lean_IR_log___closed__1_value;
static const lean_ctor_object l_Lean_IR_log___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_IR_log___closed__0_value),LEAN_SCALAR_PTR_LITERAL(253, 55, 142, 128, 91, 63, 88, 28)}};
static const lean_ctor_object l_Lean_IR_log___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_IR_log___closed__2_value_aux_0),((lean_object*)&l_Lean_IR_log___closed__1_value),LEAN_SCALAR_PTR_LITERAL(158, 183, 71, 31, 86, 224, 207, 192)}};
static const lean_object* l_Lean_IR_log___closed__2 = (const lean_object*)&l_Lean_IR_log___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_IR_log(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_logDeclsAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_logDeclsAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_logDecls(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_logDecls___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_logMessageIfAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_logMessageIfAux___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_logMessageIfAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_logMessageIfAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_logMessageIf___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_logMessageIf___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_logMessageIf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_logMessageIf___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_logMessage___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_logMessage___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_logMessage(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_();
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_();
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
LEAN_EXPORT struct lean_results_1 l_Lean_IR_findDecl___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_findDecl___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_findDecl(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_findDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_containsDecl___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_containsDecl___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_containsDecl(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_containsDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_IR_getDecl_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_IR_getDecl_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_IR_getDecl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "unknown declaration `"};
static const lean_object* l_Lean_IR_getDecl___closed__0 = (const lean_object*)&l_Lean_IR_getDecl___closed__0_value;
static const lean_string_object l_Lean_IR_getDecl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_IR_getDecl___closed__1 = (const lean_object*)&l_Lean_IR_getDecl___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_IR_getDecl(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_getDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_IR_getDecl_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_IR_getDecl_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_findLocalDecl___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_findLocalDecl___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_findLocalDecl(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_findLocalDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_getDecls(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_getDecls___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_addDecl___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_addDecl___redArg___lam__1(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_IR_addDecl___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IR_addDecl___redArg___closed__0;
static lean_once_cell_t l_Lean_IR_addDecl___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IR_addDecl___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_IR_addDecl___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_addDecl___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_addDecl(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_addDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_addDecls_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_addDecls_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_addDecls(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_addDecls___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_addDecls_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_addDecls_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_IR_findEnvDecl_x27_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_IR_findEnvDecl_x27_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_IR_findEnvDecl_x27_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_IR_findEnvDecl_x27_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_IR_findEnvDecl_x27_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_findEnvDecl_x27(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_findEnvDecl_x27___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_findDecl_x27___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_findDecl_x27___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_findDecl_x27(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_findDecl_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_IR_containsDecl_x27_spec__0(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_IR_containsDecl_x27_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_containsDecl_x27___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_containsDecl_x27___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_containsDecl_x27(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_containsDecl_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_getDecl_x27(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0(lean_object* v_msgData_161_, lean_object* v___y_162_, lean_object* v___y_163_){
_start:
{
lean_object* v___x_165_; lean_object* v_toCold_166_; lean_object* v_env_167_; lean_object* v_options_168_; uint8_t v___x_169_; lean_object* v_env_170_; lean_object* v___x_171_; lean_object* v___x_172_; lean_object* v___x_173_; lean_object* v___x_174_; uint8_t v_tag_175_; 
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
v_tag_175_ = 0;
struct lean_results_1 _res = {v___x_174_, v_tag_175_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___boxed(lean_object* v_msgData_176_, lean_object* v___y_177_, lean_object* v___y_178_, lean_object* v___y_179_){
_start:
{
lean_object* v_res_180_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0(v_msgData_176_, v___y_177_, v___y_178_);
v_res_180_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_180_, 0, _res.v0);
}
lean_dec(v___y_178_);
lean_dec_ref(v___y_177_);
return v_res_180_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_IR_log_spec__0(lean_object* v_cls_184_, lean_object* v_msg_185_, lean_object* v___y_186_, lean_object* v___y_187_){
_start:
{
lean_object* v_ref_189_; lean_object* v___y_190_; uint8_t v___y_191_; lean_object* v___x_192_; lean_object* v_traceState_193_; lean_object* v_env_194_; lean_object* v_nextMacroScope_195_; lean_object* v_ngen_196_; lean_object* v_auxDeclNGen_197_; lean_object* v_cache_198_; lean_object* v_recordedDeps_199_; lean_object* v_messages_200_; lean_object* v_infoState_201_; lean_object* v_snapshotTasks_202_; lean_object* v___x_204_; uint8_t v_isShared_205_; uint8_t v_isSharedCheck_230_; 
v_ref_189_ = lean_ctor_get(v___y_186_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0(v_msg_185_, v___y_186_, v___y_187_);
v___y_190_ = _res.v0;
v___y_191_ = _res.v1;
}
v___x_192_ = lean_st_ref_take(v___y_187_);
v_traceState_193_ = lean_ctor_get(v___x_192_, 4);
v_env_194_ = lean_ctor_get(v___x_192_, 0);
v_nextMacroScope_195_ = lean_ctor_get(v___x_192_, 1);
v_ngen_196_ = lean_ctor_get(v___x_192_, 2);
v_auxDeclNGen_197_ = lean_ctor_get(v___x_192_, 3);
v_cache_198_ = lean_ctor_get(v___x_192_, 5);
v_recordedDeps_199_ = lean_ctor_get(v___x_192_, 6);
v_messages_200_ = lean_ctor_get(v___x_192_, 7);
v_infoState_201_ = lean_ctor_get(v___x_192_, 8);
v_snapshotTasks_202_ = lean_ctor_get(v___x_192_, 9);
v_isSharedCheck_230_ = !lean_is_exclusive(v___x_192_);
if (v_isSharedCheck_230_ == 0)
{
v___x_204_ = v___x_192_;
v_isShared_205_ = v_isSharedCheck_230_;
goto v_resetjp_203_;
}
else
{
lean_inc(v_snapshotTasks_202_);
lean_inc(v_infoState_201_);
lean_inc(v_messages_200_);
lean_inc(v_recordedDeps_199_);
lean_inc(v_cache_198_);
lean_inc(v_traceState_193_);
lean_inc(v_auxDeclNGen_197_);
lean_inc(v_ngen_196_);
lean_inc(v_nextMacroScope_195_);
lean_inc(v_env_194_);
lean_dec(v___x_192_);
v___x_204_ = lean_box(0);
v_isShared_205_ = v_isSharedCheck_230_;
goto v_resetjp_203_;
}
v_resetjp_203_:
{
uint64_t v_tid_206_; lean_object* v_traces_207_; lean_object* v___x_209_; uint8_t v_isShared_210_; uint8_t v_isSharedCheck_229_; 
v_tid_206_ = lean_ctor_get_uint64(v_traceState_193_, sizeof(void*)*1);
v_traces_207_ = lean_ctor_get(v_traceState_193_, 0);
v_isSharedCheck_229_ = !lean_is_exclusive(v_traceState_193_);
if (v_isSharedCheck_229_ == 0)
{
v___x_209_ = v_traceState_193_;
v_isShared_210_ = v_isSharedCheck_229_;
goto v_resetjp_208_;
}
else
{
lean_inc(v_traces_207_);
lean_dec(v_traceState_193_);
v___x_209_ = lean_box(0);
v_isShared_210_ = v_isSharedCheck_229_;
goto v_resetjp_208_;
}
v_resetjp_208_:
{
lean_object* v___x_211_; lean_object* v___x_212_; double v___x_213_; uint8_t v___x_214_; lean_object* v___x_215_; lean_object* v___x_216_; lean_object* v___x_217_; lean_object* v___x_218_; lean_object* v___x_219_; lean_object* v___x_220_; lean_object* v___x_222_; 
v___x_211_ = lean_box(0);
v___x_212_ = lean_box(0);
v___x_213_ = lean_float_of_bits(0ULL);
v___x_214_ = 0;
v___x_215_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_IR_log_spec__0___closed__0));
v___x_216_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_216_, 0, v_cls_184_);
lean_ctor_set(v___x_216_, 1, v___x_212_);
lean_ctor_set(v___x_216_, 2, v___x_215_);
lean_ctor_set_float(v___x_216_, sizeof(void*)*3, v___x_213_);
lean_ctor_set_float(v___x_216_, sizeof(void*)*3 + 8, v___x_213_);
lean_ctor_set_uint8(v___x_216_, sizeof(void*)*3 + 16, v___x_214_);
v___x_217_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_IR_log_spec__0___closed__1));
v___x_218_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_218_, 0, v___x_216_);
lean_ctor_set(v___x_218_, 1, v___y_190_);
lean_ctor_set(v___x_218_, 2, v___x_217_);
lean_inc(v_ref_189_);
v___x_219_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_219_, 0, v_ref_189_);
lean_ctor_set(v___x_219_, 1, v___x_218_);
v___x_220_ = l_Lean_PersistentArray_push___redArg(v_traces_207_, v___x_219_);
if (v_isShared_210_ == 0)
{
lean_ctor_set(v___x_209_, 0, v___x_220_);
v___x_222_ = v___x_209_;
goto v_reusejp_221_;
}
else
{
lean_object* v_reuseFailAlloc_228_; 
v_reuseFailAlloc_228_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_228_, 0, v___x_220_);
lean_ctor_set_uint64(v_reuseFailAlloc_228_, sizeof(void*)*1, v_tid_206_);
v___x_222_ = v_reuseFailAlloc_228_;
goto v_reusejp_221_;
}
v_reusejp_221_:
{
lean_object* v___x_224_; 
if (v_isShared_205_ == 0)
{
lean_ctor_set(v___x_204_, 4, v___x_222_);
v___x_224_ = v___x_204_;
goto v_reusejp_223_;
}
else
{
lean_object* v_reuseFailAlloc_227_; 
v_reuseFailAlloc_227_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_227_, 0, v_env_194_);
lean_ctor_set(v_reuseFailAlloc_227_, 1, v_nextMacroScope_195_);
lean_ctor_set(v_reuseFailAlloc_227_, 2, v_ngen_196_);
lean_ctor_set(v_reuseFailAlloc_227_, 3, v_auxDeclNGen_197_);
lean_ctor_set(v_reuseFailAlloc_227_, 4, v___x_222_);
lean_ctor_set(v_reuseFailAlloc_227_, 5, v_cache_198_);
lean_ctor_set(v_reuseFailAlloc_227_, 6, v_recordedDeps_199_);
lean_ctor_set(v_reuseFailAlloc_227_, 7, v_messages_200_);
lean_ctor_set(v_reuseFailAlloc_227_, 8, v_infoState_201_);
lean_ctor_set(v_reuseFailAlloc_227_, 9, v_snapshotTasks_202_);
v___x_224_ = v_reuseFailAlloc_227_;
goto v_reusejp_223_;
}
v_reusejp_223_:
{
lean_object* v___x_225_; uint8_t v_tag_226_; 
v___x_225_ = lean_st_ref_put(v___y_187_, v___x_224_);
v_tag_226_ = 0;
struct lean_results_1 _res = {v___x_211_, v_tag_226_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_IR_log_spec__0___boxed(lean_object* v_cls_231_, lean_object* v_msg_232_, lean_object* v___y_233_, lean_object* v___y_234_, lean_object* v___y_235_){
_start:
{
lean_object* v_res_236_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_IR_log_spec__0(v_cls_231_, v_msg_232_, v___y_233_, v___y_234_);
v_res_236_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_236_, 0, _res.v0);
}
lean_dec(v___y_234_);
lean_dec_ref(v___y_233_);
return v_res_236_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_log(lean_object* v_entry_242_, lean_object* v_a_243_, lean_object* v_a_244_){
_start:
{
lean_object* v___x_246_; lean_object* v___x_247_; lean_object* v___x_248_; 
v___x_246_ = ((lean_object*)(l_Lean_IR_log___closed__2));
v___x_247_ = l_Lean_IR_LogEntry_fmt(v_entry_242_);
v___x_248_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_248_, 0, v___x_247_);
return l_Lean_addTrace___at___00Lean_IR_log_spec__0(v___x_246_, v___x_248_, v_a_243_, v_a_244_);
}
}
LEAN_EXPORT lean_object* l_Lean_IR_log___boxed(lean_object* v_entry_251_, lean_object* v_a_252_, lean_object* v_a_253_, lean_object* v_a_254_){
_start:
{
lean_object* v_res_255_; 
{
struct lean_results_1 _res = l_Lean_IR_log(v_entry_251_, v_a_252_, v_a_253_);
v_res_255_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_255_, 0, _res.v0);
}
lean_dec(v_a_253_);
lean_dec_ref(v_a_252_);
return v_res_255_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_isLogEnabledFor(lean_object* v_opts_264_, lean_object* v_optName_265_){
_start:
{
lean_object* v_map_266_; lean_object* v___x_273_; 
v_map_266_ = lean_ctor_get(v_opts_264_, 0);
v___x_273_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_266_, v_optName_265_);
if (lean_obj_tag(v___x_273_) == 1)
{
lean_object* v_val_274_; 
v_val_274_ = lean_ctor_get(v___x_273_, 0);
lean_inc(v_val_274_);
lean_dec_ref_known(v___x_273_, 1);
if (lean_obj_tag(v_val_274_) == 1)
{
uint8_t v_v_275_; 
v_v_275_ = lean_ctor_get_uint8(v_val_274_, 0);
lean_dec_ref_known(v_val_274_, 0);
return v_v_275_;
}
else
{
lean_dec(v_val_274_);
goto v___jp_267_;
}
}
else
{
lean_dec(v___x_273_);
goto v___jp_267_;
}
v___jp_267_:
{
lean_object* v___x_268_; uint8_t v___x_269_; lean_object* v___x_270_; 
v___x_268_ = ((lean_object*)(l_Lean_IR_tracePrefixOptionName));
v___x_269_ = 0;
v___x_270_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_266_, v___x_268_);
if (!lean_is_scalar(v___x_270_))
{
lean_object* v_val_271_; 
v_val_271_ = lean_ctor_get(v___x_270_, 0);
lean_inc(v_val_271_);
lean_dec_ref_known(v___x_270_, 1);
if (lean_obj_tag(v_val_271_) == 1)
{
uint8_t v_v_272_; 
v_v_272_ = lean_ctor_get_uint8(v_val_271_, 0);
lean_dec_ref_known(v_val_271_, 0);
return v_v_272_;
}
else
{
lean_dec(v_val_271_);
return v___x_269_;
}
}
else
{
return v___x_269_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_isLogEnabledFor___boxed(lean_object* v_opts_276_, lean_object* v_optName_277_){
_start:
{
uint8_t v_res_278_; lean_object* v_r_279_; 
v_res_278_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_isLogEnabledFor(v_opts_276_, v_optName_277_);
lean_dec(v_optName_277_);
lean_dec_ref(v_opts_276_);
v_r_279_ = lean_box(v_res_278_);
return v_r_279_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_logDeclsAux(lean_object* v_optName_280_, lean_object* v_cls_281_, lean_object* v_decls_282_, lean_object* v_a_283_, lean_object* v_a_284_){
_start:
{
lean_object* v___x_286_; uint8_t v___x_287_; 
v___x_286_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_283_);
v___x_287_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_isLogEnabledFor(v___x_286_, v_optName_280_);
lean_dec_ref(v___x_286_);
if (v___x_287_ == 0)
{
lean_object* v___x_288_; uint8_t v_tag_289_; 
lean_dec_ref(v_decls_282_);
lean_dec(v_cls_281_);
v___x_288_ = lean_box(0);
v_tag_289_ = 0;
struct lean_results_1 _res = {v___x_288_, v_tag_289_};
return _res;
}
else
{
lean_object* v___x_290_; 
v___x_290_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_290_, 0, v_cls_281_);
lean_ctor_set(v___x_290_, 1, v_decls_282_);
return l_Lean_IR_log(v___x_290_, v_a_283_, v_a_284_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_logDeclsAux___boxed(lean_object* v_optName_293_, lean_object* v_cls_294_, lean_object* v_decls_295_, lean_object* v_a_296_, lean_object* v_a_297_, lean_object* v_a_298_){
_start:
{
lean_object* v_res_299_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_logDeclsAux(v_optName_293_, v_cls_294_, v_decls_295_, v_a_296_, v_a_297_);
v_res_299_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_299_, 0, _res.v0);
}
lean_dec(v_a_297_);
lean_dec_ref(v_a_296_);
lean_dec(v_optName_293_);
return v_res_299_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_logDecls(lean_object* v_cls_300_, lean_object* v_decl_301_, lean_object* v_a_302_, lean_object* v_a_303_){
_start:
{
lean_object* v___x_305_; lean_object* v___x_306_; lean_object* v___y_307_; uint8_t v___y_308_; 
v___x_305_ = ((lean_object*)(l_Lean_IR_tracePrefixOptionName));
lean_inc(v_cls_300_);
v___x_306_ = l_Lean_Name_append(v___x_305_, v_cls_300_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_logDeclsAux(v___x_306_, v_cls_300_, v_decl_301_, v_a_302_, v_a_303_);
v___y_307_ = _res.v0;
v___y_308_ = _res.v1;
}
lean_dec(v___x_306_);
struct lean_results_1 _res = {v___y_307_, v___y_308_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_logDecls___boxed(lean_object* v_cls_309_, lean_object* v_decl_310_, lean_object* v_a_311_, lean_object* v_a_312_, lean_object* v_a_313_){
_start:
{
lean_object* v_res_314_; 
{
struct lean_results_1 _res = l_Lean_IR_logDecls(v_cls_309_, v_decl_310_, v_a_311_, v_a_312_);
v_res_314_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_314_, 0, _res.v0);
}
lean_dec(v_a_312_);
lean_dec_ref(v_a_311_);
return v_res_314_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_logMessageIfAux___redArg(lean_object* v_inst_315_, lean_object* v_optName_316_, lean_object* v_a_317_, lean_object* v_a_318_, lean_object* v_a_319_){
_start:
{
lean_object* v___x_321_; uint8_t v___x_322_; 
v___x_321_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_318_);
v___x_322_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_isLogEnabledFor(v___x_321_, v_optName_316_);
lean_dec_ref(v___x_321_);
if (v___x_322_ == 0)
{
lean_object* v___x_323_; uint8_t v_tag_324_; 
lean_dec(v_a_317_);
lean_dec_ref(v_inst_315_);
v___x_323_ = lean_box(0);
v_tag_324_ = 0;
struct lean_results_1 _res = {v___x_323_, v_tag_324_};
return _res;
}
else
{
lean_object* v___x_325_; lean_object* v___x_326_; 
v___x_325_ = lean_apply_1(v_inst_315_, v_a_317_);
v___x_326_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_326_, 0, v___x_325_);
return l_Lean_IR_log(v___x_326_, v_a_318_, v_a_319_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_logMessageIfAux___redArg___boxed(lean_object* v_inst_329_, lean_object* v_optName_330_, lean_object* v_a_331_, lean_object* v_a_332_, lean_object* v_a_333_, lean_object* v_a_334_){
_start:
{
lean_object* v_res_335_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_logMessageIfAux___redArg(v_inst_329_, v_optName_330_, v_a_331_, v_a_332_, v_a_333_);
v_res_335_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_335_, 0, _res.v0);
}
lean_dec(v_a_333_);
lean_dec_ref(v_a_332_);
lean_dec(v_optName_330_);
return v_res_335_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_logMessageIfAux(lean_object* v_00_u03b1_336_, lean_object* v_inst_337_, lean_object* v_optName_338_, lean_object* v_a_339_, lean_object* v_a_340_, lean_object* v_a_341_){
_start:
{
return l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_logMessageIfAux___redArg(v_inst_337_, v_optName_338_, v_a_339_, v_a_340_, v_a_341_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_logMessageIfAux___boxed(lean_object* v_00_u03b1_345_, lean_object* v_inst_346_, lean_object* v_optName_347_, lean_object* v_a_348_, lean_object* v_a_349_, lean_object* v_a_350_, lean_object* v_a_351_){
_start:
{
lean_object* v_res_352_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_logMessageIfAux(v_00_u03b1_345_, v_inst_346_, v_optName_347_, v_a_348_, v_a_349_, v_a_350_);
v_res_352_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_352_, 0, _res.v0);
}
lean_dec(v_a_350_);
lean_dec_ref(v_a_349_);
lean_dec(v_optName_347_);
return v_res_352_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_logMessageIf___redArg(lean_object* v_inst_353_, lean_object* v_cls_354_, lean_object* v_a_355_, lean_object* v_a_356_, lean_object* v_a_357_){
_start:
{
lean_object* v___x_359_; lean_object* v___x_360_; lean_object* v___y_361_; uint8_t v___y_362_; 
v___x_359_ = ((lean_object*)(l_Lean_IR_tracePrefixOptionName));
v___x_360_ = l_Lean_Name_append(v___x_359_, v_cls_354_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_logMessageIfAux___redArg(v_inst_353_, v___x_360_, v_a_355_, v_a_356_, v_a_357_);
v___y_361_ = _res.v0;
v___y_362_ = _res.v1;
}
lean_dec(v___x_360_);
struct lean_results_1 _res = {v___y_361_, v___y_362_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_logMessageIf___redArg___boxed(lean_object* v_inst_363_, lean_object* v_cls_364_, lean_object* v_a_365_, lean_object* v_a_366_, lean_object* v_a_367_, lean_object* v_a_368_){
_start:
{
lean_object* v_res_369_; 
{
struct lean_results_1 _res = l_Lean_IR_logMessageIf___redArg(v_inst_363_, v_cls_364_, v_a_365_, v_a_366_, v_a_367_);
v_res_369_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_369_, 0, _res.v0);
}
lean_dec(v_a_367_);
lean_dec_ref(v_a_366_);
return v_res_369_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_logMessageIf(lean_object* v_00_u03b1_370_, lean_object* v_inst_371_, lean_object* v_cls_372_, lean_object* v_a_373_, lean_object* v_a_374_, lean_object* v_a_375_){
_start:
{
lean_object* v___x_377_; lean_object* v___x_378_; lean_object* v___y_379_; uint8_t v___y_380_; 
v___x_377_ = ((lean_object*)(l_Lean_IR_tracePrefixOptionName));
v___x_378_ = l_Lean_Name_append(v___x_377_, v_cls_372_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_logMessageIfAux___redArg(v_inst_371_, v___x_378_, v_a_373_, v_a_374_, v_a_375_);
v___y_379_ = _res.v0;
v___y_380_ = _res.v1;
}
lean_dec(v___x_378_);
struct lean_results_1 _res = {v___y_379_, v___y_380_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_logMessageIf___boxed(lean_object* v_00_u03b1_381_, lean_object* v_inst_382_, lean_object* v_cls_383_, lean_object* v_a_384_, lean_object* v_a_385_, lean_object* v_a_386_, lean_object* v_a_387_){
_start:
{
lean_object* v_res_388_; 
{
struct lean_results_1 _res = l_Lean_IR_logMessageIf(v_00_u03b1_381_, v_inst_382_, v_cls_383_, v_a_384_, v_a_385_, v_a_386_);
v_res_388_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_388_, 0, _res.v0);
}
lean_dec(v_a_386_);
lean_dec_ref(v_a_385_);
return v_res_388_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_logMessage___redArg(lean_object* v_inst_389_, lean_object* v_a_390_, lean_object* v_a_391_, lean_object* v_a_392_){
_start:
{
lean_object* v___x_394_; 
v___x_394_ = ((lean_object*)(l_Lean_IR_tracePrefixOptionName));
return l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_logMessageIfAux___redArg(v_inst_389_, v___x_394_, v_a_390_, v_a_391_, v_a_392_);
}
}
LEAN_EXPORT lean_object* l_Lean_IR_logMessage___redArg___boxed(lean_object* v_inst_397_, lean_object* v_a_398_, lean_object* v_a_399_, lean_object* v_a_400_, lean_object* v_a_401_){
_start:
{
lean_object* v_res_402_; 
{
struct lean_results_1 _res = l_Lean_IR_logMessage___redArg(v_inst_397_, v_a_398_, v_a_399_, v_a_400_);
v_res_402_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_402_, 0, _res.v0);
}
lean_dec(v_a_400_);
lean_dec_ref(v_a_399_);
return v_res_402_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_logMessage(lean_object* v_00_u03b1_403_, lean_object* v_inst_404_, lean_object* v_a_405_, lean_object* v_a_406_, lean_object* v_a_407_){
_start:
{
lean_object* v___x_409_; 
v___x_409_ = ((lean_object*)(l_Lean_IR_tracePrefixOptionName));
return l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_logMessageIfAux___redArg(v_inst_404_, v___x_409_, v_a_405_, v_a_406_, v_a_407_);
}
}
LEAN_EXPORT lean_object* l_Lean_IR_logMessage___boxed(lean_object* v_00_u03b1_412_, lean_object* v_inst_413_, lean_object* v_a_414_, lean_object* v_a_415_, lean_object* v_a_416_, lean_object* v_a_417_){
_start:
{
lean_object* v_res_418_; 
{
struct lean_results_1 _res = l_Lean_IR_logMessage(v_00_u03b1_412_, v_inst_413_, v_a_414_, v_a_415_, v_a_416_);
v_res_418_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_418_, 0, _res.v0);
}
lean_dec(v_a_416_);
lean_dec_ref(v_a_415_);
return v_res_418_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_declLt(lean_object* v_a_419_, lean_object* v_b_420_){
_start:
{
lean_object* v___y_422_; lean_object* v_f_425_; 
v_f_425_ = lean_ctor_get(v_a_419_, 0);
v___y_422_ = v_f_425_;
goto v___jp_421_;
v___jp_421_:
{
lean_object* v_f_423_; uint8_t v___x_424_; 
v_f_423_ = lean_ctor_get(v_b_420_, 0);
v___x_424_ = l_Lean_Name_quickLt(v___y_422_, v_f_423_);
return v___x_424_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_declLt___boxed(lean_object* v_a_426_, lean_object* v_b_427_){
_start:
{
uint8_t v_res_428_; lean_object* v_r_429_; 
v_res_428_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_declLt(v_a_426_, v_b_427_);
lean_dec_ref(v_b_427_);
lean_dec_ref(v_a_426_);
v_r_429_ = lean_box(v_res_428_);
return v_r_429_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_sortDecls(lean_object* v_decls_431_){
_start:
{
lean_object* v___x_432_; lean_object* v___x_433_; uint8_t v___x_434_; 
v___x_432_ = lean_array_get_size(v_decls_431_);
v___x_433_ = lean_unsigned_to_nat(0u);
v___x_434_ = lean_nat_dec_eq(v___x_432_, v___x_433_);
if (v___x_434_ == 0)
{
lean_object* v___x_435_; lean_object* v___y_437_; lean_object* v___y_438_; lean_object* v___x_446_; lean_object* v___x_447_; lean_object* v___y_449_; uint8_t v___x_451_; 
v___x_435_ = ((lean_object*)(l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_sortDecls___closed__0));
v___x_446_ = lean_unsigned_to_nat(1u);
v___x_447_ = lean_nat_sub(v___x_432_, v___x_446_);
v___x_451_ = lean_nat_dec_le(v___x_433_, v___x_447_);
if (v___x_451_ == 0)
{
lean_inc(v___x_447_);
v___y_449_ = v___x_447_;
goto v___jp_448_;
}
else
{
v___y_449_ = v___x_433_;
goto v___jp_448_;
}
v___jp_436_:
{
size_t v___x_439_; lean_object* v___x_440_; uint8_t v___x_441_; 
v___x_439_ = lean_usize_of_nat(v___x_432_);
v___x_440_ = lean_usize_to_nat(v___x_439_);
v___x_441_ = lean_nat_dec_eq(v___x_440_, v___x_432_);
lean_dec(v___x_440_);
if (v___x_441_ == 0)
{
lean_object* v___x_442_; 
v___x_442_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___x_435_, v___x_432_, v_decls_431_, v___y_437_, v___y_438_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_438_);
return v___x_442_;
}
else
{
size_t v_lo_443_; size_t v_hi_444_; lean_object* v___x_445_; 
v_lo_443_ = lean_usize_of_nat(v___y_437_);
lean_dec(v___y_437_);
v_hi_444_ = lean_usize_of_nat(v___y_438_);
lean_dec(v___y_438_);
v___x_445_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort(lean_box(0), v___x_435_, v___x_432_, v_decls_431_, v_lo_443_, v_hi_444_, v_lo_443_, v_lo_443_, lean_box(0), lean_box(0), lean_box(0), lean_box(0));
return v___x_445_;
}
}
v___jp_448_:
{
uint8_t v___x_450_; 
v___x_450_ = lean_nat_dec_le(v___y_449_, v___x_447_);
if (v___x_450_ == 0)
{
lean_dec(v___x_447_);
lean_inc(v___y_449_);
v___y_437_ = v___y_449_;
v___y_438_ = v___y_449_;
goto v___jp_436_;
}
else
{
v___y_437_ = v___y_449_;
v___y_438_ = v___x_447_;
goto v___jp_436_;
}
}
}
else
{
return v_decls_431_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findAtSorted_x3f(lean_object* v_decls_453_, lean_object* v_declName_454_){
_start:
{
lean_object* v___x_455_; lean_object* v___x_456_; 
v___x_455_ = ((lean_object*)(l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findAtSorted_x3f___closed__0));
v___x_456_ = l_Lean_findSortedByNameCore_x3f___redArg(v___x_455_, v_decls_453_, v_declName_454_);
return v___x_456_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findAtSorted_x3f___boxed(lean_object* v_decls_457_, lean_object* v_declName_458_){
_start:
{
lean_object* v_res_459_; 
v_res_459_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findAtSorted_x3f(v_decls_457_, v_declName_458_);
lean_dec(v_declName_458_);
lean_dec_ref(v_decls_457_);
return v_res_459_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__0_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(lean_object* v___y_460_, lean_object* v___y_461_){
_start:
{
lean_object* v___y_463_; lean_object* v_f_466_; 
v_f_466_ = lean_ctor_get(v___y_460_, 0);
v___y_463_ = v_f_466_;
goto v___jp_462_;
v___jp_462_:
{
lean_object* v_f_464_; uint8_t v___x_465_; 
v_f_464_ = lean_ctor_get(v___y_461_, 0);
v___x_465_ = l_Lean_Name_quickLt(v___y_463_, v_f_464_);
return v___x_465_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__0_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2____boxed(lean_object* v___y_467_, lean_object* v___y_468_){
_start:
{
uint8_t v_res_469_; lean_object* v_r_470_; 
v_res_469_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__0_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(v___y_467_, v___y_468_);
lean_dec_ref(v___y_468_);
lean_dec_ref(v___y_467_);
v_r_470_ = lean_box(v_res_469_);
return v_r_470_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0_spec__0(lean_object* v_env_477_, lean_object* v_as_478_, size_t v_i_479_, size_t v_stop_480_, lean_object* v_b_481_){
_start:
{
lean_object* v___y_483_; lean_object* v___y_488_; lean_object* v___y_489_; lean_object* v___y_490_; uint8_t v___x_494_; 
v___x_494_ = lean_usize_dec_eq(v_i_479_, v_stop_480_);
if (v___x_494_ == 0)
{
lean_object* v___x_495_; lean_object* v___y_511_; lean_object* v_f_519_; 
v___x_495_ = lean_array_uget_borrowed(v_as_478_, v_i_479_);
v_f_519_ = lean_ctor_get(v___x_495_, 0);
lean_inc(v_f_519_);
v___y_511_ = v_f_519_;
goto v___jp_510_;
v___jp_496_:
{
if (lean_obj_tag(v___x_495_) == 0)
{
lean_object* v_f_497_; lean_object* v_xs_498_; lean_object* v_type_499_; lean_object* v___x_500_; 
v_f_497_ = lean_ctor_get(v___x_495_, 0);
v_xs_498_ = lean_ctor_get(v___x_495_, 1);
v_type_499_ = lean_ctor_get(v___x_495_, 2);
lean_inc(v_f_497_);
v___x_500_ = l_Lean_getExportNameFor_x3f(v_env_477_, v_f_497_);
if (lean_obj_tag(v___x_500_) == 1)
{
lean_object* v_val_501_; 
v_val_501_ = lean_ctor_get(v___x_500_, 0);
lean_inc(v_val_501_);
lean_dec_ref_known(v___x_500_, 1);
if (lean_obj_tag(v_val_501_) == 1)
{
lean_object* v_str_502_; lean_object* v___x_503_; lean_object* v___x_504_; lean_object* v___x_505_; lean_object* v___x_506_; lean_object* v___x_507_; lean_object* v___x_508_; 
v_str_502_ = lean_ctor_get(v_val_501_, 1);
lean_inc_ref(v_str_502_);
lean_dec_ref_known(v_val_501_, 2);
v___x_503_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0_spec__0___closed__2));
v___x_504_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_504_, 0, v___x_503_);
lean_ctor_set(v___x_504_, 1, v_str_502_);
v___x_505_ = lean_box(0);
v___x_506_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_506_, 0, v___x_504_);
lean_ctor_set(v___x_506_, 1, v___x_505_);
lean_inc(v_type_499_);
lean_inc_ref(v_xs_498_);
lean_inc(v_f_497_);
v___x_507_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_507_, 0, v_f_497_);
lean_ctor_set(v___x_507_, 1, v_xs_498_);
lean_ctor_set(v___x_507_, 2, v_type_499_);
lean_ctor_set(v___x_507_, 3, v___x_506_);
v___x_508_ = lean_array_push(v_b_481_, v___x_507_);
v___y_483_ = v___x_508_;
goto v___jp_482_;
}
else
{
lean_dec(v_val_501_);
lean_inc(v_type_499_);
lean_inc_ref(v_xs_498_);
lean_inc(v_f_497_);
v___y_488_ = v_f_497_;
v___y_489_ = v_xs_498_;
v___y_490_ = v_type_499_;
goto v___jp_487_;
}
}
else
{
lean_dec(v___x_500_);
lean_inc(v_type_499_);
lean_inc_ref(v_xs_498_);
lean_inc(v_f_497_);
v___y_488_ = v_f_497_;
v___y_489_ = v_xs_498_;
v___y_490_ = v_type_499_;
goto v___jp_487_;
}
}
else
{
lean_object* v___x_509_; 
lean_inc(v___x_495_);
v___x_509_ = lean_array_push(v_b_481_, v___x_495_);
v___y_483_ = v___x_509_;
goto v___jp_482_;
}
}
v___jp_510_:
{
uint8_t v___x_512_; 
v___x_512_ = l_Lean_isDeclMeta(v_env_477_, v___y_511_);
if (v___x_512_ == 0)
{
uint8_t v___x_513_; 
v___x_513_ = l_Lean_Compiler_LCNF_isDeclPublic(v_env_477_, v___y_511_);
if (v___x_513_ == 0)
{
lean_dec(v___y_511_);
v___y_483_ = v_b_481_;
goto v___jp_482_;
}
else
{
uint8_t v___x_514_; 
v___x_514_ = l_Lean_Compiler_LCNF_isBoxedName(v___y_511_);
if (v___x_514_ == 0)
{
lean_dec(v___y_511_);
goto v___jp_496_;
}
else
{
lean_object* v___x_515_; uint8_t v___x_516_; 
v___x_515_ = l_Lean_Name_getPrefix(v___y_511_);
lean_dec(v___y_511_);
v___x_516_ = l_Lean_isExtern(v_env_477_, v___x_515_);
if (v___x_516_ == 0)
{
goto v___jp_496_;
}
else
{
lean_object* v___x_517_; 
lean_inc(v___x_495_);
v___x_517_ = lean_array_push(v_b_481_, v___x_495_);
v___y_483_ = v___x_517_;
goto v___jp_482_;
}
}
}
}
else
{
lean_object* v___x_518_; 
lean_dec(v___y_511_);
lean_inc(v___x_495_);
v___x_518_ = lean_array_push(v_b_481_, v___x_495_);
v___y_483_ = v___x_518_;
goto v___jp_482_;
}
}
}
else
{
return v_b_481_;
}
v___jp_482_:
{
size_t v___x_484_; size_t v___x_485_; 
v___x_484_ = ((size_t)1ULL);
v___x_485_ = lean_usize_add(v_i_479_, v___x_484_);
v_i_479_ = v___x_485_;
v_b_481_ = v___y_483_;
goto _start;
}
v___jp_487_:
{
lean_object* v___x_491_; lean_object* v___x_492_; lean_object* v___x_493_; 
v___x_491_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0_spec__0___closed__0));
v___x_492_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_492_, 0, v___y_488_);
lean_ctor_set(v___x_492_, 1, v___y_489_);
lean_ctor_set(v___x_492_, 2, v___y_490_);
lean_ctor_set(v___x_492_, 3, v___x_491_);
v___x_493_ = lean_array_push(v_b_481_, v___x_492_);
v___y_483_ = v___x_493_;
goto v___jp_482_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object* v_env_520_, lean_object* v_as_521_, lean_object* v_i_522_, lean_object* v_stop_523_, lean_object* v_b_524_){
_start:
{
size_t v_i_boxed_525_; size_t v_stop_boxed_526_; lean_object* v_res_527_; 
v_i_boxed_525_ = lean_unbox_usize(v_i_522_);
lean_dec(v_i_522_);
v_stop_boxed_526_ = lean_unbox_usize(v_stop_523_);
lean_dec(v_stop_523_);
v_res_527_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0_spec__0(v_env_520_, v_as_521_, v_i_boxed_525_, v_stop_boxed_526_, v_b_524_);
lean_dec_ref(v_as_521_);
lean_dec_ref(v_env_520_);
return v_res_527_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0(lean_object* v_env_530_, lean_object* v_as_531_, lean_object* v_start_532_, lean_object* v_stop_533_){
_start:
{
lean_object* v___x_534_; uint8_t v___x_535_; 
v___x_534_ = ((lean_object*)(l_Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0___closed__0));
v___x_535_ = lean_nat_dec_lt(v_start_532_, v_stop_533_);
if (v___x_535_ == 0)
{
return v___x_534_;
}
else
{
lean_object* v___x_536_; uint8_t v___x_537_; 
v___x_536_ = lean_array_get_size(v_as_531_);
v___x_537_ = lean_nat_dec_le(v_stop_533_, v___x_536_);
if (v___x_537_ == 0)
{
uint8_t v___x_538_; 
v___x_538_ = lean_nat_dec_lt(v_start_532_, v___x_536_);
if (v___x_538_ == 0)
{
return v___x_534_;
}
else
{
size_t v___x_539_; size_t v___x_540_; lean_object* v___x_541_; 
v___x_539_ = lean_usize_of_nat(v_start_532_);
v___x_540_ = lean_usize_of_nat(v___x_536_);
v___x_541_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0_spec__0(v_env_530_, v_as_531_, v___x_539_, v___x_540_, v___x_534_);
return v___x_541_;
}
}
else
{
size_t v___x_542_; size_t v___x_543_; lean_object* v___x_544_; 
v___x_542_ = lean_usize_of_nat(v_start_532_);
v___x_543_ = lean_usize_of_nat(v_stop_533_);
v___x_544_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0_spec__0(v_env_530_, v_as_531_, v___x_542_, v___x_543_, v___x_534_);
return v___x_544_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0___boxed(lean_object* v_env_545_, lean_object* v_as_546_, lean_object* v_start_547_, lean_object* v_stop_548_){
_start:
{
lean_object* v_res_549_; 
v_res_549_ = l_Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0(v_env_545_, v_as_546_, v_start_547_, v_stop_548_);
lean_dec(v_stop_548_);
lean_dec(v_start_547_);
lean_dec_ref(v_as_546_);
lean_dec_ref(v_env_545_);
return v_res_549_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__1(lean_object* v_x_550_, lean_object* v_x_551_){
_start:
{
if (!lean_is_scalar(v_x_551_))
{
lean_object* v_head_552_; lean_object* v_tail_553_; lean_object* v___x_554_; 
v_head_552_ = lean_ctor_get(v_x_551_, 0);
lean_inc(v_head_552_);
v_tail_553_ = lean_ctor_get(v_x_551_, 1);
lean_inc(v_tail_553_);
lean_dec_ref_known(v_x_551_, 2);
v___x_554_ = lean_array_push(v_x_550_, v_head_552_);
v_x_550_ = v___x_554_;
v_x_551_ = v_tail_553_;
goto _start;
}
else
{
return v_x_550_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2___redArg(lean_object* v_as_556_, size_t v_lo_557_, size_t v_hi_558_, size_t v_i_559_, size_t v_k_560_){
_start:
{
uint8_t v___x_561_; 
v___x_561_ = lean_usize_dec_lt(v_k_560_, v_hi_558_);
if (v___x_561_ == 0)
{
uint8_t v___x_562_; 
v___x_562_ = lean_usize_dec_eq(v_lo_557_, v_hi_558_);
if (v___x_562_ == 0)
{
lean_object* v_as_563_; uint8_t v___x_564_; 
v_as_563_ = lean_array_uswap(v_as_556_, v_i_559_, v_hi_558_);
v___x_564_ = lean_usize_dec_le(v_hi_558_, v_i_559_);
if (v___x_564_ == 0)
{
lean_object* v___x_565_; size_t v___x_566_; size_t v___x_567_; 
v___x_565_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2___redArg(v_as_563_, v_lo_557_, v_i_559_, v_lo_557_, v_lo_557_);
v___x_566_ = ((size_t)1ULL);
v___x_567_ = lean_usize_add(v_i_559_, v___x_566_);
v_as_556_ = v___x_565_;
v_lo_557_ = v___x_567_;
v_i_559_ = v___x_567_;
v_k_560_ = v___x_567_;
goto _start;
}
else
{
return v_as_563_;
}
}
else
{
return v_as_556_;
}
}
else
{
lean_object* v___y_570_; uint8_t v___x_582_; 
v___x_582_ = lean_usize_dec_eq(v_k_560_, v_lo_557_);
if (v___x_582_ == 0)
{
v___y_570_ = v_as_556_;
goto v___jp_569_;
}
else
{
size_t v___x_583_; size_t v___x_584_; size_t v___x_585_; size_t v_mid_586_; lean_object* v___y_588_; lean_object* v___y_594_; lean_object* v___x_599_; lean_object* v___x_600_; uint8_t v___x_601_; 
v___x_583_ = lean_usize_sub(v_hi_558_, v_lo_557_);
v___x_584_ = ((size_t)1ULL);
v___x_585_ = lean_usize_shift_right(v___x_583_, v___x_584_);
v_mid_586_ = lean_usize_add(v_lo_557_, v___x_585_);
v___x_599_ = lean_array_uget_borrowed(v_as_556_, v_mid_586_);
v___x_600_ = lean_array_uget_borrowed(v_as_556_, v_lo_557_);
v___x_601_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__0_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(v___x_599_, v___x_600_);
if (v___x_601_ == 0)
{
v___y_594_ = v_as_556_;
goto v___jp_593_;
}
else
{
lean_object* v___x_602_; 
v___x_602_ = lean_array_uswap(v_as_556_, v_lo_557_, v_mid_586_);
v___y_594_ = v___x_602_;
goto v___jp_593_;
}
v___jp_587_:
{
lean_object* v___x_589_; lean_object* v___x_590_; uint8_t v___x_591_; 
v___x_589_ = lean_array_uget_borrowed(v___y_588_, v_mid_586_);
v___x_590_ = lean_array_uget_borrowed(v___y_588_, v_hi_558_);
v___x_591_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__0_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(v___x_589_, v___x_590_);
if (v___x_591_ == 0)
{
v___y_570_ = v___y_588_;
goto v___jp_569_;
}
else
{
lean_object* v___x_592_; 
v___x_592_ = lean_array_uswap(v___y_588_, v_mid_586_, v_hi_558_);
v___y_570_ = v___x_592_;
goto v___jp_569_;
}
}
v___jp_593_:
{
lean_object* v___x_595_; lean_object* v___x_596_; uint8_t v___x_597_; 
v___x_595_ = lean_array_uget_borrowed(v___y_594_, v_hi_558_);
v___x_596_ = lean_array_uget_borrowed(v___y_594_, v_lo_557_);
v___x_597_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__0_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(v___x_595_, v___x_596_);
if (v___x_597_ == 0)
{
v___y_588_ = v___y_594_;
goto v___jp_587_;
}
else
{
lean_object* v___x_598_; 
v___x_598_ = lean_array_uswap(v___y_594_, v_lo_557_, v_hi_558_);
v___y_588_ = v___x_598_;
goto v___jp_587_;
}
}
}
v___jp_569_:
{
lean_object* v___x_571_; lean_object* v___x_572_; uint8_t v___x_573_; 
v___x_571_ = lean_array_uget_borrowed(v___y_570_, v_k_560_);
v___x_572_ = lean_array_uget_borrowed(v___y_570_, v_hi_558_);
v___x_573_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__0_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(v___x_571_, v___x_572_);
if (v___x_573_ == 0)
{
size_t v___x_574_; size_t v___x_575_; 
v___x_574_ = ((size_t)1ULL);
v___x_575_ = lean_usize_add(v_k_560_, v___x_574_);
v_as_556_ = v___y_570_;
v_k_560_ = v___x_575_;
goto _start;
}
else
{
lean_object* v___x_577_; size_t v___x_578_; size_t v___x_579_; size_t v___x_580_; 
v___x_577_ = lean_array_uswap(v___y_570_, v_i_559_, v_k_560_);
v___x_578_ = ((size_t)1ULL);
v___x_579_ = lean_usize_add(v_i_559_, v___x_578_);
v___x_580_ = lean_usize_add(v_k_560_, v___x_578_);
v_as_556_ = v___x_577_;
v_i_559_ = v___x_579_;
v_k_560_ = v___x_580_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2___redArg___boxed(lean_object* v_as_603_, lean_object* v_lo_604_, lean_object* v_hi_605_, lean_object* v_i_606_, lean_object* v_k_607_){
_start:
{
size_t v_lo_boxed_608_; size_t v_hi_boxed_609_; size_t v_i_boxed_610_; size_t v_k_boxed_611_; lean_object* v_res_612_; 
v_lo_boxed_608_ = lean_unbox_usize(v_lo_604_);
lean_dec(v_lo_604_);
v_hi_boxed_609_ = lean_unbox_usize(v_hi_605_);
lean_dec(v_hi_605_);
v_i_boxed_610_ = lean_unbox_usize(v_i_606_);
lean_dec(v_i_606_);
v_k_boxed_611_ = lean_unbox_usize(v_k_607_);
lean_dec(v_k_607_);
v_res_612_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2___redArg(v_as_603_, v_lo_boxed_608_, v_hi_boxed_609_, v_i_boxed_610_, v_k_boxed_611_);
return v_res_612_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__1_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(lean_object* v___f_613_, lean_object* v_env_614_, lean_object* v_s_615_, lean_object* v_entries_616_){
_start:
{
lean_object* v___y_618_; lean_object* v___x_626_; lean_object* v___x_627_; lean_object* v_decls_628_; lean_object* v___x_629_; lean_object* v___y_631_; lean_object* v___y_632_; uint8_t v___x_640_; 
v___x_626_ = lean_unsigned_to_nat(0u);
v___x_627_ = ((lean_object*)(l_Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0___closed__0));
v_decls_628_ = l_List_foldl___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__1(v___x_627_, v_entries_616_);
v___x_629_ = lean_array_get_size(v_decls_628_);
v___x_640_ = lean_nat_dec_eq(v___x_629_, v___x_626_);
if (v___x_640_ == 0)
{
lean_object* v___x_641_; lean_object* v___x_642_; lean_object* v___y_644_; uint8_t v___x_646_; 
v___x_641_ = lean_unsigned_to_nat(1u);
v___x_642_ = lean_nat_sub(v___x_629_, v___x_641_);
v___x_646_ = lean_nat_dec_le(v___x_626_, v___x_642_);
if (v___x_646_ == 0)
{
lean_inc(v___x_642_);
v___y_644_ = v___x_642_;
goto v___jp_643_;
}
else
{
v___y_644_ = v___x_626_;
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
v___y_631_ = v___y_644_;
v___y_632_ = v___y_644_;
goto v___jp_630_;
}
else
{
v___y_631_ = v___y_644_;
v___y_632_ = v___x_642_;
goto v___jp_630_;
}
}
}
else
{
lean_dec_ref(v___f_613_);
v___y_618_ = v_decls_628_;
goto v___jp_617_;
}
v___jp_617_:
{
lean_object* v___x_619_; uint8_t v_isModule_620_; 
v___x_619_ = l_Lean_Environment_header(v_env_614_);
v_isModule_620_ = lean_ctor_get_uint8(v___x_619_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_619_);
if (v_isModule_620_ == 0)
{
lean_object* v___x_621_; 
lean_inc_ref_n(v___y_618_, 2);
v___x_621_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_621_, 0, v___y_618_);
lean_ctor_set(v___x_621_, 1, v___y_618_);
lean_ctor_set(v___x_621_, 2, v___y_618_);
return v___x_621_;
}
else
{
lean_object* v___x_622_; lean_object* v___x_623_; lean_object* v___x_624_; lean_object* v___x_625_; 
v___x_622_ = lean_unsigned_to_nat(0u);
v___x_623_ = lean_array_get_size(v___y_618_);
v___x_624_ = l_Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0(v_env_614_, v___y_618_, v___x_622_, v___x_623_);
lean_dec_ref(v___y_618_);
lean_inc_ref_n(v___x_624_, 2);
v___x_625_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_625_, 0, v___x_624_);
lean_ctor_set(v___x_625_, 1, v___x_624_);
lean_ctor_set(v___x_625_, 2, v___x_624_);
return v___x_625_;
}
}
v___jp_630_:
{
size_t v___x_633_; lean_object* v___x_634_; uint8_t v___x_635_; 
v___x_633_ = lean_usize_of_nat(v___x_629_);
v___x_634_ = lean_usize_to_nat(v___x_633_);
v___x_635_ = lean_nat_dec_eq(v___x_634_, v___x_629_);
lean_dec(v___x_634_);
if (v___x_635_ == 0)
{
lean_object* v___x_636_; 
v___x_636_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_613_, v___x_629_, v_decls_628_, v___y_631_, v___y_632_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_632_);
v___y_618_ = v___x_636_;
goto v___jp_617_;
}
else
{
size_t v_lo_637_; size_t v_hi_638_; lean_object* v___x_639_; 
lean_dec_ref(v___f_613_);
v_lo_637_ = lean_usize_of_nat(v___y_631_);
lean_dec(v___y_631_);
v_hi_638_ = lean_usize_of_nat(v___y_632_);
lean_dec(v___y_632_);
v___x_639_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2___redArg(v_decls_628_, v_lo_637_, v_hi_638_, v_lo_637_, v_lo_637_);
v___y_618_ = v___x_639_;
goto v___jp_617_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__1_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2____boxed(lean_object* v___f_647_, lean_object* v_env_648_, lean_object* v_s_649_, lean_object* v_entries_650_){
_start:
{
lean_object* v_res_651_; 
v_res_651_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__1_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(v___f_647_, v_env_648_, v_s_649_, v_entries_650_);
lean_dec_ref(v_s_649_);
lean_dec_ref(v_env_648_);
return v_res_651_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__2_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(lean_object* v_es_652_){
_start:
{
lean_object* v___x_653_; 
v___x_653_ = lean_array_mk(v_es_652_);
return v___x_653_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__4_spec__5___redArg(lean_object* v_keys_654_, lean_object* v_k_655_, uint8_t v_miss_656_, size_t v_i_657_){
_start:
{
size_t v___x_658_; uint8_t v___x_659_; 
v___x_658_ = lean_array_size(v_keys_654_);
v___x_659_ = lean_usize_dec_lt(v_i_657_, v___x_658_);
if (v___x_659_ == 0)
{
return v_miss_656_;
}
else
{
lean_object* v_key_660_; uint8_t v___x_661_; 
v_key_660_ = lean_array_uget_borrowed(v_keys_654_, v_i_657_);
v___x_661_ = lean_name_eq(v_k_655_, v_key_660_);
if (v___x_661_ == 0)
{
size_t v___x_662_; size_t v___x_663_; 
v___x_662_ = ((size_t)1ULL);
v___x_663_ = lean_usize_add(v_i_657_, v___x_662_);
v_i_657_ = v___x_663_;
goto _start;
}
else
{
return v___x_661_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__4_spec__5___redArg___boxed(lean_object* v_keys_665_, lean_object* v_k_666_, lean_object* v_miss_667_, lean_object* v_i_668_){
_start:
{
uint8_t v_miss_boxed_669_; size_t v_i_boxed_670_; uint8_t v_res_671_; lean_object* v_r_672_; 
v_miss_boxed_669_ = lean_unbox(v_miss_667_);
v_i_boxed_670_ = lean_unbox_usize(v_i_668_);
lean_dec(v_i_668_);
v_res_671_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__4_spec__5___redArg(v_keys_665_, v_k_666_, v_miss_boxed_669_, v_i_boxed_670_);
lean_dec(v_k_666_);
lean_dec_ref(v_keys_665_);
v_r_672_ = lean_box(v_res_671_);
return v_r_672_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__4___redArg(lean_object* v_x_673_, size_t v_x_674_, lean_object* v_x_675_){
_start:
{
if (lean_ptr_tag(v_x_673_) == 0)
{
lean_object* v_es_676_; lean_object* v___x_677_; size_t v___x_678_; size_t v___x_679_; lean_object* v_j_680_; lean_object* v___x_681_; 
v_es_676_ = lean_ctor_get(v_x_673_, 0);
v___x_677_ = lean_box(2);
v___x_678_ = ((size_t)31ULL);
v___x_679_ = lean_usize_land(v_x_674_, v___x_678_);
v_j_680_ = lean_usize_to_nat(v___x_679_);
v___x_681_ = lean_array_get_borrowed(v___x_677_, v_es_676_, v_j_680_);
lean_dec(v_j_680_);
switch(lean_obj_tag(v___x_681_))
{
case 0:
{
lean_object* v_key_682_; uint8_t v___x_683_; 
v_key_682_ = lean_ctor_get(v___x_681_, 0);
v___x_683_ = lean_name_eq(v_x_675_, v_key_682_);
return v___x_683_;
}
case 1:
{
lean_object* v_node_684_; size_t v___x_685_; size_t v___x_686_; 
v_node_684_ = lean_ctor_get(v___x_681_, 0);
v___x_685_ = ((size_t)5ULL);
v___x_686_ = lean_usize_shift_right(v_x_674_, v___x_685_);
v_x_673_ = v_node_684_;
v_x_674_ = v___x_686_;
goto _start;
}
case 2:
{
uint8_t v___x_688_; 
v___x_688_ = 0;
return v___x_688_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_689_; uint8_t v___x_690_; size_t v_i_691_; uint8_t v___x_692_; 
v_ks_689_ = lean_ctor_get(v_x_673_, 0);
v___x_690_ = 0;
v_i_691_ = ((size_t)0ULL);
v___x_692_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__4_spec__5___redArg(v_ks_689_, v_x_675_, v___x_690_, v_i_691_);
return v___x_692_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__4___redArg___boxed(lean_object* v_x_693_, lean_object* v_x_694_, lean_object* v_x_695_){
_start:
{
size_t v_x_1981__boxed_696_; uint8_t v_res_697_; lean_object* v_r_698_; 
v_x_1981__boxed_696_ = lean_unbox_usize(v_x_694_);
lean_dec(v_x_694_);
v_res_697_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__4___redArg(v_x_693_, v_x_1981__boxed_696_, v_x_695_);
lean_dec(v_x_695_);
lean_dec_ref(v_x_693_);
v_r_698_ = lean_box(v_res_697_);
return v_r_698_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3___redArg(lean_object* v_x_699_, lean_object* v_x_700_){
_start:
{
uint64_t v___y_702_; 
if (lean_obj_tag(v_x_700_) == 0)
{
uint64_t v___x_705_; 
v___x_705_ = 1723ULL;
v___y_702_ = v___x_705_;
goto v___jp_701_;
}
else
{
uint64_t v_hash_706_; 
v_hash_706_ = lean_ctor_get_uint64(v_x_700_, sizeof(void*)*2);
v___y_702_ = v_hash_706_;
goto v___jp_701_;
}
v___jp_701_:
{
size_t v___x_703_; uint8_t v___x_704_; 
v___x_703_ = lean_uint64_to_usize(v___y_702_);
v___x_704_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__4___redArg(v_x_699_, v___x_703_, v_x_700_);
return v___x_704_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3___redArg___boxed(lean_object* v_x_707_, lean_object* v_x_708_){
_start:
{
uint8_t v_res_709_; lean_object* v_r_710_; 
v_res_709_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3___redArg(v_x_707_, v_x_708_);
lean_dec(v_x_708_);
lean_dec_ref(v_x_707_);
v_r_710_ = lean_box(v_res_709_);
return v_r_710_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(lean_object* v_x1_711_, lean_object* v_x2_712_){
_start:
{
lean_object* v___y_714_; lean_object* v_f_718_; 
v_f_718_ = lean_ctor_get(v_x2_712_, 0);
v___y_714_ = v_f_718_;
goto v___jp_713_;
v___jp_713_:
{
uint8_t v___x_715_; 
v___x_715_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3___redArg(v_x1_711_, v___y_714_);
if (v___x_715_ == 0)
{
uint8_t v___x_716_; 
v___x_716_ = 1;
return v___x_716_;
}
else
{
uint8_t v___x_717_; 
v___x_717_ = 0;
return v___x_717_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2____boxed(lean_object* v_x1_719_, lean_object* v_x2_720_){
_start:
{
uint8_t v_res_721_; lean_object* v_r_722_; 
v_res_721_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(v_x1_719_, v_x2_720_);
lean_dec_ref(v_x2_720_);
lean_dec_ref(v_x1_719_);
v_r_722_ = lean_box(v_res_721_);
return v_r_722_;
}
}
static lean_object* _init_l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__4___closed__0_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_723_; lean_object* v___x_724_; 
v___x_723_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__0);
v___x_724_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_724_, 0, v___x_723_);
return v___x_724_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__4_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(lean_object* v_x_725_){
_start:
{
lean_object* v___x_726_; 
v___x_726_ = lean_obj_once(&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__4___closed__0_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_, &l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__4___closed__0_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__4___closed__0_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_);
return v___x_726_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__4_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2____boxed(lean_object* v_x_727_){
_start:
{
lean_object* v_res_728_; 
v_res_728_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__4_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(v_x_727_);
lean_dec_ref(v_x_727_);
return v_res_728_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6_spec__8_spec__9___redArg(lean_object* v_x_729_, lean_object* v_x_730_, lean_object* v_x_731_, lean_object* v_x_732_){
_start:
{
lean_object* v_ks_733_; lean_object* v_vs_734_; lean_object* v___x_736_; uint8_t v_isShared_737_; uint8_t v_isSharedCheck_758_; 
v_ks_733_ = lean_ctor_get(v_x_729_, 0);
v_vs_734_ = lean_ctor_get(v_x_729_, 1);
v_isSharedCheck_758_ = !lean_is_exclusive(v_x_729_);
if (v_isSharedCheck_758_ == 0)
{
v___x_736_ = v_x_729_;
v_isShared_737_ = v_isSharedCheck_758_;
goto v_resetjp_735_;
}
else
{
lean_inc(v_vs_734_);
lean_inc(v_ks_733_);
lean_dec(v_x_729_);
v___x_736_ = lean_box(0);
v_isShared_737_ = v_isSharedCheck_758_;
goto v_resetjp_735_;
}
v_resetjp_735_:
{
lean_object* v___x_738_; uint8_t v___x_739_; 
v___x_738_ = lean_array_get_size(v_ks_733_);
v___x_739_ = lean_nat_dec_lt(v_x_730_, v___x_738_);
if (v___x_739_ == 0)
{
lean_object* v___x_740_; lean_object* v___x_741_; lean_object* v___x_743_; 
lean_dec(v_x_730_);
v___x_740_ = lean_array_push(v_ks_733_, v_x_731_);
v___x_741_ = lean_array_push(v_vs_734_, v_x_732_);
if (v_isShared_737_ == 0)
{
lean_ctor_set(v___x_736_, 1, v___x_741_);
lean_ctor_set(v___x_736_, 0, v___x_740_);
v___x_743_ = v___x_736_;
goto v_reusejp_742_;
}
else
{
lean_object* v_reuseFailAlloc_744_; 
v_reuseFailAlloc_744_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_744_, 0, v___x_740_);
lean_ctor_set(v_reuseFailAlloc_744_, 1, v___x_741_);
v___x_743_ = v_reuseFailAlloc_744_;
goto v_reusejp_742_;
}
v_reusejp_742_:
{
return v___x_743_;
}
}
else
{
lean_object* v_k_x27_745_; uint8_t v___x_746_; 
v_k_x27_745_ = lean_array_fget_borrowed(v_ks_733_, v_x_730_);
v___x_746_ = lean_name_eq(v_x_731_, v_k_x27_745_);
if (v___x_746_ == 0)
{
lean_object* v___x_748_; 
if (v_isShared_737_ == 0)
{
v___x_748_ = v___x_736_;
goto v_reusejp_747_;
}
else
{
lean_object* v_reuseFailAlloc_752_; 
v_reuseFailAlloc_752_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_752_, 0, v_ks_733_);
lean_ctor_set(v_reuseFailAlloc_752_, 1, v_vs_734_);
v___x_748_ = v_reuseFailAlloc_752_;
goto v_reusejp_747_;
}
v_reusejp_747_:
{
lean_object* v___x_749_; lean_object* v___x_750_; 
v___x_749_ = lean_unsigned_to_nat(1u);
v___x_750_ = lean_nat_add(v_x_730_, v___x_749_);
lean_dec(v_x_730_);
v_x_729_ = v___x_748_;
v_x_730_ = v___x_750_;
goto _start;
}
}
else
{
lean_object* v___x_753_; lean_object* v___x_754_; lean_object* v___x_756_; 
v___x_753_ = lean_array_fset(v_ks_733_, v_x_730_, v_x_731_);
v___x_754_ = lean_array_fset(v_vs_734_, v_x_730_, v_x_732_);
lean_dec(v_x_730_);
if (v_isShared_737_ == 0)
{
lean_ctor_set(v___x_736_, 1, v___x_754_);
lean_ctor_set(v___x_736_, 0, v___x_753_);
v___x_756_ = v___x_736_;
goto v_reusejp_755_;
}
else
{
lean_object* v_reuseFailAlloc_757_; 
v_reuseFailAlloc_757_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_757_, 0, v___x_753_);
lean_ctor_set(v_reuseFailAlloc_757_, 1, v___x_754_);
v___x_756_ = v_reuseFailAlloc_757_;
goto v_reusejp_755_;
}
v_reusejp_755_:
{
return v___x_756_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6_spec__8___redArg(lean_object* v_n_759_, lean_object* v_k_760_, lean_object* v_v_761_){
_start:
{
lean_object* v___x_762_; lean_object* v___x_763_; 
v___x_762_ = lean_unsigned_to_nat(0u);
v___x_763_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6_spec__8_spec__9___redArg(v_n_759_, v___x_762_, v_k_760_, v_v_761_);
return v___x_763_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6___redArg___closed__0(void){
_start:
{
lean_object* v___x_764_; 
v___x_764_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_764_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6___redArg(lean_object* v_x_765_, size_t v_x_766_, size_t v_x_767_, lean_object* v_x_768_, lean_object* v_x_769_){
_start:
{
if (lean_ptr_tag(v_x_765_) == 0)
{
lean_object* v_es_770_; size_t v___x_771_; size_t v___x_772_; lean_object* v_j_773_; lean_object* v___x_774_; uint8_t v___x_775_; 
v_es_770_ = lean_ctor_get(v_x_765_, 0);
v___x_771_ = ((size_t)31ULL);
v___x_772_ = lean_usize_land(v_x_766_, v___x_771_);
v_j_773_ = lean_usize_to_nat(v___x_772_);
v___x_774_ = lean_array_get_size(v_es_770_);
v___x_775_ = lean_nat_dec_lt(v_j_773_, v___x_774_);
if (v___x_775_ == 0)
{
lean_dec(v_j_773_);
lean_dec(v_x_769_);
lean_dec(v_x_768_);
return v_x_765_;
}
else
{
lean_object* v___x_777_; uint8_t v_isShared_778_; uint8_t v_isSharedCheck_815_; 
lean_inc_ref(v_es_770_);
v_isSharedCheck_815_ = !lean_is_exclusive(v_x_765_);
if (v_isSharedCheck_815_ == 0)
{
lean_object* v_unused_816_; 
v_unused_816_ = lean_ctor_get(v_x_765_, 0);
lean_dec(v_unused_816_);
v___x_777_ = v_x_765_;
v_isShared_778_ = v_isSharedCheck_815_;
goto v_resetjp_776_;
}
else
{
lean_dec(v_x_765_);
v___x_777_ = lean_box(0);
v_isShared_778_ = v_isSharedCheck_815_;
goto v_resetjp_776_;
}
v_resetjp_776_:
{
lean_object* v_xs_779_; lean_object* v_v_780_; lean_object* v___x_781_; lean_object* v_xs_x27_782_; lean_object* v___y_784_; 
v_xs_779_ = lean_ensure_exclusive_array(v_es_770_);
v_v_780_ = lean_array_fget_borrowed(v_xs_779_, v_j_773_);
v___x_781_ = lean_box(0);
v_xs_x27_782_ = lean_array_fset_exclusive_no_dec(v_xs_779_, v_j_773_, v___x_781_);
switch(lean_obj_tag(v_v_780_))
{
case 0:
{
lean_object* v_key_789_; lean_object* v_val_790_; lean_object* v___x_792_; uint8_t v_isShared_793_; uint8_t v_isSharedCheck_800_; 
v_key_789_ = lean_ctor_get(v_v_780_, 0);
v_val_790_ = lean_ctor_get(v_v_780_, 1);
v_isSharedCheck_800_ = !lean_is_exclusive(v_v_780_);
if (v_isSharedCheck_800_ == 0)
{
v___x_792_ = v_v_780_;
v_isShared_793_ = v_isSharedCheck_800_;
goto v_resetjp_791_;
}
else
{
lean_inc(v_val_790_);
lean_inc(v_key_789_);
lean_dec(v_v_780_);
v___x_792_ = lean_box(0);
v_isShared_793_ = v_isSharedCheck_800_;
goto v_resetjp_791_;
}
v_resetjp_791_:
{
uint8_t v___x_794_; 
v___x_794_ = lean_name_eq(v_x_768_, v_key_789_);
if (v___x_794_ == 0)
{
lean_object* v___x_795_; lean_object* v___x_796_; 
lean_del_object(v___x_792_);
v___x_795_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_789_, v_val_790_, v_x_768_, v_x_769_);
v___x_796_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_796_, 0, v___x_795_);
v___y_784_ = v___x_796_;
goto v___jp_783_;
}
else
{
lean_object* v___x_798_; 
lean_dec(v_val_790_);
lean_dec(v_key_789_);
if (v_isShared_793_ == 0)
{
lean_ctor_set(v___x_792_, 1, v_x_769_);
lean_ctor_set(v___x_792_, 0, v_x_768_);
v___x_798_ = v___x_792_;
goto v_reusejp_797_;
}
else
{
lean_object* v_reuseFailAlloc_799_; 
v_reuseFailAlloc_799_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_799_, 0, v_x_768_);
lean_ctor_set(v_reuseFailAlloc_799_, 1, v_x_769_);
v___x_798_ = v_reuseFailAlloc_799_;
goto v_reusejp_797_;
}
v_reusejp_797_:
{
v___y_784_ = v___x_798_;
goto v___jp_783_;
}
}
}
}
case 1:
{
lean_object* v_node_801_; lean_object* v___x_803_; uint8_t v_isShared_804_; uint8_t v_isSharedCheck_813_; 
v_node_801_ = lean_ctor_get(v_v_780_, 0);
v_isSharedCheck_813_ = !lean_is_exclusive(v_v_780_);
if (v_isSharedCheck_813_ == 0)
{
v___x_803_ = v_v_780_;
v_isShared_804_ = v_isSharedCheck_813_;
goto v_resetjp_802_;
}
else
{
lean_inc(v_node_801_);
lean_dec(v_v_780_);
v___x_803_ = lean_box(0);
v_isShared_804_ = v_isSharedCheck_813_;
goto v_resetjp_802_;
}
v_resetjp_802_:
{
size_t v___x_805_; size_t v___x_806_; size_t v___x_807_; size_t v___x_808_; lean_object* v___x_809_; lean_object* v___x_811_; 
v___x_805_ = ((size_t)5ULL);
v___x_806_ = lean_usize_shift_right(v_x_766_, v___x_805_);
v___x_807_ = ((size_t)1ULL);
v___x_808_ = lean_usize_add(v_x_767_, v___x_807_);
v___x_809_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6___redArg(v_node_801_, v___x_806_, v___x_808_, v_x_768_, v_x_769_);
if (v_isShared_804_ == 0)
{
lean_ctor_set(v___x_803_, 0, v___x_809_);
v___x_811_ = v___x_803_;
goto v_reusejp_810_;
}
else
{
lean_object* v_reuseFailAlloc_812_; 
v_reuseFailAlloc_812_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_812_, 0, v___x_809_);
v___x_811_ = v_reuseFailAlloc_812_;
goto v_reusejp_810_;
}
v_reusejp_810_:
{
v___y_784_ = v___x_811_;
goto v___jp_783_;
}
}
}
case 2:
{
lean_object* v___x_814_; 
v___x_814_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_814_, 0, v_x_768_);
lean_ctor_set(v___x_814_, 1, v_x_769_);
v___y_784_ = v___x_814_;
goto v___jp_783_;
}
default: LEAN_UNREACHABLE();
}
v___jp_783_:
{
lean_object* v___x_785_; lean_object* v___x_787_; 
v___x_785_ = lean_array_fset(v_xs_x27_782_, v_j_773_, v___y_784_);
lean_dec(v_j_773_);
if (v_isShared_778_ == 0)
{
lean_ctor_set(v___x_777_, 0, v___x_785_);
v___x_787_ = v___x_777_;
goto v_reusejp_786_;
}
else
{
lean_object* v_reuseFailAlloc_788_; 
v_reuseFailAlloc_788_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_788_, 0, v___x_785_);
v___x_787_ = v_reuseFailAlloc_788_;
goto v_reusejp_786_;
}
v_reusejp_786_:
{
return v___x_787_;
}
}
}
}
}
else
{
lean_object* v_ks_817_; lean_object* v_vs_818_; lean_object* v___x_820_; uint8_t v_isShared_821_; uint8_t v_isSharedCheck_836_; 
v_ks_817_ = lean_ctor_get(v_x_765_, 0);
v_vs_818_ = lean_ctor_get(v_x_765_, 1);
v_isSharedCheck_836_ = !lean_is_exclusive(v_x_765_);
if (v_isSharedCheck_836_ == 0)
{
v___x_820_ = v_x_765_;
v_isShared_821_ = v_isSharedCheck_836_;
goto v_resetjp_819_;
}
else
{
lean_inc(v_vs_818_);
lean_inc(v_ks_817_);
lean_dec(v_x_765_);
v___x_820_ = lean_box(0);
v_isShared_821_ = v_isSharedCheck_836_;
goto v_resetjp_819_;
}
v_resetjp_819_:
{
lean_object* v___x_823_; 
if (v_isShared_821_ == 0)
{
v___x_823_ = v___x_820_;
goto v_reusejp_822_;
}
else
{
lean_object* v_reuseFailAlloc_835_; 
v_reuseFailAlloc_835_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_835_, 0, v_ks_817_);
lean_ctor_set(v_reuseFailAlloc_835_, 1, v_vs_818_);
v___x_823_ = v_reuseFailAlloc_835_;
goto v_reusejp_822_;
}
v_reusejp_822_:
{
lean_object* v_newNode_824_; size_t v___x_825_; uint8_t v___x_826_; 
v_newNode_824_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6_spec__8___redArg(v___x_823_, v_x_768_, v_x_769_);
v___x_825_ = ((size_t)7ULL);
v___x_826_ = lean_usize_dec_le(v___x_825_, v_x_767_);
if (v___x_826_ == 0)
{
lean_object* v___x_827_; lean_object* v___x_828_; uint8_t v___x_829_; 
v___x_827_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_824_);
v___x_828_ = lean_unsigned_to_nat(4u);
v___x_829_ = lean_nat_dec_lt(v___x_827_, v___x_828_);
lean_dec(v___x_827_);
if (v___x_829_ == 0)
{
lean_object* v_ks_830_; lean_object* v_vs_831_; lean_object* v___x_832_; lean_object* v___x_833_; lean_object* v___x_834_; 
v_ks_830_ = lean_ctor_get(v_newNode_824_, 0);
lean_inc_ref(v_ks_830_);
v_vs_831_ = lean_ctor_get(v_newNode_824_, 1);
lean_inc_ref(v_vs_831_);
lean_dec_ref(v_newNode_824_);
v___x_832_ = lean_unsigned_to_nat(0u);
v___x_833_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6___redArg___closed__0);
v___x_834_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6_spec__9___redArg(v_x_767_, v_ks_830_, v_vs_831_, v___x_832_, v___x_833_);
lean_dec_ref(v_vs_831_);
lean_dec_ref(v_ks_830_);
return v___x_834_;
}
else
{
return v_newNode_824_;
}
}
else
{
return v_newNode_824_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6_spec__9___redArg(size_t v_depth_837_, lean_object* v_keys_838_, lean_object* v_vals_839_, lean_object* v_i_840_, lean_object* v_entries_841_){
_start:
{
lean_object* v___x_842_; uint8_t v___x_843_; 
v___x_842_ = lean_array_get_size(v_keys_838_);
v___x_843_ = lean_nat_dec_lt(v_i_840_, v___x_842_);
if (v___x_843_ == 0)
{
lean_dec(v_i_840_);
return v_entries_841_;
}
else
{
lean_object* v_k_844_; lean_object* v_v_845_; uint64_t v___y_847_; 
v_k_844_ = lean_array_fget_borrowed(v_keys_838_, v_i_840_);
v_v_845_ = lean_array_fget_borrowed(v_vals_839_, v_i_840_);
if (lean_obj_tag(v_k_844_) == 0)
{
uint64_t v___x_858_; 
v___x_858_ = 1723ULL;
v___y_847_ = v___x_858_;
goto v___jp_846_;
}
else
{
uint64_t v_hash_859_; 
v_hash_859_ = lean_ctor_get_uint64(v_k_844_, sizeof(void*)*2);
v___y_847_ = v_hash_859_;
goto v___jp_846_;
}
v___jp_846_:
{
size_t v_h_848_; size_t v___x_849_; lean_object* v___x_850_; size_t v___x_851_; size_t v___x_852_; size_t v___x_853_; size_t v_h_854_; lean_object* v___x_855_; lean_object* v___x_856_; 
v_h_848_ = lean_uint64_to_usize(v___y_847_);
v___x_849_ = ((size_t)5ULL);
v___x_850_ = lean_unsigned_to_nat(1u);
v___x_851_ = ((size_t)1ULL);
v___x_852_ = lean_usize_sub(v_depth_837_, v___x_851_);
v___x_853_ = lean_usize_mul(v___x_849_, v___x_852_);
v_h_854_ = lean_usize_shift_right(v_h_848_, v___x_853_);
v___x_855_ = lean_nat_add(v_i_840_, v___x_850_);
lean_dec(v_i_840_);
lean_inc(v_v_845_);
lean_inc(v_k_844_);
v___x_856_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6___redArg(v_entries_841_, v_h_854_, v_depth_837_, v_k_844_, v_v_845_);
v_i_840_ = v___x_855_;
v_entries_841_ = v___x_856_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6_spec__9___redArg___boxed(lean_object* v_depth_860_, lean_object* v_keys_861_, lean_object* v_vals_862_, lean_object* v_i_863_, lean_object* v_entries_864_){
_start:
{
size_t v_depth_boxed_865_; lean_object* v_res_866_; 
v_depth_boxed_865_ = lean_unbox_usize(v_depth_860_);
lean_dec(v_depth_860_);
v_res_866_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6_spec__9___redArg(v_depth_boxed_865_, v_keys_861_, v_vals_862_, v_i_863_, v_entries_864_);
lean_dec_ref(v_vals_862_);
lean_dec_ref(v_keys_861_);
return v_res_866_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6___redArg___boxed(lean_object* v_x_867_, lean_object* v_x_868_, lean_object* v_x_869_, lean_object* v_x_870_, lean_object* v_x_871_){
_start:
{
size_t v_x_2154__boxed_872_; size_t v_x_2155__boxed_873_; lean_object* v_res_874_; 
v_x_2154__boxed_872_ = lean_unbox_usize(v_x_868_);
lean_dec(v_x_868_);
v_x_2155__boxed_873_ = lean_unbox_usize(v_x_869_);
lean_dec(v_x_869_);
v_res_874_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6___redArg(v_x_867_, v_x_2154__boxed_872_, v_x_2155__boxed_873_, v_x_870_, v_x_871_);
return v_res_874_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4___redArg(lean_object* v_x_875_, lean_object* v_x_876_, lean_object* v_x_877_){
_start:
{
uint64_t v___y_879_; 
if (lean_obj_tag(v_x_876_) == 0)
{
uint64_t v___x_883_; 
v___x_883_ = 1723ULL;
v___y_879_ = v___x_883_;
goto v___jp_878_;
}
else
{
uint64_t v_hash_884_; 
v_hash_884_ = lean_ctor_get_uint64(v_x_876_, sizeof(void*)*2);
v___y_879_ = v_hash_884_;
goto v___jp_878_;
}
v___jp_878_:
{
size_t v___x_880_; size_t v___x_881_; lean_object* v___x_882_; 
v___x_880_ = lean_uint64_to_usize(v___y_879_);
v___x_881_ = ((size_t)1ULL);
v___x_882_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6___redArg(v_x_875_, v___x_880_, v___x_881_, v_x_876_, v_x_877_);
return v___x_882_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__5_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(lean_object* v_s_885_, lean_object* v_d_886_){
_start:
{
lean_object* v_f_887_; lean_object* v___x_888_; 
v_f_887_ = lean_ctor_get(v_d_886_, 0);
lean_inc(v_f_887_);
v___x_888_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4___redArg(v_s_885_, v_f_887_, v_d_886_);
return v___x_888_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_919_; 
v___x_919_ = ((lean_object*)(l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__12_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_));
return l_Lean_registerSimplePersistentEnvExtension___redArg(v___x_919_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2____boxed(lean_object* v_a_922_){
_start:
{
lean_object* v_res_923_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_();
v_res_923_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_923_, 0, _res.v0);
}
return v_res_923_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2(lean_object* v_n_924_, lean_object* v_as_925_, size_t v_lo_926_, size_t v_hi_927_, size_t v_i_928_, size_t v_k_929_, lean_object* v_hli_930_, lean_object* v_hik_931_, lean_object* v_hkh_932_, lean_object* v_hhn_933_){
_start:
{
lean_object* v___x_934_; 
v___x_934_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2___redArg(v_as_925_, v_lo_926_, v_hi_927_, v_i_928_, v_k_929_);
return v___x_934_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2___boxed(lean_object* v_n_935_, lean_object* v_as_936_, lean_object* v_lo_937_, lean_object* v_hi_938_, lean_object* v_i_939_, lean_object* v_k_940_, lean_object* v_hli_941_, lean_object* v_hik_942_, lean_object* v_hkh_943_, lean_object* v_hhn_944_){
_start:
{
size_t v_lo_boxed_945_; size_t v_hi_boxed_946_; size_t v_i_boxed_947_; size_t v_k_boxed_948_; lean_object* v_res_949_; 
v_lo_boxed_945_ = lean_unbox_usize(v_lo_937_);
lean_dec(v_lo_937_);
v_hi_boxed_946_ = lean_unbox_usize(v_hi_938_);
lean_dec(v_hi_938_);
v_i_boxed_947_ = lean_unbox_usize(v_i_939_);
lean_dec(v_i_939_);
v_k_boxed_948_ = lean_unbox_usize(v_k_940_);
lean_dec(v_k_940_);
v_res_949_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2(v_n_935_, v_as_936_, v_lo_boxed_945_, v_hi_boxed_946_, v_i_boxed_947_, v_k_boxed_948_, v_hli_941_, v_hik_942_, v_hkh_943_, v_hhn_944_);
lean_dec(v_n_935_);
return v_res_949_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3(lean_object* v_00_u03b2_950_, lean_object* v_x_951_, lean_object* v_x_952_){
_start:
{
uint8_t v___x_953_; 
v___x_953_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3___redArg(v_x_951_, v_x_952_);
return v___x_953_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3___boxed(lean_object* v_00_u03b2_954_, lean_object* v_x_955_, lean_object* v_x_956_){
_start:
{
uint8_t v_res_957_; lean_object* v_r_958_; 
v_res_957_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3(v_00_u03b2_954_, v_x_955_, v_x_956_);
lean_dec(v_x_956_);
lean_dec_ref(v_x_955_);
v_r_958_ = lean_box(v_res_957_);
return v_r_958_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4(lean_object* v_00_u03b2_959_, lean_object* v_x_960_, lean_object* v_x_961_, lean_object* v_x_962_){
_start:
{
lean_object* v___x_963_; 
v___x_963_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4___redArg(v_x_960_, v_x_961_, v_x_962_);
return v___x_963_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__4(lean_object* v_00_u03b2_964_, lean_object* v_x_965_, size_t v_x_966_, lean_object* v_x_967_){
_start:
{
uint8_t v___x_968_; 
v___x_968_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__4___redArg(v_x_965_, v_x_966_, v_x_967_);
return v___x_968_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__4___boxed(lean_object* v_00_u03b2_969_, lean_object* v_x_970_, lean_object* v_x_971_, lean_object* v_x_972_){
_start:
{
size_t v_x_2458__boxed_973_; uint8_t v_res_974_; lean_object* v_r_975_; 
v_x_2458__boxed_973_ = lean_unbox_usize(v_x_971_);
lean_dec(v_x_971_);
v_res_974_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__4(v_00_u03b2_969_, v_x_970_, v_x_2458__boxed_973_, v_x_972_);
lean_dec(v_x_972_);
lean_dec_ref(v_x_970_);
v_r_975_ = lean_box(v_res_974_);
return v_r_975_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6(lean_object* v_00_u03b2_976_, lean_object* v_x_977_, size_t v_x_978_, size_t v_x_979_, lean_object* v_x_980_, lean_object* v_x_981_){
_start:
{
lean_object* v___x_982_; 
v___x_982_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6___redArg(v_x_977_, v_x_978_, v_x_979_, v_x_980_, v_x_981_);
return v___x_982_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6___boxed(lean_object* v_00_u03b2_983_, lean_object* v_x_984_, lean_object* v_x_985_, lean_object* v_x_986_, lean_object* v_x_987_, lean_object* v_x_988_){
_start:
{
size_t v_x_2469__boxed_989_; size_t v_x_2470__boxed_990_; lean_object* v_res_991_; 
v_x_2469__boxed_989_ = lean_unbox_usize(v_x_985_);
lean_dec(v_x_985_);
v_x_2470__boxed_990_ = lean_unbox_usize(v_x_986_);
lean_dec(v_x_986_);
v_res_991_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6(v_00_u03b2_983_, v_x_984_, v_x_2469__boxed_989_, v_x_2470__boxed_990_, v_x_987_, v_x_988_);
return v_res_991_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__4_spec__5(lean_object* v_00_u03b2_992_, lean_object* v_keys_993_, lean_object* v_vals_994_, lean_object* v_heq_995_, lean_object* v_k_996_, uint8_t v_miss_997_, size_t v_i_998_){
_start:
{
uint8_t v___x_999_; 
v___x_999_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__4_spec__5___redArg(v_keys_993_, v_k_996_, v_miss_997_, v_i_998_);
return v___x_999_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__4_spec__5___boxed(lean_object* v_00_u03b2_1000_, lean_object* v_keys_1001_, lean_object* v_vals_1002_, lean_object* v_heq_1003_, lean_object* v_k_1004_, lean_object* v_miss_1005_, lean_object* v_i_1006_){
_start:
{
uint8_t v_miss_boxed_1007_; size_t v_i_boxed_1008_; uint8_t v_res_1009_; lean_object* v_r_1010_; 
v_miss_boxed_1007_ = lean_unbox(v_miss_1005_);
v_i_boxed_1008_ = lean_unbox_usize(v_i_1006_);
lean_dec(v_i_1006_);
v_res_1009_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__4_spec__5(v_00_u03b2_1000_, v_keys_1001_, v_vals_1002_, v_heq_1003_, v_k_1004_, v_miss_boxed_1007_, v_i_boxed_1008_);
lean_dec(v_k_1004_);
lean_dec_ref(v_vals_1002_);
lean_dec_ref(v_keys_1001_);
v_r_1010_ = lean_box(v_res_1009_);
return v_r_1010_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6_spec__8(lean_object* v_00_u03b2_1011_, lean_object* v_n_1012_, lean_object* v_k_1013_, lean_object* v_v_1014_){
_start:
{
lean_object* v___x_1015_; 
v___x_1015_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6_spec__8___redArg(v_n_1012_, v_k_1013_, v_v_1014_);
return v___x_1015_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6_spec__9(lean_object* v_00_u03b2_1016_, size_t v_depth_1017_, lean_object* v_keys_1018_, lean_object* v_vals_1019_, lean_object* v_heq_1020_, lean_object* v_i_1021_, lean_object* v_entries_1022_){
_start:
{
lean_object* v___x_1023_; 
v___x_1023_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6_spec__9___redArg(v_depth_1017_, v_keys_1018_, v_vals_1019_, v_i_1021_, v_entries_1022_);
return v___x_1023_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6_spec__9___boxed(lean_object* v_00_u03b2_1024_, lean_object* v_depth_1025_, lean_object* v_keys_1026_, lean_object* v_vals_1027_, lean_object* v_heq_1028_, lean_object* v_i_1029_, lean_object* v_entries_1030_){
_start:
{
size_t v_depth_boxed_1031_; lean_object* v_res_1032_; 
v_depth_boxed_1031_ = lean_unbox_usize(v_depth_1025_);
lean_dec(v_depth_1025_);
v_res_1032_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6_spec__9(v_00_u03b2_1024_, v_depth_boxed_1031_, v_keys_1026_, v_vals_1027_, v_heq_1028_, v_i_1029_, v_entries_1030_);
lean_dec_ref(v_vals_1027_);
lean_dec_ref(v_keys_1026_);
return v_res_1032_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6_spec__8_spec__9(lean_object* v_00_u03b2_1033_, lean_object* v_x_1034_, lean_object* v_x_1035_, lean_object* v_x_1036_, lean_object* v_x_1037_){
_start:
{
lean_object* v___x_1038_; 
v___x_1038_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__6_spec__8_spec__9___redArg(v_x_1034_, v_x_1035_, v_x_1036_, v_x_1037_);
return v___x_1038_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__0_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_(lean_object* v_s_1039_, lean_object* v_x_1040_){
_start:
{
lean_object* v_fst_1041_; lean_object* v_snd_1042_; lean_object* v___x_1043_; 
v_fst_1041_ = lean_ctor_get(v_x_1040_, 0);
lean_inc(v_fst_1041_);
v_snd_1042_ = lean_ctor_get(v_x_1040_, 1);
lean_inc(v_snd_1042_);
lean_dec_ref(v_x_1040_);
v___x_1043_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_fst_1041_, v_snd_1042_, v_s_1039_);
return v___x_1043_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__1_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_(lean_object* v_x_1044_){
_start:
{
lean_object* v___x_1045_; 
v___x_1045_ = lean_box(1);
return v___x_1045_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__1_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2____boxed(lean_object* v_x_1046_){
_start:
{
lean_object* v_res_1047_; 
v_res_1047_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__1_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_(v_x_1046_);
lean_dec_ref(v_x_1046_);
return v_res_1047_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__2_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_(lean_object* v_es_1048_){
_start:
{
lean_object* v___x_1049_; 
v___x_1049_ = lean_array_mk(v_es_1048_);
return v___x_1049_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_(lean_object* v_a_1050_, lean_object* v_b_1051_){
_start:
{
lean_object* v_fst_1052_; lean_object* v_fst_1053_; uint8_t v___x_1054_; 
v_fst_1052_ = lean_ctor_get(v_a_1050_, 0);
v_fst_1053_ = lean_ctor_get(v_b_1051_, 0);
v___x_1054_ = l_Lean_Name_quickLt(v_fst_1052_, v_fst_1053_);
return v___x_1054_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2____boxed(lean_object* v_a_1055_, lean_object* v_b_1056_){
_start:
{
uint8_t v_res_1057_; lean_object* v_r_1058_; 
v_res_1057_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_(v_a_1055_, v_b_1056_);
lean_dec_ref(v_b_1056_);
lean_dec_ref(v_a_1055_);
v_r_1058_ = lean_box(v_res_1057_);
return v_r_1058_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0___redArg(lean_object* v_as_1059_, size_t v_lo_1060_, size_t v_hi_1061_, size_t v_i_1062_, size_t v_k_1063_){
_start:
{
uint8_t v___x_1064_; 
v___x_1064_ = lean_usize_dec_lt(v_k_1063_, v_hi_1061_);
if (v___x_1064_ == 0)
{
uint8_t v___x_1065_; 
v___x_1065_ = lean_usize_dec_eq(v_lo_1060_, v_hi_1061_);
if (v___x_1065_ == 0)
{
lean_object* v_as_1066_; uint8_t v___x_1067_; 
v_as_1066_ = lean_array_uswap(v_as_1059_, v_i_1062_, v_hi_1061_);
v___x_1067_ = lean_usize_dec_le(v_hi_1061_, v_i_1062_);
if (v___x_1067_ == 0)
{
lean_object* v___x_1068_; size_t v___x_1069_; size_t v___x_1070_; 
v___x_1068_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0___redArg(v_as_1066_, v_lo_1060_, v_i_1062_, v_lo_1060_, v_lo_1060_);
v___x_1069_ = ((size_t)1ULL);
v___x_1070_ = lean_usize_add(v_i_1062_, v___x_1069_);
v_as_1059_ = v___x_1068_;
v_lo_1060_ = v___x_1070_;
v_i_1062_ = v___x_1070_;
v_k_1063_ = v___x_1070_;
goto _start;
}
else
{
return v_as_1066_;
}
}
else
{
return v_as_1059_;
}
}
else
{
lean_object* v___y_1073_; uint8_t v___x_1085_; 
v___x_1085_ = lean_usize_dec_eq(v_k_1063_, v_lo_1060_);
if (v___x_1085_ == 0)
{
v___y_1073_ = v_as_1059_;
goto v___jp_1072_;
}
else
{
size_t v___x_1086_; size_t v___x_1087_; size_t v___x_1088_; size_t v_mid_1089_; lean_object* v___y_1091_; lean_object* v___y_1097_; lean_object* v___x_1102_; lean_object* v___x_1103_; uint8_t v___x_1104_; 
v___x_1086_ = lean_usize_sub(v_hi_1061_, v_lo_1060_);
v___x_1087_ = ((size_t)1ULL);
v___x_1088_ = lean_usize_shift_right(v___x_1086_, v___x_1087_);
v_mid_1089_ = lean_usize_add(v_lo_1060_, v___x_1088_);
v___x_1102_ = lean_array_uget_borrowed(v_as_1059_, v_mid_1089_);
v___x_1103_ = lean_array_uget_borrowed(v_as_1059_, v_lo_1060_);
v___x_1104_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_(v___x_1102_, v___x_1103_);
if (v___x_1104_ == 0)
{
v___y_1097_ = v_as_1059_;
goto v___jp_1096_;
}
else
{
lean_object* v___x_1105_; 
v___x_1105_ = lean_array_uswap(v_as_1059_, v_lo_1060_, v_mid_1089_);
v___y_1097_ = v___x_1105_;
goto v___jp_1096_;
}
v___jp_1090_:
{
lean_object* v___x_1092_; lean_object* v___x_1093_; uint8_t v___x_1094_; 
v___x_1092_ = lean_array_uget_borrowed(v___y_1091_, v_mid_1089_);
v___x_1093_ = lean_array_uget_borrowed(v___y_1091_, v_hi_1061_);
v___x_1094_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_(v___x_1092_, v___x_1093_);
if (v___x_1094_ == 0)
{
v___y_1073_ = v___y_1091_;
goto v___jp_1072_;
}
else
{
lean_object* v___x_1095_; 
v___x_1095_ = lean_array_uswap(v___y_1091_, v_mid_1089_, v_hi_1061_);
v___y_1073_ = v___x_1095_;
goto v___jp_1072_;
}
}
v___jp_1096_:
{
lean_object* v___x_1098_; lean_object* v___x_1099_; uint8_t v___x_1100_; 
v___x_1098_ = lean_array_uget_borrowed(v___y_1097_, v_hi_1061_);
v___x_1099_ = lean_array_uget_borrowed(v___y_1097_, v_lo_1060_);
v___x_1100_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_(v___x_1098_, v___x_1099_);
if (v___x_1100_ == 0)
{
v___y_1091_ = v___y_1097_;
goto v___jp_1090_;
}
else
{
lean_object* v___x_1101_; 
v___x_1101_ = lean_array_uswap(v___y_1097_, v_lo_1060_, v_hi_1061_);
v___y_1091_ = v___x_1101_;
goto v___jp_1090_;
}
}
}
v___jp_1072_:
{
lean_object* v___x_1074_; lean_object* v___x_1075_; uint8_t v___x_1076_; 
v___x_1074_ = lean_array_uget_borrowed(v___y_1073_, v_k_1063_);
v___x_1075_ = lean_array_uget_borrowed(v___y_1073_, v_hi_1061_);
v___x_1076_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_(v___x_1074_, v___x_1075_);
if (v___x_1076_ == 0)
{
size_t v___x_1077_; size_t v___x_1078_; 
v___x_1077_ = ((size_t)1ULL);
v___x_1078_ = lean_usize_add(v_k_1063_, v___x_1077_);
v_as_1059_ = v___y_1073_;
v_k_1063_ = v___x_1078_;
goto _start;
}
else
{
lean_object* v___x_1080_; size_t v___x_1081_; size_t v___x_1082_; size_t v___x_1083_; 
v___x_1080_ = lean_array_uswap(v___y_1073_, v_i_1062_, v_k_1063_);
v___x_1081_ = ((size_t)1ULL);
v___x_1082_ = lean_usize_add(v_i_1062_, v___x_1081_);
v___x_1083_ = lean_usize_add(v_k_1063_, v___x_1081_);
v_as_1059_ = v___x_1080_;
v_i_1062_ = v___x_1082_;
v_k_1063_ = v___x_1083_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0___redArg___boxed(lean_object* v_as_1106_, lean_object* v_lo_1107_, lean_object* v_hi_1108_, lean_object* v_i_1109_, lean_object* v_k_1110_){
_start:
{
size_t v_lo_boxed_1111_; size_t v_hi_boxed_1112_; size_t v_i_boxed_1113_; size_t v_k_boxed_1114_; lean_object* v_res_1115_; 
v_lo_boxed_1111_ = lean_unbox_usize(v_lo_1107_);
lean_dec(v_lo_1107_);
v_hi_boxed_1112_ = lean_unbox_usize(v_hi_1108_);
lean_dec(v_hi_1108_);
v_i_boxed_1113_ = lean_unbox_usize(v_i_1109_);
lean_dec(v_i_1109_);
v_k_boxed_1114_ = lean_unbox_usize(v_k_1110_);
lean_dec(v_k_1110_);
v_res_1115_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0___redArg(v_as_1106_, v_lo_boxed_1111_, v_hi_boxed_1112_, v_i_boxed_1113_, v_k_boxed_1114_);
return v_res_1115_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__1(lean_object* v_env_1116_, lean_object* v_as_1117_, size_t v_i_1118_, size_t v_stop_1119_, lean_object* v_b_1120_){
_start:
{
lean_object* v___y_1122_; uint8_t v___x_1126_; 
v___x_1126_ = lean_usize_dec_eq(v_i_1118_, v_stop_1119_);
if (v___x_1126_ == 0)
{
lean_object* v___x_1127_; lean_object* v_fst_1128_; uint8_t v___x_1129_; 
v___x_1127_ = lean_array_uget_borrowed(v_as_1117_, v_i_1118_);
v_fst_1128_ = lean_ctor_get(v___x_1127_, 0);
v___x_1129_ = l_Lean_Compiler_LCNF_isDeclPublic(v_env_1116_, v_fst_1128_);
if (v___x_1129_ == 0)
{
v___y_1122_ = v_b_1120_;
goto v___jp_1121_;
}
else
{
lean_object* v___x_1130_; 
lean_inc(v___x_1127_);
v___x_1130_ = lean_array_push(v_b_1120_, v___x_1127_);
v___y_1122_ = v___x_1130_;
goto v___jp_1121_;
}
}
else
{
return v_b_1120_;
}
v___jp_1121_:
{
size_t v___x_1123_; size_t v___x_1124_; 
v___x_1123_ = ((size_t)1ULL);
v___x_1124_ = lean_usize_add(v_i_1118_, v___x_1123_);
v_i_1118_ = v___x_1124_;
v_b_1120_ = v___y_1122_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__1___boxed(lean_object* v_env_1131_, lean_object* v_as_1132_, lean_object* v_i_1133_, lean_object* v_stop_1134_, lean_object* v_b_1135_){
_start:
{
size_t v_i_boxed_1136_; size_t v_stop_boxed_1137_; lean_object* v_res_1138_; 
v_i_boxed_1136_ = lean_unbox_usize(v_i_1133_);
lean_dec(v_i_1133_);
v_stop_boxed_1137_ = lean_unbox_usize(v_stop_1134_);
lean_dec(v_stop_1134_);
v_res_1138_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__1(v_env_1131_, v_as_1132_, v_i_boxed_1136_, v_stop_boxed_1137_, v_b_1135_);
lean_dec_ref(v_as_1132_);
lean_dec_ref(v_env_1131_);
return v_res_1138_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__4_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_(lean_object* v___f_1143_, lean_object* v_env_1144_, lean_object* v_x_1145_, lean_object* v_entries_1146_){
_start:
{
lean_object* v___y_1148_; lean_object* v___y_1149_; lean_object* v___y_1150_; lean_object* v___y_1151_; lean_object* v___y_1162_; lean_object* v___y_1163_; lean_object* v___y_1164_; lean_object* v___y_1165_; lean_object* v___x_1167_; uint8_t v_isModule_1168_; 
v___x_1167_ = l_Lean_Environment_header(v_env_1144_);
v_isModule_1168_ = lean_ctor_get_uint8(v___x_1167_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_1167_);
if (v_isModule_1168_ == 0)
{
lean_object* v___x_1169_; 
lean_dec(v_entries_1146_);
lean_dec_ref(v___f_1143_);
v___x_1169_ = ((lean_object*)(l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__4___closed__1_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_));
return v___x_1169_;
}
else
{
lean_object* v___x_1170_; lean_object* v___x_1171_; lean_object* v___y_1173_; lean_object* v___x_1180_; lean_object* v___x_1181_; uint8_t v___x_1182_; 
v___x_1170_ = lean_array_mk(v_entries_1146_);
v___x_1171_ = lean_unsigned_to_nat(0u);
v___x_1180_ = lean_array_get_size(v___x_1170_);
v___x_1181_ = ((lean_object*)(l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__4___closed__0_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_));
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
v___x_1185_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__1(v_env_1144_, v___x_1170_, v___x_1183_, v___x_1184_, v___x_1181_);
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
v___y_1163_ = v___x_1177_;
v___y_1164_ = v___y_1173_;
v___y_1165_ = v___x_1177_;
goto v___jp_1161_;
}
else
{
v___y_1162_ = v___x_1174_;
v___y_1163_ = v___x_1177_;
v___y_1164_ = v___y_1173_;
v___y_1165_ = v___x_1171_;
goto v___jp_1161_;
}
}
else
{
lean_object* v___x_1179_; 
lean_dec_ref(v___f_1143_);
lean_inc_ref_n(v___y_1173_, 2);
v___x_1179_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1179_, 0, v___y_1173_);
lean_ctor_set(v___x_1179_, 1, v___y_1173_);
lean_ctor_set(v___x_1179_, 2, v___y_1173_);
return v___x_1179_;
}
}
}
v___jp_1147_:
{
size_t v___x_1152_; lean_object* v___x_1153_; uint8_t v___x_1154_; 
v___x_1152_ = lean_usize_of_nat(v___y_1148_);
v___x_1153_ = lean_usize_to_nat(v___x_1152_);
v___x_1154_ = lean_nat_dec_eq(v___x_1153_, v___y_1148_);
lean_dec(v___x_1153_);
if (v___x_1154_ == 0)
{
lean_object* v___x_1155_; lean_object* v___x_1156_; 
v___x_1155_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_1143_, v___y_1148_, v___y_1150_, v___y_1149_, v___y_1151_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_1151_);
lean_dec(v___y_1148_);
lean_inc_ref_n(v___x_1155_, 2);
v___x_1156_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1156_, 0, v___x_1155_);
lean_ctor_set(v___x_1156_, 1, v___x_1155_);
lean_ctor_set(v___x_1156_, 2, v___x_1155_);
return v___x_1156_;
}
else
{
size_t v_lo_1157_; size_t v_hi_1158_; lean_object* v___x_1159_; lean_object* v___x_1160_; 
lean_dec(v___y_1148_);
lean_dec_ref(v___f_1143_);
v_lo_1157_ = lean_usize_of_nat(v___y_1149_);
lean_dec(v___y_1149_);
v_hi_1158_ = lean_usize_of_nat(v___y_1151_);
lean_dec(v___y_1151_);
v___x_1159_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0___redArg(v___y_1150_, v_lo_1157_, v_hi_1158_, v_lo_1157_, v_lo_1157_);
lean_inc_ref_n(v___x_1159_, 2);
v___x_1160_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1160_, 0, v___x_1159_);
lean_ctor_set(v___x_1160_, 1, v___x_1159_);
lean_ctor_set(v___x_1160_, 2, v___x_1159_);
return v___x_1160_;
}
}
v___jp_1161_:
{
uint8_t v___x_1166_; 
v___x_1166_ = lean_nat_dec_le(v___y_1165_, v___y_1163_);
if (v___x_1166_ == 0)
{
lean_dec(v___y_1163_);
lean_inc(v___y_1165_);
v___y_1148_ = v___y_1162_;
v___y_1149_ = v___y_1165_;
v___y_1150_ = v___y_1164_;
v___y_1151_ = v___y_1165_;
goto v___jp_1147_;
}
else
{
v___y_1148_ = v___y_1162_;
v___y_1149_ = v___y_1165_;
v___y_1150_ = v___y_1164_;
v___y_1151_ = v___y_1163_;
goto v___jp_1147_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__4_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2____boxed(lean_object* v___f_1186_, lean_object* v_env_1187_, lean_object* v_x_1188_, lean_object* v_entries_1189_){
_start:
{
lean_object* v_res_1190_; 
v_res_1190_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__4_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_(v___f_1186_, v_env_1187_, v_x_1188_, v_entries_1189_);
lean_dec(v_x_1188_);
lean_dec_ref(v_env_1187_);
return v_res_1190_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__5_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_(lean_object* v_x1_1191_, lean_object* v_x2_1192_){
_start:
{
lean_object* v_fst_1193_; uint8_t v___x_1194_; 
v_fst_1193_ = lean_ctor_get(v_x2_1192_, 0);
v___x_1194_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(v_fst_1193_, v_x1_1191_);
if (v___x_1194_ == 0)
{
uint8_t v___x_1195_; 
v___x_1195_ = 1;
return v___x_1195_;
}
else
{
uint8_t v___x_1196_; 
v___x_1196_ = 0;
return v___x_1196_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__5_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2____boxed(lean_object* v_x1_1197_, lean_object* v_x2_1198_){
_start:
{
uint8_t v_res_1199_; lean_object* v_r_1200_; 
v_res_1199_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__5_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_(v_x1_1197_, v_x2_1198_);
lean_dec_ref(v_x2_1198_);
lean_dec(v_x1_1197_);
v_r_1200_ = lean_box(v_res_1199_);
return v_r_1200_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_1230_; 
v___x_1230_ = ((lean_object*)(l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__11_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_));
return l_Lean_registerSimplePersistentEnvExtension___redArg(v___x_1230_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2____boxed(lean_object* v_a_1233_){
_start:
{
lean_object* v_res_1234_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_();
v_res_1234_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1234_, 0, _res.v0);
}
return v_res_1234_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0(lean_object* v_n_1235_, lean_object* v_as_1236_, size_t v_lo_1237_, size_t v_hi_1238_, size_t v_i_1239_, size_t v_k_1240_, lean_object* v_hli_1241_, lean_object* v_hik_1242_, lean_object* v_hkh_1243_, lean_object* v_hhn_1244_){
_start:
{
lean_object* v___x_1245_; 
v___x_1245_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0___redArg(v_as_1236_, v_lo_1237_, v_hi_1238_, v_i_1239_, v_k_1240_);
return v___x_1245_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0___boxed(lean_object* v_n_1246_, lean_object* v_as_1247_, lean_object* v_lo_1248_, lean_object* v_hi_1249_, lean_object* v_i_1250_, lean_object* v_k_1251_, lean_object* v_hli_1252_, lean_object* v_hik_1253_, lean_object* v_hkh_1254_, lean_object* v_hhn_1255_){
_start:
{
size_t v_lo_boxed_1256_; size_t v_hi_boxed_1257_; size_t v_i_boxed_1258_; size_t v_k_boxed_1259_; lean_object* v_res_1260_; 
v_lo_boxed_1256_ = lean_unbox_usize(v_lo_1248_);
lean_dec(v_lo_1248_);
v_hi_boxed_1257_ = lean_unbox_usize(v_hi_1249_);
lean_dec(v_hi_1249_);
v_i_boxed_1258_ = lean_unbox_usize(v_i_1250_);
lean_dec(v_i_1250_);
v_k_boxed_1259_ = lean_unbox_usize(v_k_1251_);
lean_dec(v_k_1251_);
v_res_1260_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0(v_n_1246_, v_as_1247_, v_lo_boxed_1256_, v_hi_boxed_1257_, v_i_boxed_1258_, v_k_boxed_1259_, v_hli_1252_, v_hik_1253_, v_hkh_1254_, v_hhn_1255_);
lean_dec(v_n_1246_);
return v_res_1260_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_IR_findRecordedSorryDep_x3f_spec__1(lean_object* v_x_1261_, lean_object* v_x_1262_){
_start:
{
if (!lean_is_scalar(v_x_1261_))
{
if (!lean_is_scalar(v_x_1262_))
{
lean_object* v_val_1266_; lean_object* v_val_1267_; uint8_t v___x_1268_; 
v_val_1266_ = lean_ctor_get(v_x_1261_, 0);
v_val_1267_ = lean_ctor_get(v_x_1262_, 0);
v___x_1268_ = lean_nat_dec_eq(v_val_1266_, v_val_1267_);
return v___x_1268_;
}
else
{
uint8_t v___x_1265_; 
v___x_1265_ = 0;
return v___x_1265_;
}
}
else
{
if (!lean_is_scalar(v_x_1262_))
{
uint8_t v___x_1264_; 
v___x_1264_ = 0;
return v___x_1264_;
}
else
{
uint8_t v___x_1263_; 
v___x_1263_ = 1;
return v___x_1263_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_IR_findRecordedSorryDep_x3f_spec__1___boxed(lean_object* v_x_1269_, lean_object* v_x_1270_){
_start:
{
uint8_t v_res_1271_; lean_object* v_r_1272_; 
v_res_1271_ = l_instBEqOption_beq___at___00Lean_IR_findRecordedSorryDep_x3f_spec__1(v_x_1269_, v_x_1270_);
lean_dec(v_x_1270_);
lean_dec(v_x_1269_);
v_r_1272_ = lean_box(v_res_1271_);
return v_r_1272_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_IR_findRecordedSorryDep_x3f_spec__0___redArg(lean_object* v_as_1273_, lean_object* v_k_1274_, lean_object* v_x_1275_, lean_object* v_x_1276_){
_start:
{
lean_object* v___x_1277_; lean_object* v___x_1278_; lean_object* v_m_1279_; lean_object* v_a_1280_; uint8_t v___x_1281_; 
v___x_1277_ = lean_nat_add(v_x_1275_, v_x_1276_);
v___x_1278_ = lean_unsigned_to_nat(1u);
v_m_1279_ = lean_nat_shiftr(v___x_1277_, v___x_1278_);
lean_dec(v___x_1277_);
v_a_1280_ = lean_array_fget_borrowed(v_as_1273_, v_m_1279_);
v___x_1281_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_(v_a_1280_, v_k_1274_);
if (v___x_1281_ == 0)
{
uint8_t v___x_1282_; 
lean_dec(v_x_1276_);
v___x_1282_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_(v_k_1274_, v_a_1280_);
if (v___x_1282_ == 0)
{
lean_object* v___x_1283_; 
lean_dec(v_m_1279_);
lean_dec(v_x_1275_);
lean_inc(v_a_1280_);
v___x_1283_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1283_, 0, v_a_1280_);
return v___x_1283_;
}
else
{
lean_object* v___x_1284_; uint8_t v___x_1285_; 
v___x_1284_ = lean_unsigned_to_nat(0u);
v___x_1285_ = lean_nat_dec_eq(v_m_1279_, v___x_1284_);
if (v___x_1285_ == 0)
{
lean_object* v___x_1286_; uint8_t v___x_1287_; 
v___x_1286_ = lean_nat_sub(v_m_1279_, v___x_1278_);
lean_dec(v_m_1279_);
v___x_1287_ = lean_nat_dec_lt(v___x_1286_, v_x_1275_);
if (v___x_1287_ == 0)
{
v_x_1276_ = v___x_1286_;
goto _start;
}
else
{
lean_object* v___x_1289_; 
lean_dec(v___x_1286_);
lean_dec(v_x_1275_);
v___x_1289_ = lean_box(0);
return v___x_1289_;
}
}
else
{
lean_object* v___x_1290_; 
lean_dec(v_m_1279_);
lean_dec(v_x_1275_);
v___x_1290_ = lean_box(0);
return v___x_1290_;
}
}
}
else
{
uint8_t v___x_1291_; 
lean_dec(v_x_1275_);
v___x_1291_ = lean_nat_dec_lt(v_m_1279_, v_x_1276_);
if (v___x_1291_ == 0)
{
lean_object* v___x_1292_; 
lean_dec(v_m_1279_);
lean_dec(v_x_1276_);
v___x_1292_ = lean_box(0);
return v___x_1292_;
}
else
{
lean_object* v___x_1293_; 
v___x_1293_ = lean_nat_add(v_m_1279_, v___x_1278_);
lean_dec(v_m_1279_);
v_x_1275_ = v___x_1293_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_IR_findRecordedSorryDep_x3f_spec__0___redArg___boxed(lean_object* v_as_1295_, lean_object* v_k_1296_, lean_object* v_x_1297_, lean_object* v_x_1298_){
_start:
{
lean_object* v_res_1299_; 
v_res_1299_ = l_Array_binSearchAux___at___00Lean_IR_findRecordedSorryDep_x3f_spec__0___redArg(v_as_1295_, v_k_1296_, v_x_1297_, v_x_1298_);
lean_dec_ref(v_k_1296_);
lean_dec_ref(v_as_1295_);
return v_res_1299_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findRecordedSorryDep_x3f___lam__0(lean_object* v_declName_1300_, lean_object* v_entries_1301_){
_start:
{
lean_object* v___x_1302_; lean_object* v___x_1303_; lean_object* v___x_1304_; uint8_t v___x_1305_; 
lean_inc(v_declName_1300_);
v___x_1302_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1302_, 0, v_declName_1300_);
lean_ctor_set(v___x_1302_, 1, v_declName_1300_);
v___x_1303_ = lean_unsigned_to_nat(0u);
v___x_1304_ = lean_array_get_size(v_entries_1301_);
v___x_1305_ = lean_nat_dec_lt(v___x_1303_, v___x_1304_);
if (v___x_1305_ == 0)
{
lean_object* v___x_1306_; 
lean_dec_ref_known(v___x_1302_, 2);
v___x_1306_ = lean_box(0);
return v___x_1306_;
}
else
{
lean_object* v___x_1307_; lean_object* v___x_1308_; uint8_t v___x_1309_; 
v___x_1307_ = lean_unsigned_to_nat(1u);
v___x_1308_ = lean_nat_sub(v___x_1304_, v___x_1307_);
v___x_1309_ = lean_nat_dec_le(v___x_1303_, v___x_1308_);
if (v___x_1309_ == 0)
{
lean_object* v___x_1310_; 
lean_dec(v___x_1308_);
lean_dec_ref_known(v___x_1302_, 2);
v___x_1310_ = lean_box(0);
return v___x_1310_;
}
else
{
lean_object* v___x_1311_; 
v___x_1311_ = l_Array_binSearchAux___at___00Lean_IR_findRecordedSorryDep_x3f_spec__0___redArg(v_entries_1301_, v___x_1302_, v___x_1303_, v___x_1308_);
lean_dec_ref_known(v___x_1302_, 2);
if (!lean_is_scalar(v___x_1311_))
{
lean_object* v_val_1313_; lean_object* v___x_1315_; uint8_t v_isShared_1316_; uint8_t v_isSharedCheck_1321_; 
v_val_1313_ = lean_ctor_get(v___x_1311_, 0);
v_isSharedCheck_1321_ = !lean_is_exclusive(v___x_1311_);
if (v_isSharedCheck_1321_ == 0)
{
v___x_1315_ = v___x_1311_;
v_isShared_1316_ = v_isSharedCheck_1321_;
goto v_resetjp_1314_;
}
else
{
lean_inc(v_val_1313_);
lean_dec(v___x_1311_);
v___x_1315_ = lean_box(0);
v_isShared_1316_ = v_isSharedCheck_1321_;
goto v_resetjp_1314_;
}
v_resetjp_1314_:
{
lean_object* v_snd_1317_; lean_object* v___x_1319_; 
v_snd_1317_ = lean_ctor_get(v_val_1313_, 1);
lean_inc(v_snd_1317_);
lean_dec(v_val_1313_);
if (v_isShared_1316_ == 0)
{
lean_ctor_set(v___x_1315_, 0, v_snd_1317_);
v___x_1319_ = v___x_1315_;
goto v_reusejp_1318_;
}
else
{
lean_object* v_reuseFailAlloc_1320_; 
v_reuseFailAlloc_1320_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1320_, 0, v_snd_1317_);
v___x_1319_ = v_reuseFailAlloc_1320_;
goto v_reusejp_1318_;
}
v_reusejp_1318_:
{
return v___x_1319_;
}
}
}
else
{
lean_object* v___x_1312_; 
v___x_1312_ = lean_box(0);
return v___x_1312_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findRecordedSorryDep_x3f___lam__0___boxed(lean_object* v_declName_1322_, lean_object* v_entries_1323_){
_start:
{
lean_object* v_res_1324_; 
v_res_1324_ = l_Lean_IR_findRecordedSorryDep_x3f___lam__0(v_declName_1322_, v_entries_1323_);
lean_dec_ref(v_entries_1323_);
return v_res_1324_;
}
}
static lean_object* _init_l_Lean_IR_findRecordedSorryDep_x3f___closed__0(void){
_start:
{
lean_object* v___x_1325_; lean_object* v___x_1326_; 
v___x_1325_ = lean_box(1);
v___x_1326_ = lean_thunk_pure(v___x_1325_);
return v___x_1326_;
}
}
static lean_object* _init_l_Lean_IR_findRecordedSorryDep_x3f___closed__1(void){
_start:
{
lean_object* v___x_1327_; lean_object* v___x_1328_; lean_object* v___x_1329_; 
v___x_1327_ = lean_obj_once(&l_Lean_IR_findRecordedSorryDep_x3f___closed__0, &l_Lean_IR_findRecordedSorryDep_x3f___closed__0_once, _init_l_Lean_IR_findRecordedSorryDep_x3f___closed__0);
v___x_1328_ = lean_box(0);
v___x_1329_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1329_, 0, v___x_1328_);
lean_ctor_set(v___x_1329_, 1, v___x_1327_);
return v___x_1329_;
}
}
static lean_object* _init_l_Lean_IR_findRecordedSorryDep_x3f___closed__2(void){
_start:
{
lean_object* v___x_1330_; lean_object* v___x_1331_; 
v___x_1330_ = lean_obj_once(&l_Lean_IR_findRecordedSorryDep_x3f___closed__1, &l_Lean_IR_findRecordedSorryDep_x3f___closed__1_once, _init_l_Lean_IR_findRecordedSorryDep_x3f___closed__1);
v___x_1331_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_1330_);
return v___x_1331_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findRecordedSorryDep_x3f(lean_object* v_env_1332_, lean_object* v_declName_1333_, lean_object* v_modIdx_x3f_1334_){
_start:
{
lean_object* v___x_1335_; 
v___x_1335_ = lean_obj_once(&l_Lean_IR_findRecordedSorryDep_x3f___closed__1, &l_Lean_IR_findRecordedSorryDep_x3f___closed__1_once, _init_l_Lean_IR_findRecordedSorryDep_x3f___closed__1);
if (!lean_is_scalar(v_modIdx_x3f_1334_))
{
lean_object* v_val_1347_; lean_object* v___x_1348_; lean_object* v___x_1349_; lean_object* v___x_1350_; 
v_val_1347_ = lean_ctor_get(v_modIdx_x3f_1334_, 0);
v___x_1348_ = l_Lean_IR_sorryDepExt;
v___x_1349_ = l_Lean_PersistentEnvExtension_getModuleIREntries___redArg(v___x_1335_, v___x_1348_, v_env_1332_, v_val_1347_);
lean_inc(v_declName_1333_);
v___x_1350_ = l_Lean_IR_findRecordedSorryDep_x3f___lam__0(v_declName_1333_, v___x_1349_);
lean_dec_ref(v___x_1349_);
if (!lean_is_scalar(v___x_1350_))
{
lean_dec(v_declName_1333_);
return v___x_1350_;
}
else
{
uint8_t v___x_1351_; lean_object* v___x_1352_; lean_object* v___x_1353_; 
v___x_1351_ = 0;
v___x_1352_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_1335_, v___x_1348_, v_env_1332_, v_val_1347_, v___x_1351_);
lean_inc(v_declName_1333_);
v___x_1353_ = l_Lean_IR_findRecordedSorryDep_x3f___lam__0(v_declName_1333_, v___x_1352_);
lean_dec_ref(v___x_1352_);
if (!lean_is_scalar(v___x_1353_))
{
lean_dec(v_declName_1333_);
return v___x_1353_;
}
else
{
lean_object* v___x_1354_; lean_object* v___x_1355_; uint8_t v___x_1356_; 
v___x_1354_ = l_Lean_Environment_mainModule(v_env_1332_);
v___x_1355_ = l_Lean_Environment_getModuleIdx_x3f(v_env_1332_, v___x_1354_);
lean_dec(v___x_1354_);
v___x_1356_ = l_instBEqOption_beq___at___00Lean_IR_findRecordedSorryDep_x3f_spec__1(v___x_1355_, v_modIdx_x3f_1334_);
lean_dec(v___x_1355_);
if (v___x_1356_ == 0)
{
lean_dec(v_declName_1333_);
return v___x_1353_;
}
else
{
lean_object* v_toEnvExtension_1357_; lean_object* v_asyncMode_1358_; lean_object* v___x_1359_; uint8_t v___x_1360_; lean_object* v___x_1361_; lean_object* v___x_1362_; lean_object* v_state_1363_; lean_object* v_snd_1364_; lean_object* v___x_1365_; lean_object* v___x_1366_; 
v_toEnvExtension_1357_ = lean_ctor_get(v___x_1348_, 0);
v_asyncMode_1358_ = lean_ctor_get(v_toEnvExtension_1357_, 2);
v___x_1359_ = lean_box(0);
v___x_1360_ = 0;
v___x_1361_ = lean_obj_once(&l_Lean_IR_findRecordedSorryDep_x3f___closed__2, &l_Lean_IR_findRecordedSorryDep_x3f___closed__2_once, _init_l_Lean_IR_findRecordedSorryDep_x3f___closed__2);
v___x_1362_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1361_, v_toEnvExtension_1357_, v_env_1332_, v_asyncMode_1358_, v___x_1359_, v___x_1360_);
v_state_1363_ = lean_ctor_get(v___x_1362_, 1);
lean_inc(v_state_1363_);
lean_dec(v___x_1362_);
v_snd_1364_ = lean_ctor_get(v_state_1363_, 1);
lean_inc(v_snd_1364_);
lean_dec(v_state_1363_);
v___x_1365_ = lean_thunk_get_own(v_snd_1364_);
lean_dec(v_snd_1364_);
v___x_1366_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___x_1365_, v_declName_1333_);
lean_dec(v_declName_1333_);
lean_dec(v___x_1365_);
return v___x_1366_;
}
}
}
}
else
{
lean_object* v___x_1336_; lean_object* v_toEnvExtension_1337_; lean_object* v_asyncMode_1338_; lean_object* v___x_1339_; uint8_t v___x_1340_; lean_object* v___x_1341_; lean_object* v___x_1342_; lean_object* v_state_1343_; lean_object* v_snd_1344_; lean_object* v___x_1345_; lean_object* v___x_1346_; 
v___x_1336_ = l_Lean_IR_sorryDepExt;
v_toEnvExtension_1337_ = lean_ctor_get(v___x_1336_, 0);
v_asyncMode_1338_ = lean_ctor_get(v_toEnvExtension_1337_, 2);
v___x_1339_ = lean_box(0);
v___x_1340_ = 0;
v___x_1341_ = lean_obj_once(&l_Lean_IR_findRecordedSorryDep_x3f___closed__2, &l_Lean_IR_findRecordedSorryDep_x3f___closed__2_once, _init_l_Lean_IR_findRecordedSorryDep_x3f___closed__2);
v___x_1342_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1341_, v_toEnvExtension_1337_, v_env_1332_, v_asyncMode_1338_, v___x_1339_, v___x_1340_);
v_state_1343_ = lean_ctor_get(v___x_1342_, 1);
lean_inc(v_state_1343_);
lean_dec(v___x_1342_);
v_snd_1344_ = lean_ctor_get(v_state_1343_, 1);
lean_inc(v_snd_1344_);
lean_dec(v_state_1343_);
v___x_1345_ = lean_thunk_get_own(v_snd_1344_);
lean_dec(v_snd_1344_);
v___x_1346_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___x_1345_, v_declName_1333_);
lean_dec(v_declName_1333_);
lean_dec(v___x_1345_);
return v___x_1346_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findRecordedSorryDep_x3f___boxed(lean_object* v_env_1367_, lean_object* v_declName_1368_, lean_object* v_modIdx_x3f_1369_){
_start:
{
lean_object* v_res_1370_; 
v_res_1370_ = l_Lean_IR_findRecordedSorryDep_x3f(v_env_1367_, v_declName_1368_, v_modIdx_x3f_1369_);
lean_dec(v_modIdx_x3f_1369_);
lean_dec_ref(v_env_1367_);
return v_res_1370_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_IR_findRecordedSorryDep_x3f_spec__0(lean_object* v_as_1371_, lean_object* v_k_1372_, lean_object* v_x_1373_, lean_object* v_x_1374_, lean_object* v_x_1375_){
_start:
{
lean_object* v___x_1376_; 
v___x_1376_ = l_Array_binSearchAux___at___00Lean_IR_findRecordedSorryDep_x3f_spec__0___redArg(v_as_1371_, v_k_1372_, v_x_1373_, v_x_1374_);
return v___x_1376_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_IR_findRecordedSorryDep_x3f_spec__0___boxed(lean_object* v_as_1377_, lean_object* v_k_1378_, lean_object* v_x_1379_, lean_object* v_x_1380_, lean_object* v_x_1381_){
_start:
{
lean_object* v_res_1382_; 
v_res_1382_ = l_Array_binSearchAux___at___00Lean_IR_findRecordedSorryDep_x3f_spec__0(v_as_1377_, v_k_1378_, v_x_1379_, v_x_1380_, v_x_1381_);
lean_dec_ref(v_k_1378_);
lean_dec_ref(v_as_1377_);
return v_res_1382_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries_unsafe__1(lean_object* v_irDecls_1383_){
_start:
{
lean_object* v___x_1384_; lean_object* v___x_1385_; uint8_t v___x_1386_; 
v___x_1384_ = lean_array_get_size(v_irDecls_1383_);
v___x_1385_ = lean_unsigned_to_nat(0u);
v___x_1386_ = lean_nat_dec_eq(v___x_1384_, v___x_1385_);
if (v___x_1386_ == 0)
{
lean_object* v___x_1387_; lean_object* v___y_1389_; lean_object* v___y_1390_; lean_object* v___x_1398_; lean_object* v___x_1399_; lean_object* v___y_1401_; uint8_t v___x_1403_; 
v___x_1387_ = ((lean_object*)(l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_sortDecls___closed__0));
v___x_1398_ = lean_unsigned_to_nat(1u);
v___x_1399_ = lean_nat_sub(v___x_1384_, v___x_1398_);
v___x_1403_ = lean_nat_dec_le(v___x_1385_, v___x_1399_);
if (v___x_1403_ == 0)
{
lean_inc(v___x_1399_);
v___y_1401_ = v___x_1399_;
goto v___jp_1400_;
}
else
{
v___y_1401_ = v___x_1385_;
goto v___jp_1400_;
}
v___jp_1388_:
{
size_t v___x_1391_; lean_object* v___x_1392_; uint8_t v___x_1393_; 
v___x_1391_ = lean_usize_of_nat(v___x_1384_);
v___x_1392_ = lean_usize_to_nat(v___x_1391_);
v___x_1393_ = lean_nat_dec_eq(v___x_1392_, v___x_1384_);
lean_dec(v___x_1392_);
if (v___x_1393_ == 0)
{
lean_object* v___x_1394_; 
v___x_1394_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___x_1387_, v___x_1384_, v_irDecls_1383_, v___y_1389_, v___y_1390_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_1390_);
return v___x_1394_;
}
else
{
size_t v_lo_1395_; size_t v_hi_1396_; lean_object* v___x_1397_; 
v_lo_1395_ = lean_usize_of_nat(v___y_1389_);
lean_dec(v___y_1389_);
v_hi_1396_ = lean_usize_of_nat(v___y_1390_);
lean_dec(v___y_1390_);
v___x_1397_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort(lean_box(0), v___x_1387_, v___x_1384_, v_irDecls_1383_, v_lo_1395_, v_hi_1396_, v_lo_1395_, v_lo_1395_, lean_box(0), lean_box(0), lean_box(0), lean_box(0));
return v___x_1397_;
}
}
v___jp_1400_:
{
uint8_t v___x_1402_; 
v___x_1402_ = lean_nat_dec_le(v___y_1401_, v___x_1399_);
if (v___x_1402_ == 0)
{
lean_dec(v___x_1399_);
lean_inc(v___y_1401_);
v___y_1389_ = v___y_1401_;
v___y_1390_ = v___y_1401_;
goto v___jp_1388_;
}
else
{
v___y_1389_ = v___y_1401_;
v___y_1390_ = v___x_1399_;
goto v___jp_1388_;
}
}
}
else
{
return v_irDecls_1383_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries_unsafe__4(lean_object* v_initDecls_1404_){
_start:
{
lean_inc_ref(v_initDecls_1404_);
return v_initDecls_1404_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries_unsafe__4___boxed(lean_object* v_initDecls_1405_){
_start:
{
lean_object* v_res_1406_; 
v_res_1406_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries_unsafe__4(v_initDecls_1405_);
lean_dec_ref(v_initDecls_1405_);
return v_res_1406_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries_unsafe__7(lean_object* v_modPkg_1407_){
_start:
{
lean_inc_ref(v_modPkg_1407_);
return v_modPkg_1407_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries_unsafe__7___boxed(lean_object* v_modPkg_1408_){
_start:
{
lean_object* v_res_1409_; 
v_res_1409_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries_unsafe__7(v_modPkg_1408_);
lean_dec_ref(v_modPkg_1408_);
return v_res_1409_;
}
}
static lean_object* _init_l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0(void){
_start:
{
lean_object* v___x_1410_; 
v___x_1410_ = l_Lean_PersistentHashMap_instInhabited___redArg();
return v___x_1410_;
}
}
static lean_object* _init_l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__2(void){
_start:
{
lean_object* v___x_1414_; lean_object* v___x_1415_; 
v___x_1414_ = ((lean_object*)(l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__1));
v___x_1415_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_1414_);
return v___x_1415_;
}
}
static lean_object* _init_l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__3(void){
_start:
{
lean_object* v___x_1416_; lean_object* v___x_1417_; 
v___x_1416_ = lean_box(0);
v___x_1417_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_1416_);
return v___x_1417_;
}
}
LEAN_EXPORT lean_object* lean_ir_export_entries(lean_object* v_env_1418_){
_start:
{
lean_object* v___x_1419_; lean_object* v_toEnvExtension_1420_; lean_object* v_name_1421_; lean_object* v_asyncMode_1422_; lean_object* v___x_1423_; lean_object* v___y_1425_; lean_object* v___x_1471_; lean_object* v___x_1472_; lean_object* v___x_1473_; lean_object* v_irDecls_1474_; lean_object* v___x_1475_; uint8_t v___x_1476_; 
v___x_1419_ = l_Lean_IR_declMapExt;
v_toEnvExtension_1420_ = lean_ctor_get(v___x_1419_, 0);
v_name_1421_ = lean_ctor_get(v___x_1419_, 1);
v_asyncMode_1422_ = lean_ctor_get(v_toEnvExtension_1420_, 2);
v___x_1423_ = lean_obj_once(&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0, &l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0_once, _init_l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0);
v___x_1471_ = lean_unsigned_to_nat(0u);
v___x_1472_ = ((lean_object*)(l_Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0___closed__0));
v___x_1473_ = l_Lean_SimplePersistentEnvExtension_getEntries___redArg(v___x_1423_, v___x_1419_, v_env_1418_, v_asyncMode_1422_);
v_irDecls_1474_ = l_List_foldl___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__1(v___x_1472_, v___x_1473_);
v___x_1475_ = lean_array_get_size(v_irDecls_1474_);
v___x_1476_ = lean_nat_dec_eq(v___x_1475_, v___x_1471_);
if (v___x_1476_ == 0)
{
lean_object* v___f_1477_; lean_object* v___y_1479_; lean_object* v___y_1480_; lean_object* v___x_1488_; lean_object* v___x_1489_; lean_object* v___y_1491_; uint8_t v___x_1493_; 
v___f_1477_ = ((lean_object*)(l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__0_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_));
v___x_1488_ = lean_unsigned_to_nat(1u);
v___x_1489_ = lean_nat_sub(v___x_1475_, v___x_1488_);
v___x_1493_ = lean_nat_dec_le(v___x_1471_, v___x_1489_);
if (v___x_1493_ == 0)
{
lean_inc(v___x_1489_);
v___y_1491_ = v___x_1489_;
goto v___jp_1490_;
}
else
{
v___y_1491_ = v___x_1471_;
goto v___jp_1490_;
}
v___jp_1478_:
{
size_t v___x_1481_; lean_object* v___x_1482_; uint8_t v___x_1483_; 
v___x_1481_ = lean_usize_of_nat(v___x_1475_);
v___x_1482_ = lean_usize_to_nat(v___x_1481_);
v___x_1483_ = lean_nat_dec_eq(v___x_1482_, v___x_1475_);
lean_dec(v___x_1482_);
if (v___x_1483_ == 0)
{
lean_object* v___x_1484_; 
v___x_1484_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_1477_, v___x_1475_, v_irDecls_1474_, v___y_1479_, v___y_1480_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_1480_);
v___y_1425_ = v___x_1484_;
goto v___jp_1424_;
}
else
{
size_t v_lo_1485_; size_t v_hi_1486_; lean_object* v___x_1487_; 
v_lo_1485_ = lean_usize_of_nat(v___y_1479_);
lean_dec(v___y_1479_);
v_hi_1486_ = lean_usize_of_nat(v___y_1480_);
lean_dec(v___y_1480_);
v___x_1487_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2___redArg(v_irDecls_1474_, v_lo_1485_, v_hi_1486_, v_lo_1485_, v_lo_1485_);
v___y_1425_ = v___x_1487_;
goto v___jp_1424_;
}
}
v___jp_1490_:
{
uint8_t v___x_1492_; 
v___x_1492_ = lean_nat_dec_le(v___y_1491_, v___x_1489_);
if (v___x_1492_ == 0)
{
lean_dec(v___x_1489_);
lean_inc(v___y_1491_);
v___y_1479_ = v___y_1491_;
v___y_1480_ = v___y_1491_;
goto v___jp_1478_;
}
else
{
v___y_1479_ = v___y_1491_;
v___y_1480_ = v___x_1489_;
goto v___jp_1478_;
}
}
}
else
{
v___y_1425_ = v_irDecls_1474_;
goto v___jp_1424_;
}
v___jp_1424_:
{
lean_object* v___x_1426_; lean_object* v_ext_1427_; lean_object* v_toEnvExtension_1428_; lean_object* v_name_1429_; lean_object* v_exportEntriesFn_1430_; lean_object* v_asyncMode_1431_; lean_object* v___x_1432_; uint8_t v___x_1433_; lean_object* v___x_1434_; lean_object* v___x_1435_; lean_object* v_state_1436_; lean_object* v___x_1438_; uint8_t v_isShared_1439_; uint8_t v_isSharedCheck_1469_; 
v___x_1426_ = l_Lean_regularInitAttr;
v_ext_1427_ = lean_ctor_get(v___x_1426_, 1);
v_toEnvExtension_1428_ = lean_ctor_get(v_ext_1427_, 0);
v_name_1429_ = lean_ctor_get(v_ext_1427_, 1);
v_exportEntriesFn_1430_ = lean_ctor_get(v_ext_1427_, 4);
v_asyncMode_1431_ = lean_ctor_get(v_toEnvExtension_1428_, 2);
v___x_1432_ = lean_box(0);
v___x_1433_ = 0;
v___x_1434_ = lean_obj_once(&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__2, &l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__2_once, _init_l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__2);
v___x_1435_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1434_, v_toEnvExtension_1428_, v_env_1418_, v_asyncMode_1431_, v___x_1432_, v___x_1433_);
v_state_1436_ = lean_ctor_get(v___x_1435_, 1);
v_isSharedCheck_1469_ = !lean_is_exclusive(v___x_1435_);
if (v_isSharedCheck_1469_ == 0)
{
lean_object* v_unused_1470_; 
v_unused_1470_ = lean_ctor_get(v___x_1435_, 0);
lean_dec(v_unused_1470_);
v___x_1438_ = v___x_1435_;
v_isShared_1439_ = v_isSharedCheck_1469_;
goto v_resetjp_1437_;
}
else
{
lean_inc(v_state_1436_);
lean_dec(v___x_1435_);
v___x_1438_ = lean_box(0);
v_isShared_1439_ = v_isSharedCheck_1469_;
goto v_resetjp_1437_;
}
v_resetjp_1437_:
{
lean_object* v___x_1440_; lean_object* v_private_1441_; lean_object* v___x_1442_; lean_object* v_toEnvExtension_1443_; lean_object* v_name_1444_; lean_object* v_exportEntriesFn_1445_; lean_object* v_asyncMode_1446_; lean_object* v___x_1447_; lean_object* v___x_1448_; lean_object* v_state_1449_; lean_object* v___x_1451_; uint8_t v_isShared_1452_; uint8_t v_isSharedCheck_1467_; 
lean_inc_ref(v_exportEntriesFn_1430_);
lean_inc_ref(v_env_1418_);
v___x_1440_ = lean_apply_2(v_exportEntriesFn_1430_, v_env_1418_, v_state_1436_);
v_private_1441_ = lean_ctor_get(v___x_1440_, 2);
lean_inc(v_private_1441_);
lean_dec_ref(v___x_1440_);
v___x_1442_ = l___private_Lean_Compiler_ModPkgExt_0__Lean_modPkgExt;
v_toEnvExtension_1443_ = lean_ctor_get(v___x_1442_, 0);
v_name_1444_ = lean_ctor_get(v___x_1442_, 1);
v_exportEntriesFn_1445_ = lean_ctor_get(v___x_1442_, 4);
v_asyncMode_1446_ = lean_ctor_get(v_toEnvExtension_1443_, 2);
v___x_1447_ = lean_obj_once(&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__3, &l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__3_once, _init_l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__3);
v___x_1448_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1447_, v_toEnvExtension_1443_, v_env_1418_, v_asyncMode_1446_, v___x_1432_, v___x_1433_);
v_state_1449_ = lean_ctor_get(v___x_1448_, 1);
v_isSharedCheck_1467_ = !lean_is_exclusive(v___x_1448_);
if (v_isSharedCheck_1467_ == 0)
{
lean_object* v_unused_1468_; 
v_unused_1468_ = lean_ctor_get(v___x_1448_, 0);
lean_dec(v_unused_1468_);
v___x_1451_ = v___x_1448_;
v_isShared_1452_ = v_isSharedCheck_1467_;
goto v_resetjp_1450_;
}
else
{
lean_inc(v_state_1449_);
lean_dec(v___x_1448_);
v___x_1451_ = lean_box(0);
v_isShared_1452_ = v_isSharedCheck_1467_;
goto v_resetjp_1450_;
}
v_resetjp_1450_:
{
lean_object* v___x_1453_; lean_object* v_private_1454_; lean_object* v___x_1456_; 
lean_inc_ref(v_exportEntriesFn_1445_);
v___x_1453_ = lean_apply_2(v_exportEntriesFn_1445_, v_env_1418_, v_state_1449_);
v_private_1454_ = lean_ctor_get(v___x_1453_, 2);
lean_inc(v_private_1454_);
lean_dec_ref(v___x_1453_);
lean_inc(v_name_1421_);
if (v_isShared_1452_ == 0)
{
lean_ctor_set(v___x_1451_, 1, v___y_1425_);
lean_ctor_set(v___x_1451_, 0, v_name_1421_);
v___x_1456_ = v___x_1451_;
goto v_reusejp_1455_;
}
else
{
lean_object* v_reuseFailAlloc_1466_; 
v_reuseFailAlloc_1466_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1466_, 0, v_name_1421_);
lean_ctor_set(v_reuseFailAlloc_1466_, 1, v___y_1425_);
v___x_1456_ = v_reuseFailAlloc_1466_;
goto v_reusejp_1455_;
}
v_reusejp_1455_:
{
lean_object* v___x_1458_; 
lean_inc(v_name_1429_);
if (v_isShared_1439_ == 0)
{
lean_ctor_set(v___x_1438_, 1, v_private_1441_);
lean_ctor_set(v___x_1438_, 0, v_name_1429_);
v___x_1458_ = v___x_1438_;
goto v_reusejp_1457_;
}
else
{
lean_object* v_reuseFailAlloc_1465_; 
v_reuseFailAlloc_1465_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1465_, 0, v_name_1429_);
lean_ctor_set(v_reuseFailAlloc_1465_, 1, v_private_1441_);
v___x_1458_ = v_reuseFailAlloc_1465_;
goto v_reusejp_1457_;
}
v_reusejp_1457_:
{
lean_object* v___x_1459_; lean_object* v___x_1460_; lean_object* v___x_1461_; lean_object* v___x_1462_; lean_object* v___x_1463_; lean_object* v___x_1464_; 
lean_inc(v_name_1444_);
v___x_1459_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1459_, 0, v_name_1444_);
lean_ctor_set(v___x_1459_, 1, v_private_1454_);
v___x_1460_ = lean_unsigned_to_nat(3u);
v___x_1461_ = lean_mk_empty_array_with_capacity(v___x_1460_);
v___x_1462_ = lean_array_push(v___x_1461_, v___x_1456_);
v___x_1463_ = lean_array_push(v___x_1462_, v___x_1458_);
v___x_1464_ = lean_array_push(v___x_1463_, v___x_1459_);
return v___x_1464_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_go___at___00Lean_findSortedByNameCore_x3f___at___00Lean_IR_findEnvDecl_spec__1_spec__2___redArg(lean_object* v_entries_1494_, lean_object* v_declName_1495_, lean_object* v_lo_1496_, lean_object* v_hi_1497_){
_start:
{
lean_object* v___x_1498_; lean_object* v___x_1499_; lean_object* v_m_1500_; lean_object* v_e_1501_; lean_object* v___y_1503_; lean_object* v_f_1517_; 
v___x_1498_ = lean_nat_add(v_lo_1496_, v_hi_1497_);
v___x_1499_ = lean_unsigned_to_nat(1u);
v_m_1500_ = lean_nat_shiftr(v___x_1498_, v___x_1499_);
lean_dec(v___x_1498_);
v_e_1501_ = lean_array_fget_borrowed(v_entries_1494_, v_m_1500_);
v_f_1517_ = lean_ctor_get(v_e_1501_, 0);
v___y_1503_ = v_f_1517_;
goto v___jp_1502_;
v___jp_1502_:
{
uint8_t v___x_1504_; 
v___x_1504_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v___y_1503_, v_declName_1495_);
switch(v___x_1504_)
{
case 0:
{
uint8_t v___x_1505_; 
lean_dec(v_lo_1496_);
v___x_1505_ = lean_nat_dec_lt(v_m_1500_, v_hi_1497_);
if (v___x_1505_ == 0)
{
lean_object* v___x_1506_; 
lean_dec(v_m_1500_);
lean_dec(v_hi_1497_);
v___x_1506_ = lean_box(0);
return v___x_1506_;
}
else
{
lean_object* v___x_1507_; 
v___x_1507_ = lean_nat_add(v_m_1500_, v___x_1499_);
lean_dec(v_m_1500_);
v_lo_1496_ = v___x_1507_;
goto _start;
}
}
case 1:
{
lean_object* v___x_1509_; 
lean_dec(v_m_1500_);
lean_dec(v_hi_1497_);
lean_dec(v_lo_1496_);
lean_inc(v_e_1501_);
v___x_1509_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1509_, 0, v_e_1501_);
return v___x_1509_;
}
case 2:
{
lean_object* v___x_1510_; uint8_t v___x_1511_; 
lean_dec(v_hi_1497_);
v___x_1510_ = lean_unsigned_to_nat(0u);
v___x_1511_ = lean_nat_dec_eq(v_m_1500_, v___x_1510_);
if (v___x_1511_ == 0)
{
lean_object* v___x_1512_; uint8_t v___x_1513_; 
v___x_1512_ = lean_nat_sub(v_m_1500_, v___x_1499_);
lean_dec(v_m_1500_);
v___x_1513_ = lean_nat_dec_lt(v___x_1512_, v_lo_1496_);
if (v___x_1513_ == 0)
{
v_hi_1497_ = v___x_1512_;
goto _start;
}
else
{
lean_object* v___x_1515_; 
lean_dec(v___x_1512_);
lean_dec(v_lo_1496_);
v___x_1515_ = lean_box(0);
return v___x_1515_;
}
}
else
{
lean_object* v___x_1516_; 
lean_dec(v_m_1500_);
lean_dec(v_lo_1496_);
v___x_1516_ = lean_box(0);
return v___x_1516_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_go___at___00Lean_findSortedByNameCore_x3f___at___00Lean_IR_findEnvDecl_spec__1_spec__2___redArg___boxed(lean_object* v_entries_1518_, lean_object* v_declName_1519_, lean_object* v_lo_1520_, lean_object* v_hi_1521_){
_start:
{
lean_object* v_res_1522_; 
v_res_1522_ = l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_go___at___00Lean_findSortedByNameCore_x3f___at___00Lean_IR_findEnvDecl_spec__1_spec__2___redArg(v_entries_1518_, v_declName_1519_, v_lo_1520_, v_hi_1521_);
lean_dec(v_declName_1519_);
lean_dec_ref(v_entries_1518_);
return v_res_1522_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_goUSize___at___00Lean_findSortedByNameCore_x3f___at___00Lean_IR_findEnvDecl_spec__1_spec__3___redArg(lean_object* v_entries_1523_, lean_object* v_declName_1524_, size_t v_lo_1525_, size_t v_hi_1526_){
_start:
{
size_t v___x_1527_; size_t v___x_1528_; size_t v_m_1529_; lean_object* v_e_1530_; lean_object* v___y_1532_; lean_object* v_f_1543_; 
v___x_1527_ = lean_usize_add(v_lo_1525_, v_hi_1526_);
v___x_1528_ = ((size_t)1ULL);
v_m_1529_ = lean_usize_shift_right(v___x_1527_, v___x_1528_);
v_e_1530_ = lean_array_uget_borrowed(v_entries_1523_, v_m_1529_);
v_f_1543_ = lean_ctor_get(v_e_1530_, 0);
v___y_1532_ = v_f_1543_;
goto v___jp_1531_;
v___jp_1531_:
{
uint8_t v___x_1533_; 
v___x_1533_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v___y_1532_, v_declName_1524_);
switch(v___x_1533_)
{
case 0:
{
size_t v___x_1534_; uint8_t v___x_1535_; 
v___x_1534_ = lean_usize_add(v_m_1529_, v___x_1528_);
v___x_1535_ = lean_usize_dec_le(v___x_1534_, v_hi_1526_);
if (v___x_1535_ == 0)
{
lean_object* v___x_1536_; 
v___x_1536_ = lean_box(0);
return v___x_1536_;
}
else
{
v_lo_1525_ = v___x_1534_;
goto _start;
}
}
case 1:
{
lean_object* v___x_1538_; 
lean_inc(v_e_1530_);
v___x_1538_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1538_, 0, v_e_1530_);
return v___x_1538_;
}
case 2:
{
uint8_t v___x_1539_; 
v___x_1539_ = lean_usize_dec_lt(v_lo_1525_, v_m_1529_);
if (v___x_1539_ == 0)
{
lean_object* v___x_1540_; 
v___x_1540_ = lean_box(0);
return v___x_1540_;
}
else
{
size_t v___x_1541_; 
v___x_1541_ = lean_usize_sub(v_m_1529_, v___x_1528_);
v_hi_1526_ = v___x_1541_;
goto _start;
}
}
default: LEAN_UNREACHABLE();
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_goUSize___at___00Lean_findSortedByNameCore_x3f___at___00Lean_IR_findEnvDecl_spec__1_spec__3___redArg___boxed(lean_object* v_entries_1544_, lean_object* v_declName_1545_, lean_object* v_lo_1546_, lean_object* v_hi_1547_){
_start:
{
size_t v_lo_boxed_1548_; size_t v_hi_boxed_1549_; lean_object* v_res_1550_; 
v_lo_boxed_1548_ = lean_unbox_usize(v_lo_1546_);
lean_dec(v_lo_1546_);
v_hi_boxed_1549_ = lean_unbox_usize(v_hi_1547_);
lean_dec(v_hi_1547_);
v_res_1550_ = l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_goUSize___at___00Lean_findSortedByNameCore_x3f___at___00Lean_IR_findEnvDecl_spec__1_spec__3___redArg(v_entries_1544_, v_declName_1545_, v_lo_boxed_1548_, v_hi_boxed_1549_);
lean_dec(v_declName_1545_);
lean_dec_ref(v_entries_1544_);
return v_res_1550_;
}
}
LEAN_EXPORT lean_object* l_Lean_findSortedByNameCore_x3f___at___00Lean_IR_findEnvDecl_spec__1(lean_object* v_entries_1551_, lean_object* v_declName_1552_){
_start:
{
lean_object* v___x_1553_; lean_object* v___x_1554_; uint8_t v___x_1555_; 
v___x_1553_ = lean_unsigned_to_nat(0u);
v___x_1554_ = lean_array_get_size(v_entries_1551_);
v___x_1555_ = lean_nat_dec_lt(v___x_1553_, v___x_1554_);
if (v___x_1555_ == 0)
{
lean_object* v___x_1556_; 
v___x_1556_ = lean_box(0);
return v___x_1556_;
}
else
{
lean_object* v___x_1557_; uint8_t v___x_1558_; 
v___x_1557_ = lean_unsigned_to_nat(2147483647u);
v___x_1558_ = lean_nat_dec_lt(v___x_1554_, v___x_1557_);
if (v___x_1558_ == 0)
{
lean_object* v___x_1559_; lean_object* v___x_1560_; lean_object* v___x_1561_; 
v___x_1559_ = lean_unsigned_to_nat(1u);
v___x_1560_ = lean_nat_sub(v___x_1554_, v___x_1559_);
v___x_1561_ = l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_go___at___00Lean_findSortedByNameCore_x3f___at___00Lean_IR_findEnvDecl_spec__1_spec__2___redArg(v_entries_1551_, v_declName_1552_, v___x_1553_, v___x_1560_);
return v___x_1561_;
}
else
{
size_t v___x_1562_; lean_object* v___x_1563_; lean_object* v___x_1564_; size_t v___x_1565_; lean_object* v___x_1566_; 
v___x_1562_ = ((size_t)0ULL);
v___x_1563_ = lean_unsigned_to_nat(1u);
v___x_1564_ = lean_nat_sub(v___x_1554_, v___x_1563_);
v___x_1565_ = lean_usize_of_nat(v___x_1564_);
lean_dec(v___x_1564_);
v___x_1566_ = l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_goUSize___at___00Lean_findSortedByNameCore_x3f___at___00Lean_IR_findEnvDecl_spec__1_spec__3___redArg(v_entries_1551_, v_declName_1552_, v___x_1562_, v___x_1565_);
return v___x_1566_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_findSortedByNameCore_x3f___at___00Lean_IR_findEnvDecl_spec__1___boxed(lean_object* v_entries_1567_, lean_object* v_declName_1568_){
_start:
{
lean_object* v_res_1569_; 
v_res_1569_ = l_Lean_findSortedByNameCore_x3f___at___00Lean_IR_findEnvDecl_spec__1(v_entries_1567_, v_declName_1568_);
lean_dec(v_declName_1568_);
lean_dec_ref(v_entries_1567_);
return v_res_1569_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_1570_, lean_object* v_vals_1571_, lean_object* v_k_1572_, lean_object* v_miss_1573_, size_t v_i_1574_){
_start:
{
size_t v___x_1575_; uint8_t v___x_1576_; 
v___x_1575_ = lean_array_size(v_keys_1570_);
v___x_1576_ = lean_usize_dec_lt(v_i_1574_, v___x_1575_);
if (v___x_1576_ == 0)
{
lean_inc(v_miss_1573_);
return v_miss_1573_;
}
else
{
lean_object* v_key_1577_; uint8_t v___x_1578_; 
v_key_1577_ = lean_array_uget_borrowed(v_keys_1570_, v_i_1574_);
v___x_1578_ = lean_name_eq(v_k_1572_, v_key_1577_);
if (v___x_1578_ == 0)
{
size_t v___x_1579_; size_t v___x_1580_; 
v___x_1579_ = ((size_t)1ULL);
v___x_1580_ = lean_usize_add(v_i_1574_, v___x_1579_);
v_i_1574_ = v___x_1580_;
goto _start;
}
else
{
lean_object* v___x_1582_; lean_object* v___x_1583_; 
v___x_1582_ = lean_array_uget_borrowed(v_vals_1571_, v_i_1574_);
lean_inc(v___x_1582_);
v___x_1583_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1583_, 0, v___x_1582_);
return v___x_1583_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_1584_, lean_object* v_vals_1585_, lean_object* v_k_1586_, lean_object* v_miss_1587_, lean_object* v_i_1588_){
_start:
{
size_t v_i_boxed_1589_; lean_object* v_res_1590_; 
v_i_boxed_1589_ = lean_unbox_usize(v_i_1588_);
lean_dec(v_i_1588_);
v_res_1590_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0_spec__1___redArg(v_keys_1584_, v_vals_1585_, v_k_1586_, v_miss_1587_, v_i_boxed_1589_);
lean_dec(v_miss_1587_);
lean_dec(v_k_1586_);
lean_dec_ref(v_vals_1585_);
lean_dec_ref(v_keys_1584_);
return v_res_1590_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0___redArg(lean_object* v_x_1591_, size_t v_x_1592_, lean_object* v_x_1593_){
_start:
{
if (lean_ptr_tag(v_x_1591_) == 0)
{
lean_object* v_es_1594_; lean_object* v___x_1595_; size_t v___x_1596_; size_t v___x_1597_; lean_object* v_j_1598_; lean_object* v___x_1599_; 
v_es_1594_ = lean_ctor_get(v_x_1591_, 0);
v___x_1595_ = lean_box(2);
v___x_1596_ = ((size_t)31ULL);
v___x_1597_ = lean_usize_land(v_x_1592_, v___x_1596_);
v_j_1598_ = lean_usize_to_nat(v___x_1597_);
v___x_1599_ = lean_array_get_borrowed(v___x_1595_, v_es_1594_, v_j_1598_);
lean_dec(v_j_1598_);
switch(lean_obj_tag(v___x_1599_))
{
case 0:
{
lean_object* v_key_1600_; lean_object* v_val_1601_; uint8_t v___x_1602_; 
v_key_1600_ = lean_ctor_get(v___x_1599_, 0);
v_val_1601_ = lean_ctor_get(v___x_1599_, 1);
v___x_1602_ = lean_name_eq(v_x_1593_, v_key_1600_);
if (v___x_1602_ == 0)
{
lean_object* v___x_1603_; 
v___x_1603_ = lean_box(0);
return v___x_1603_;
}
else
{
lean_object* v___x_1604_; 
lean_inc(v_val_1601_);
v___x_1604_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1604_, 0, v_val_1601_);
return v___x_1604_;
}
}
case 1:
{
lean_object* v_node_1605_; size_t v___x_1606_; size_t v___x_1607_; 
v_node_1605_ = lean_ctor_get(v___x_1599_, 0);
v___x_1606_ = ((size_t)5ULL);
v___x_1607_ = lean_usize_shift_right(v_x_1592_, v___x_1606_);
v_x_1591_ = v_node_1605_;
v_x_1592_ = v___x_1607_;
goto _start;
}
case 2:
{
lean_object* v___x_1609_; 
v___x_1609_ = lean_box(0);
return v___x_1609_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_1610_; lean_object* v_vs_1611_; lean_object* v___x_1612_; size_t v_i_1613_; lean_object* v___x_1614_; 
v_ks_1610_ = lean_ctor_get(v_x_1591_, 0);
v_vs_1611_ = lean_ctor_get(v_x_1591_, 1);
v___x_1612_ = lean_box(0);
v_i_1613_ = ((size_t)0ULL);
v___x_1614_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0_spec__1___redArg(v_ks_1610_, v_vs_1611_, v_x_1593_, v___x_1612_, v_i_1613_);
return v___x_1614_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0___redArg___boxed(lean_object* v_x_1615_, lean_object* v_x_1616_, lean_object* v_x_1617_){
_start:
{
size_t v_x_503__boxed_1618_; lean_object* v_res_1619_; 
v_x_503__boxed_1618_ = lean_unbox_usize(v_x_1616_);
lean_dec(v_x_1616_);
v_res_1619_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0___redArg(v_x_1615_, v_x_503__boxed_1618_, v_x_1617_);
lean_dec(v_x_1617_);
lean_dec_ref(v_x_1615_);
return v_res_1619_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0___redArg(lean_object* v_x_1620_, lean_object* v_x_1621_){
_start:
{
uint64_t v___y_1623_; 
if (lean_obj_tag(v_x_1621_) == 0)
{
uint64_t v___x_1626_; 
v___x_1626_ = 1723ULL;
v___y_1623_ = v___x_1626_;
goto v___jp_1622_;
}
else
{
uint64_t v_hash_1627_; 
v_hash_1627_ = lean_ctor_get_uint64(v_x_1621_, sizeof(void*)*2);
v___y_1623_ = v_hash_1627_;
goto v___jp_1622_;
}
v___jp_1622_:
{
size_t v___x_1624_; lean_object* v___x_1625_; 
v___x_1624_ = lean_uint64_to_usize(v___y_1623_);
v___x_1625_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0___redArg(v_x_1620_, v___x_1624_, v_x_1621_);
return v___x_1625_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0___redArg___boxed(lean_object* v_x_1628_, lean_object* v_x_1629_){
_start:
{
lean_object* v_res_1630_; 
v_res_1630_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0___redArg(v_x_1628_, v_x_1629_);
lean_dec(v_x_1629_);
lean_dec_ref(v_x_1628_);
return v_res_1630_;
}
}
static lean_object* _init_l_Lean_IR_findEnvDecl___closed__0(void){
_start:
{
lean_object* v___x_1631_; lean_object* v___x_1632_; 
v___x_1631_ = lean_obj_once(&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0, &l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0_once, _init_l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0);
v___x_1632_ = lean_thunk_pure(v___x_1631_);
return v___x_1632_;
}
}
static lean_object* _init_l_Lean_IR_findEnvDecl___closed__1(void){
_start:
{
lean_object* v___x_1633_; lean_object* v___x_1634_; lean_object* v___x_1635_; 
v___x_1633_ = lean_obj_once(&l_Lean_IR_findEnvDecl___closed__0, &l_Lean_IR_findEnvDecl___closed__0_once, _init_l_Lean_IR_findEnvDecl___closed__0);
v___x_1634_ = lean_box(0);
v___x_1635_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1635_, 0, v___x_1634_);
lean_ctor_set(v___x_1635_, 1, v___x_1633_);
return v___x_1635_;
}
}
static lean_object* _init_l_Lean_IR_findEnvDecl___closed__2(void){
_start:
{
lean_object* v___x_1636_; lean_object* v___x_1637_; 
v___x_1636_ = lean_obj_once(&l_Lean_IR_findEnvDecl___closed__1, &l_Lean_IR_findEnvDecl___closed__1_once, _init_l_Lean_IR_findEnvDecl___closed__1);
v___x_1637_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_1636_);
return v___x_1637_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findEnvDecl(lean_object* v_env_1638_, lean_object* v_declName_1639_){
_start:
{
lean_object* v___x_1640_; lean_object* v___x_1641_; lean_object* v___x_1653_; 
v___x_1640_ = lean_obj_once(&l_Lean_IR_findEnvDecl___closed__1, &l_Lean_IR_findEnvDecl___closed__1_once, _init_l_Lean_IR_findEnvDecl___closed__1);
v___x_1641_ = l_Lean_IR_declMapExt;
v___x_1653_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1638_, v_declName_1639_);
if (!lean_is_scalar(v___x_1653_))
{
lean_object* v_val_1654_; lean_object* v___x_1655_; lean_object* v___x_1656_; 
v_val_1654_ = lean_ctor_get(v___x_1653_, 0);
lean_inc(v_val_1654_);
lean_dec_ref_known(v___x_1653_, 1);
v___x_1655_ = l_Lean_PersistentEnvExtension_getModuleIREntries___redArg(v___x_1640_, v___x_1641_, v_env_1638_, v_val_1654_);
v___x_1656_ = l_Lean_findSortedByNameCore_x3f___at___00Lean_IR_findEnvDecl_spec__1(v___x_1655_, v_declName_1639_);
lean_dec_ref(v___x_1655_);
if (!lean_is_scalar(v___x_1656_))
{
lean_dec(v_val_1654_);
return v___x_1656_;
}
else
{
uint8_t v___x_1657_; lean_object* v___x_1658_; lean_object* v___x_1659_; 
v___x_1657_ = 0;
v___x_1658_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_1640_, v___x_1641_, v_env_1638_, v_val_1654_, v___x_1657_);
lean_dec(v_val_1654_);
v___x_1659_ = l_Lean_findSortedByNameCore_x3f___at___00Lean_IR_findEnvDecl_spec__1(v___x_1658_, v_declName_1639_);
lean_dec_ref(v___x_1658_);
if (!lean_is_scalar(v___x_1659_))
{
return v___x_1659_;
}
else
{
goto v___jp_1642_;
}
}
}
else
{
goto v___jp_1642_;
}
v___jp_1642_:
{
lean_object* v_toEnvExtension_1643_; lean_object* v_asyncMode_1644_; lean_object* v___x_1645_; uint8_t v___x_1646_; lean_object* v___x_1647_; lean_object* v___x_1648_; lean_object* v_state_1649_; lean_object* v_snd_1650_; lean_object* v___x_1651_; lean_object* v___x_1652_; 
v_toEnvExtension_1643_ = lean_ctor_get(v___x_1641_, 0);
v_asyncMode_1644_ = lean_ctor_get(v_toEnvExtension_1643_, 2);
v___x_1645_ = lean_box(0);
v___x_1646_ = 0;
v___x_1647_ = lean_obj_once(&l_Lean_IR_findEnvDecl___closed__2, &l_Lean_IR_findEnvDecl___closed__2_once, _init_l_Lean_IR_findEnvDecl___closed__2);
v___x_1648_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1647_, v_toEnvExtension_1643_, v_env_1638_, v_asyncMode_1644_, v___x_1645_, v___x_1646_);
v_state_1649_ = lean_ctor_get(v___x_1648_, 1);
lean_inc(v_state_1649_);
lean_dec(v___x_1648_);
v_snd_1650_ = lean_ctor_get(v_state_1649_, 1);
lean_inc(v_snd_1650_);
lean_dec(v_state_1649_);
v___x_1651_ = lean_thunk_get_own(v_snd_1650_);
lean_dec(v_snd_1650_);
v___x_1652_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0___redArg(v___x_1651_, v_declName_1639_);
lean_dec(v___x_1651_);
return v___x_1652_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findEnvDecl___boxed(lean_object* v_env_1660_, lean_object* v_declName_1661_){
_start:
{
lean_object* v_res_1662_; 
v_res_1662_ = l_Lean_IR_findEnvDecl(v_env_1660_, v_declName_1661_);
lean_dec(v_declName_1661_);
lean_dec_ref(v_env_1660_);
return v_res_1662_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0(lean_object* v_00_u03b2_1663_, lean_object* v_x_1664_, lean_object* v_x_1665_){
_start:
{
lean_object* v___x_1666_; 
v___x_1666_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0___redArg(v_x_1664_, v_x_1665_);
return v___x_1666_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0___boxed(lean_object* v_00_u03b2_1667_, lean_object* v_x_1668_, lean_object* v_x_1669_){
_start:
{
lean_object* v_res_1670_; 
v_res_1670_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0(v_00_u03b2_1667_, v_x_1668_, v_x_1669_);
lean_dec(v_x_1669_);
lean_dec_ref(v_x_1668_);
return v_res_1670_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0(lean_object* v_00_u03b2_1671_, lean_object* v_x_1672_, size_t v_x_1673_, lean_object* v_x_1674_){
_start:
{
lean_object* v___x_1675_; 
v___x_1675_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0___redArg(v_x_1672_, v_x_1673_, v_x_1674_);
return v___x_1675_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1676_, lean_object* v_x_1677_, lean_object* v_x_1678_, lean_object* v_x_1679_){
_start:
{
size_t v_x_630__boxed_1680_; lean_object* v_res_1681_; 
v_x_630__boxed_1680_ = lean_unbox_usize(v_x_1678_);
lean_dec(v_x_1678_);
v_res_1681_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0(v_00_u03b2_1676_, v_x_1677_, v_x_630__boxed_1680_, v_x_1679_);
lean_dec(v_x_1679_);
lean_dec_ref(v_x_1677_);
return v_res_1681_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_go___at___00Lean_findSortedByNameCore_x3f___at___00Lean_IR_findEnvDecl_spec__1_spec__2(lean_object* v_entries_1682_, lean_object* v_declName_1683_, lean_object* v_lo_1684_, lean_object* v_hi_1685_, lean_object* v_hlo_1686_, lean_object* v_hhi_1687_){
_start:
{
lean_object* v___x_1688_; 
v___x_1688_ = l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_go___at___00Lean_findSortedByNameCore_x3f___at___00Lean_IR_findEnvDecl_spec__1_spec__2___redArg(v_entries_1682_, v_declName_1683_, v_lo_1684_, v_hi_1685_);
return v___x_1688_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_go___at___00Lean_findSortedByNameCore_x3f___at___00Lean_IR_findEnvDecl_spec__1_spec__2___boxed(lean_object* v_entries_1689_, lean_object* v_declName_1690_, lean_object* v_lo_1691_, lean_object* v_hi_1692_, lean_object* v_hlo_1693_, lean_object* v_hhi_1694_){
_start:
{
lean_object* v_res_1695_; 
v_res_1695_ = l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_go___at___00Lean_findSortedByNameCore_x3f___at___00Lean_IR_findEnvDecl_spec__1_spec__2(v_entries_1689_, v_declName_1690_, v_lo_1691_, v_hi_1692_, v_hlo_1693_, v_hhi_1694_);
lean_dec(v_declName_1690_);
lean_dec_ref(v_entries_1689_);
return v_res_1695_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_goUSize___at___00Lean_findSortedByNameCore_x3f___at___00Lean_IR_findEnvDecl_spec__1_spec__3(lean_object* v_entries_1696_, lean_object* v_declName_1697_, lean_object* v_hsize_1698_, size_t v_lo_1699_, size_t v_hi_1700_, lean_object* v_hlo_1701_, lean_object* v_hhi_1702_){
_start:
{
lean_object* v___x_1703_; 
v___x_1703_ = l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_goUSize___at___00Lean_findSortedByNameCore_x3f___at___00Lean_IR_findEnvDecl_spec__1_spec__3___redArg(v_entries_1696_, v_declName_1697_, v_lo_1699_, v_hi_1700_);
return v___x_1703_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_goUSize___at___00Lean_findSortedByNameCore_x3f___at___00Lean_IR_findEnvDecl_spec__1_spec__3___boxed(lean_object* v_entries_1704_, lean_object* v_declName_1705_, lean_object* v_hsize_1706_, lean_object* v_lo_1707_, lean_object* v_hi_1708_, lean_object* v_hlo_1709_, lean_object* v_hhi_1710_){
_start:
{
size_t v_lo_boxed_1711_; size_t v_hi_boxed_1712_; lean_object* v_res_1713_; 
v_lo_boxed_1711_ = lean_unbox_usize(v_lo_1707_);
lean_dec(v_lo_1707_);
v_hi_boxed_1712_ = lean_unbox_usize(v_hi_1708_);
lean_dec(v_hi_1708_);
v_res_1713_ = l___private_Lean_EnvExtension_0__Lean_findSortedByNameCore_x3f_goUSize___at___00Lean_findSortedByNameCore_x3f___at___00Lean_IR_findEnvDecl_spec__1_spec__3(v_entries_1704_, v_declName_1705_, v_hsize_1706_, v_lo_boxed_1711_, v_hi_boxed_1712_, v_hlo_1709_, v_hhi_1710_);
lean_dec(v_declName_1705_);
lean_dec_ref(v_entries_1704_);
return v_res_1713_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1714_, lean_object* v_keys_1715_, lean_object* v_vals_1716_, lean_object* v_heq_1717_, lean_object* v_k_1718_, lean_object* v_miss_1719_, size_t v_i_1720_){
_start:
{
lean_object* v___x_1721_; 
v___x_1721_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0_spec__1___redArg(v_keys_1715_, v_vals_1716_, v_k_1718_, v_miss_1719_, v_i_1720_);
return v___x_1721_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1722_, lean_object* v_keys_1723_, lean_object* v_vals_1724_, lean_object* v_heq_1725_, lean_object* v_k_1726_, lean_object* v_miss_1727_, lean_object* v_i_1728_){
_start:
{
size_t v_i_boxed_1729_; lean_object* v_res_1730_; 
v_i_boxed_1729_ = lean_unbox_usize(v_i_1728_);
lean_dec(v_i_1728_);
v_res_1730_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0_spec__1(v_00_u03b2_1722_, v_keys_1723_, v_vals_1724_, v_heq_1725_, v_k_1726_, v_miss_1727_, v_i_boxed_1729_);
lean_dec(v_miss_1727_);
lean_dec(v_k_1726_);
lean_dec_ref(v_vals_1724_);
lean_dec_ref(v_keys_1723_);
return v_res_1730_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_decodeModIdx(lean_object* v_m_1731_){
_start:
{
lean_object* v___x_1732_; uint8_t v___x_1733_; 
v___x_1732_ = lean_unsigned_to_nat(0u);
v___x_1733_ = lean_nat_dec_eq(v_m_1731_, v___x_1732_);
if (v___x_1733_ == 0)
{
lean_object* v___x_1734_; lean_object* v___x_1735_; lean_object* v___x_1736_; 
v___x_1734_ = lean_unsigned_to_nat(1u);
v___x_1735_ = lean_nat_sub(v_m_1731_, v___x_1734_);
v___x_1736_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1736_, 0, v___x_1735_);
return v___x_1736_;
}
else
{
lean_object* v___x_1737_; 
v___x_1737_ = lean_box(0);
return v___x_1737_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_decodeModIdx___boxed(lean_object* v_m_1738_){
_start:
{
lean_object* v_res_1739_; 
v_res_1739_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_decodeModIdx(v_m_1738_);
lean_dec(v_m_1738_);
return v_res_1739_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findInterpDeclAt(lean_object* v_env_1740_, lean_object* v_modIdx_x3f_1741_, lean_object* v_declName_1742_){
_start:
{
lean_object* v___x_1743_; 
v___x_1743_ = lean_obj_once(&l_Lean_IR_findEnvDecl___closed__1, &l_Lean_IR_findEnvDecl___closed__1_once, _init_l_Lean_IR_findEnvDecl___closed__1);
if (!lean_is_scalar(v_modIdx_x3f_1741_))
{
lean_object* v_val_1755_; lean_object* v___x_1756_; lean_object* v___x_1757_; lean_object* v___x_1758_; 
v_val_1755_ = lean_ctor_get(v_modIdx_x3f_1741_, 0);
v___x_1756_ = l_Lean_IR_declMapExt;
v___x_1757_ = l_Lean_PersistentEnvExtension_getModuleIREntries___redArg(v___x_1743_, v___x_1756_, v_env_1740_, v_val_1755_);
v___x_1758_ = l_Lean_findSortedByNameCore_x3f___at___00Lean_IR_findEnvDecl_spec__1(v___x_1757_, v_declName_1742_);
lean_dec_ref(v___x_1757_);
if (!lean_is_scalar(v___x_1758_))
{
return v___x_1758_;
}
else
{
uint8_t v___x_1759_; lean_object* v___x_1760_; lean_object* v___x_1761_; 
v___x_1759_ = 0;
v___x_1760_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_1743_, v___x_1756_, v_env_1740_, v_val_1755_, v___x_1759_);
v___x_1761_ = l_Lean_findSortedByNameCore_x3f___at___00Lean_IR_findEnvDecl_spec__1(v___x_1760_, v_declName_1742_);
lean_dec_ref(v___x_1760_);
return v___x_1761_;
}
}
else
{
lean_object* v___x_1744_; lean_object* v_toEnvExtension_1745_; lean_object* v_asyncMode_1746_; lean_object* v___x_1747_; uint8_t v___x_1748_; lean_object* v___x_1749_; lean_object* v___x_1750_; lean_object* v_state_1751_; lean_object* v_snd_1752_; lean_object* v___x_1753_; lean_object* v___x_1754_; 
v___x_1744_ = l_Lean_IR_declMapExt;
v_toEnvExtension_1745_ = lean_ctor_get(v___x_1744_, 0);
v_asyncMode_1746_ = lean_ctor_get(v_toEnvExtension_1745_, 2);
v___x_1747_ = lean_box(0);
v___x_1748_ = 0;
v___x_1749_ = lean_obj_once(&l_Lean_IR_findEnvDecl___closed__2, &l_Lean_IR_findEnvDecl___closed__2_once, _init_l_Lean_IR_findEnvDecl___closed__2);
v___x_1750_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1749_, v_toEnvExtension_1745_, v_env_1740_, v_asyncMode_1746_, v___x_1747_, v___x_1748_);
v_state_1751_ = lean_ctor_get(v___x_1750_, 1);
lean_inc(v_state_1751_);
lean_dec(v___x_1750_);
v_snd_1752_ = lean_ctor_get(v_state_1751_, 1);
lean_inc(v_snd_1752_);
lean_dec(v_state_1751_);
v___x_1753_ = lean_thunk_get_own(v_snd_1752_);
lean_dec(v_snd_1752_);
v___x_1754_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0___redArg(v___x_1753_, v_declName_1742_);
lean_dec(v___x_1753_);
return v___x_1754_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findInterpDeclAt___boxed(lean_object* v_env_1762_, lean_object* v_modIdx_x3f_1763_, lean_object* v_declName_1764_){
_start:
{
lean_object* v_res_1765_; 
v_res_1765_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findInterpDeclAt(v_env_1762_, v_modIdx_x3f_1763_, v_declName_1764_);
lean_dec(v_declName_1764_);
lean_dec(v_modIdx_x3f_1763_);
lean_dec_ref(v_env_1762_);
return v_res_1765_;
}
}
LEAN_EXPORT lean_object* lean_ir_find_env_decl(lean_object* v_env_1766_, lean_object* v_declName_1767_){
_start:
{
lean_object* v_modIdx_x3f_1768_; lean_object* v___x_1769_; 
v_modIdx_x3f_1768_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1766_, v_declName_1767_);
v___x_1769_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findInterpDeclAt(v_env_1766_, v_modIdx_x3f_1768_, v_declName_1767_);
if (!lean_is_scalar(v___x_1769_))
{
if (!lean_is_scalar(v_modIdx_x3f_1768_))
{
lean_object* v_val_1781_; lean_object* v_val_1782_; lean_object* v___x_1784_; uint8_t v_isShared_1785_; uint8_t v_isSharedCheck_1792_; 
v_val_1781_ = lean_ctor_get(v___x_1769_, 0);
lean_inc(v_val_1781_);
lean_dec_ref_known(v___x_1769_, 1);
v_val_1782_ = lean_ctor_get(v_modIdx_x3f_1768_, 0);
v_isSharedCheck_1792_ = !lean_is_exclusive(v_modIdx_x3f_1768_);
if (v_isSharedCheck_1792_ == 0)
{
v___x_1784_ = v_modIdx_x3f_1768_;
v_isShared_1785_ = v_isSharedCheck_1792_;
goto v_resetjp_1783_;
}
else
{
lean_inc(v_val_1782_);
lean_dec(v_modIdx_x3f_1768_);
v___x_1784_ = lean_box(0);
v_isShared_1785_ = v_isSharedCheck_1792_;
goto v_resetjp_1783_;
}
v_resetjp_1783_:
{
lean_object* v___x_1786_; lean_object* v___x_1787_; lean_object* v___x_1788_; lean_object* v___x_1790_; 
v___x_1786_ = lean_unsigned_to_nat(1u);
v___x_1787_ = lean_nat_add(v_val_1782_, v___x_1786_);
lean_dec(v_val_1782_);
v___x_1788_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1788_, 0, v_val_1781_);
lean_ctor_set(v___x_1788_, 1, v___x_1787_);
if (v_isShared_1785_ == 0)
{
lean_ctor_set(v___x_1784_, 0, v___x_1788_);
v___x_1790_ = v___x_1784_;
goto v_reusejp_1789_;
}
else
{
lean_object* v_reuseFailAlloc_1791_; 
v_reuseFailAlloc_1791_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1791_, 0, v___x_1788_);
v___x_1790_ = v_reuseFailAlloc_1791_;
goto v_reusejp_1789_;
}
v_reusejp_1789_:
{
return v___x_1790_;
}
}
}
else
{
lean_object* v_val_1771_; lean_object* v___x_1773_; uint8_t v_isShared_1774_; uint8_t v_isSharedCheck_1780_; 
v_val_1771_ = lean_ctor_get(v___x_1769_, 0);
v_isSharedCheck_1780_ = !lean_is_exclusive(v___x_1769_);
if (v_isSharedCheck_1780_ == 0)
{
v___x_1773_ = v___x_1769_;
v_isShared_1774_ = v_isSharedCheck_1780_;
goto v_resetjp_1772_;
}
else
{
lean_inc(v_val_1771_);
lean_dec(v___x_1769_);
v___x_1773_ = lean_box(0);
v_isShared_1774_ = v_isSharedCheck_1780_;
goto v_resetjp_1772_;
}
v_resetjp_1772_:
{
lean_object* v___x_1775_; lean_object* v___x_1776_; lean_object* v___x_1778_; 
v___x_1775_ = lean_unsigned_to_nat(0u);
v___x_1776_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1776_, 0, v_val_1771_);
lean_ctor_set(v___x_1776_, 1, v___x_1775_);
if (v_isShared_1774_ == 0)
{
lean_ctor_set(v___x_1773_, 0, v___x_1776_);
v___x_1778_ = v___x_1773_;
goto v_reusejp_1777_;
}
else
{
lean_object* v_reuseFailAlloc_1779_; 
v_reuseFailAlloc_1779_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1779_, 0, v___x_1776_);
v___x_1778_ = v_reuseFailAlloc_1779_;
goto v_reusejp_1777_;
}
v_reusejp_1777_:
{
return v___x_1778_;
}
}
}
}
else
{
lean_object* v___x_1770_; 
lean_dec(v_modIdx_x3f_1768_);
v___x_1770_ = lean_box(0);
return v___x_1770_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findInterpDecl___boxed(lean_object* v_env_1793_, lean_object* v_declName_1794_){
_start:
{
lean_object* v_res_1795_; 
v_res_1795_ = lean_ir_find_env_decl(v_env_1793_, v_declName_1794_);
lean_dec(v_declName_1794_);
lean_dec_ref(v_env_1793_);
return v_res_1795_;
}
}
LEAN_EXPORT lean_object* lean_ir_find_env_decl_in(lean_object* v_env_1796_, lean_object* v_mod_1797_, lean_object* v_declName_1798_){
_start:
{
lean_object* v___x_1799_; 
v___x_1799_ = l_Lean_Environment_getModuleIdx_x3f(v_env_1796_, v_mod_1797_);
if (!lean_is_scalar(v___x_1799_))
{
lean_object* v_val_1812_; lean_object* v___x_1813_; 
v_val_1812_ = lean_ctor_get(v___x_1799_, 0);
lean_inc(v_val_1812_);
v___x_1813_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findInterpDeclAt(v_env_1796_, v___x_1799_, v_declName_1798_);
lean_dec_ref_known(v___x_1799_, 1);
if (!lean_is_scalar(v___x_1813_))
{
lean_object* v_val_1815_; lean_object* v___x_1817_; uint8_t v_isShared_1818_; uint8_t v_isSharedCheck_1825_; 
v_val_1815_ = lean_ctor_get(v___x_1813_, 0);
v_isSharedCheck_1825_ = !lean_is_exclusive(v___x_1813_);
if (v_isSharedCheck_1825_ == 0)
{
v___x_1817_ = v___x_1813_;
v_isShared_1818_ = v_isSharedCheck_1825_;
goto v_resetjp_1816_;
}
else
{
lean_inc(v_val_1815_);
lean_dec(v___x_1813_);
v___x_1817_ = lean_box(0);
v_isShared_1818_ = v_isSharedCheck_1825_;
goto v_resetjp_1816_;
}
v_resetjp_1816_:
{
lean_object* v___x_1819_; lean_object* v___x_1820_; lean_object* v___x_1821_; lean_object* v___x_1823_; 
v___x_1819_ = lean_unsigned_to_nat(1u);
v___x_1820_ = lean_nat_add(v_val_1812_, v___x_1819_);
lean_dec(v_val_1812_);
v___x_1821_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1821_, 0, v_val_1815_);
lean_ctor_set(v___x_1821_, 1, v___x_1820_);
if (v_isShared_1818_ == 0)
{
lean_ctor_set(v___x_1817_, 0, v___x_1821_);
v___x_1823_ = v___x_1817_;
goto v_reusejp_1822_;
}
else
{
lean_object* v_reuseFailAlloc_1824_; 
v_reuseFailAlloc_1824_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1824_, 0, v___x_1821_);
v___x_1823_ = v_reuseFailAlloc_1824_;
goto v_reusejp_1822_;
}
v_reusejp_1822_:
{
return v___x_1823_;
}
}
}
else
{
lean_object* v___x_1814_; 
lean_dec(v_val_1812_);
v___x_1814_ = lean_box(0);
return v___x_1814_;
}
}
else
{
lean_object* v___x_1800_; 
v___x_1800_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findInterpDeclAt(v_env_1796_, v___x_1799_, v_declName_1798_);
if (!lean_is_scalar(v___x_1800_))
{
lean_object* v_val_1802_; lean_object* v___x_1804_; uint8_t v_isShared_1805_; uint8_t v_isSharedCheck_1811_; 
v_val_1802_ = lean_ctor_get(v___x_1800_, 0);
v_isSharedCheck_1811_ = !lean_is_exclusive(v___x_1800_);
if (v_isSharedCheck_1811_ == 0)
{
v___x_1804_ = v___x_1800_;
v_isShared_1805_ = v_isSharedCheck_1811_;
goto v_resetjp_1803_;
}
else
{
lean_inc(v_val_1802_);
lean_dec(v___x_1800_);
v___x_1804_ = lean_box(0);
v_isShared_1805_ = v_isSharedCheck_1811_;
goto v_resetjp_1803_;
}
v_resetjp_1803_:
{
lean_object* v___x_1806_; lean_object* v___x_1807_; lean_object* v___x_1809_; 
v___x_1806_ = lean_unsigned_to_nat(0u);
v___x_1807_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1807_, 0, v_val_1802_);
lean_ctor_set(v___x_1807_, 1, v___x_1806_);
if (v_isShared_1805_ == 0)
{
lean_ctor_set(v___x_1804_, 0, v___x_1807_);
v___x_1809_ = v___x_1804_;
goto v_reusejp_1808_;
}
else
{
lean_object* v_reuseFailAlloc_1810_; 
v_reuseFailAlloc_1810_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1810_, 0, v___x_1807_);
v___x_1809_ = v_reuseFailAlloc_1810_;
goto v_reusejp_1808_;
}
v_reusejp_1808_:
{
return v___x_1809_;
}
}
}
else
{
lean_object* v___x_1801_; 
v___x_1801_ = lean_box(0);
return v___x_1801_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findInterpDeclIn___boxed(lean_object* v_env_1826_, lean_object* v_mod_1827_, lean_object* v_declName_1828_){
_start:
{
lean_object* v_res_1829_; 
v_res_1829_ = lean_ir_find_env_decl_in(v_env_1826_, v_mod_1827_, v_declName_1828_);
lean_dec(v_declName_1828_);
lean_dec(v_mod_1827_);
lean_dec_ref(v_env_1826_);
return v_res_1829_;
}
}
LEAN_EXPORT lean_object* lean_ir_find_env_decl_boxed_at(lean_object* v_env_1830_, lean_object* v_m_1831_, lean_object* v_declName_1832_){
_start:
{
lean_object* v___x_1833_; lean_object* v___x_1834_; lean_object* v___x_1835_; 
v___x_1833_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_decodeModIdx(v_m_1831_);
lean_inc(v_declName_1832_);
v___x_1834_ = l_Lean_Compiler_LCNF_mkBoxedName(v_declName_1832_);
v___x_1835_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findInterpDeclAt(v_env_1830_, v___x_1833_, v___x_1834_);
lean_dec(v___x_1834_);
lean_dec(v___x_1833_);
return v___x_1835_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findInterpDeclBoxedAt___boxed(lean_object* v_env_1836_, lean_object* v_m_1837_, lean_object* v_declName_1838_){
_start:
{
lean_object* v_res_1839_; 
v_res_1839_ = lean_ir_find_env_decl_boxed_at(v_env_1836_, v_m_1837_, v_declName_1838_);
lean_dec(v_declName_1838_);
lean_dec(v_m_1837_);
lean_dec_ref(v_env_1836_);
return v_res_1839_;
}
}
LEAN_EXPORT lean_object* lean_ir_get_symbol_stem_at(lean_object* v_env_1840_, lean_object* v_m_1841_, lean_object* v_declName_1842_){
_start:
{
lean_object* v___x_1843_; lean_object* v___x_1844_; 
v___x_1843_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_decodeModIdx(v_m_1841_);
v___x_1844_ = l_Lean_getSymbolStem(v_env_1840_, v_declName_1842_, v___x_1843_);
lean_dec(v___x_1843_);
return v___x_1844_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getInterpSymbolStemAt___boxed(lean_object* v_env_1845_, lean_object* v_m_1846_, lean_object* v_declName_1847_){
_start:
{
lean_object* v_res_1848_; 
v_res_1848_ = lean_ir_get_symbol_stem_at(v_env_1845_, v_m_1846_, v_declName_1847_);
lean_dec(v_declName_1847_);
lean_dec(v_m_1846_);
lean_dec_ref(v_env_1845_);
return v_res_1848_;
}
}
LEAN_EXPORT lean_object* lean_ir_get_module_name_at(lean_object* v_env_1849_, lean_object* v_m_1850_){
_start:
{
lean_object* v___x_1851_; 
v___x_1851_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_decodeModIdx(v_m_1850_);
if (!lean_is_scalar(v___x_1851_))
{
lean_object* v_val_1853_; lean_object* v___x_1854_; lean_object* v_moduleNames_1855_; lean_object* v___x_1856_; uint8_t v___x_1857_; 
v_val_1853_ = lean_ctor_get(v___x_1851_, 0);
lean_inc(v_val_1853_);
lean_dec_ref_known(v___x_1851_, 1);
v___x_1854_ = l_Lean_Environment_header(v_env_1849_);
v_moduleNames_1855_ = lean_ctor_get(v___x_1854_, 4);
lean_inc_ref(v_moduleNames_1855_);
lean_dec_ref(v___x_1854_);
v___x_1856_ = lean_array_get_size(v_moduleNames_1855_);
v___x_1857_ = lean_nat_dec_lt(v_val_1853_, v___x_1856_);
if (v___x_1857_ == 0)
{
lean_object* v___x_1858_; 
lean_dec_ref(v_moduleNames_1855_);
lean_dec(v_val_1853_);
v___x_1858_ = lean_box(0);
return v___x_1858_;
}
else
{
lean_object* v___x_1859_; 
v___x_1859_ = lean_array_fget(v_moduleNames_1855_, v_val_1853_);
lean_dec(v_val_1853_);
lean_dec_ref(v_moduleNames_1855_);
return v___x_1859_;
}
}
else
{
lean_object* v___x_1852_; 
v___x_1852_ = lean_box(0);
return v___x_1852_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getModuleNameAt___boxed(lean_object* v_env_1860_, lean_object* v_m_1861_){
_start:
{
lean_object* v_res_1862_; 
v_res_1862_ = lean_ir_get_module_name_at(v_env_1860_, v_m_1861_);
lean_dec(v_m_1861_);
lean_dec_ref(v_env_1860_);
return v_res_1862_;
}
}
LEAN_EXPORT lean_object* lean_ir_get_regular_init_fn_name_at(lean_object* v_env_1863_, lean_object* v_m_1864_, lean_object* v_declName_1865_){
_start:
{
lean_object* v___x_1866_; lean_object* v___x_1867_; lean_object* v___x_1868_; 
v___x_1866_ = l_Lean_regularInitAttr;
v___x_1867_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_decodeModIdx(v_m_1864_);
lean_inc(v_declName_1865_);
v___x_1868_ = l_Lean_getInitFnNameForCore_x3f(v_env_1863_, v___x_1866_, v_declName_1865_, v___x_1867_);
lean_dec(v___x_1867_);
return v___x_1868_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getInterpRegularInitFnNameAt___boxed(lean_object* v_env_1869_, lean_object* v_m_1870_, lean_object* v_declName_1871_){
_start:
{
lean_object* v_res_1872_; 
v_res_1872_ = lean_ir_get_regular_init_fn_name_at(v_env_1869_, v_m_1870_, v_declName_1871_);
lean_dec(v_declName_1871_);
lean_dec(v_m_1870_);
lean_dec_ref(v_env_1869_);
return v_res_1872_;
}
}
LEAN_EXPORT lean_object* lean_ir_get_init_fn_name_at(lean_object* v_env_1873_, lean_object* v_m_1874_, lean_object* v_declName_1875_){
_start:
{
lean_object* v_modIdx_x3f_1876_; lean_object* v___x_1877_; lean_object* v___x_1878_; 
v_modIdx_x3f_1876_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_decodeModIdx(v_m_1874_);
v___x_1877_ = l_Lean_builtinInitAttr;
lean_inc(v_declName_1875_);
v___x_1878_ = l_Lean_getInitFnNameForCore_x3f(v_env_1873_, v___x_1877_, v_declName_1875_, v_modIdx_x3f_1876_);
if (!lean_is_scalar(v___x_1878_))
{
lean_dec(v_modIdx_x3f_1876_);
return v___x_1878_;
}
else
{
lean_object* v___x_1879_; lean_object* v___x_1880_; 
v___x_1879_ = l_Lean_regularInitAttr;
lean_inc(v_declName_1875_);
v___x_1880_ = l_Lean_getInitFnNameForCore_x3f(v_env_1873_, v___x_1879_, v_declName_1875_, v_modIdx_x3f_1876_);
lean_dec(v_modIdx_x3f_1876_);
return v___x_1880_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getInterpInitFnNameAt___boxed(lean_object* v_env_1881_, lean_object* v_m_1882_, lean_object* v_declName_1883_){
_start:
{
lean_object* v_res_1884_; 
v_res_1884_ = lean_ir_get_init_fn_name_at(v_env_1881_, v_m_1882_, v_declName_1883_);
lean_dec(v_declName_1883_);
lean_dec(v_m_1882_);
lean_dec_ref(v_env_1881_);
return v_res_1884_;
}
}
LEAN_EXPORT lean_object* lean_ir_get_export_name_at(lean_object* v_env_1885_, lean_object* v_m_1886_, lean_object* v_declName_1887_){
_start:
{
lean_object* v___x_1888_; lean_object* v___x_1889_; lean_object* v___x_1890_; lean_object* v___x_1891_; 
v___x_1888_ = lean_box(0);
v___x_1889_ = l_Lean_exportAttr;
v___x_1890_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_decodeModIdx(v_m_1886_);
lean_inc(v_declName_1887_);
v___x_1891_ = l_Lean_ParametricAttribute_getParam_x3f___redArg(v___x_1888_, v___x_1889_, v_env_1885_, v_declName_1887_, v___x_1890_);
lean_dec(v___x_1890_);
return v___x_1891_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getInterpExportNameAt___boxed(lean_object* v_env_1892_, lean_object* v_m_1893_, lean_object* v_declName_1894_){
_start:
{
lean_object* v_res_1895_; 
v_res_1895_ = lean_ir_get_export_name_at(v_env_1892_, v_m_1893_, v_declName_1894_);
lean_dec(v_declName_1894_);
lean_dec(v_m_1893_);
lean_dec_ref(v_env_1892_);
return v_res_1895_;
}
}
LEAN_EXPORT lean_object* lean_ir_get_sorry_dep_at(lean_object* v_env_1896_, lean_object* v_m_1897_, lean_object* v_declName_1898_){
_start:
{
lean_object* v___x_1902_; lean_object* v___x_1903_; 
v___x_1902_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_decodeModIdx(v_m_1897_);
v___x_1903_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findInterpDeclAt(v_env_1896_, v___x_1902_, v_declName_1898_);
lean_dec(v___x_1902_);
if (lean_obj_tag(v___x_1903_) == 1)
{
lean_object* v_val_1904_; 
v_val_1904_ = lean_ctor_get(v___x_1903_, 0);
lean_inc(v_val_1904_);
lean_dec_ref_known(v___x_1903_, 1);
if (lean_obj_tag(v_val_1904_) == 0)
{
lean_object* v_info_1905_; lean_object* v_sorryDep_x3f_1906_; 
v_info_1905_ = lean_ctor_get(v_val_1904_, 4);
lean_inc_ref(v_info_1905_);
lean_dec_ref_known(v_val_1904_, 5);
v_sorryDep_x3f_1906_ = lean_ctor_get(v_info_1905_, 0);
lean_inc(v_sorryDep_x3f_1906_);
lean_dec_ref(v_info_1905_);
if (lean_obj_tag(v_sorryDep_x3f_1906_) == 1)
{
return v_sorryDep_x3f_1906_;
}
else
{
lean_dec(v_sorryDep_x3f_1906_);
goto v___jp_1899_;
}
}
else
{
lean_dec(v_val_1904_);
goto v___jp_1899_;
}
}
else
{
lean_dec(v___x_1903_);
goto v___jp_1899_;
}
v___jp_1899_:
{
lean_object* v___x_1900_; lean_object* v___x_1901_; 
v___x_1900_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_decodeModIdx(v_m_1897_);
lean_inc(v_declName_1898_);
v___x_1901_ = l_Lean_IR_findRecordedSorryDep_x3f(v_env_1896_, v_declName_1898_, v___x_1900_);
lean_dec(v___x_1900_);
return v___x_1901_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getInterpSorryDepAt___boxed(lean_object* v_env_1907_, lean_object* v_m_1908_, lean_object* v_declName_1909_){
_start:
{
lean_object* v_res_1910_; 
v_res_1910_ = lean_ir_get_sorry_dep_at(v_env_1907_, v_m_1908_, v_declName_1909_);
lean_dec(v_declName_1909_);
lean_dec(v_m_1908_);
lean_dec_ref(v_env_1907_);
return v_res_1910_;
}
}
LEAN_EXPORT uint8_t lean_has_compile_error(lean_object* v_env_1911_, lean_object* v_constName_1912_){
_start:
{
lean_object* v___x_1913_; 
v___x_1913_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1911_, v_constName_1912_);
if (!lean_is_scalar(v___x_1913_))
{
uint8_t v___x_1926_; 
lean_dec_ref_known(v___x_1913_, 1);
v___x_1926_ = 0;
return v___x_1926_;
}
else
{
lean_object* v___x_1914_; lean_object* v_toEnvExtension_1915_; lean_object* v_asyncMode_1916_; lean_object* v___x_1917_; uint8_t v___x_1918_; lean_object* v___x_1919_; lean_object* v___x_1920_; lean_object* v_state_1921_; lean_object* v_snd_1922_; lean_object* v___x_1923_; uint8_t v___x_1924_; 
v___x_1914_ = l_Lean_IR_declMapExt;
v_toEnvExtension_1915_ = lean_ctor_get(v___x_1914_, 0);
v_asyncMode_1916_ = lean_ctor_get(v_toEnvExtension_1915_, 2);
v___x_1917_ = lean_box(0);
v___x_1918_ = 0;
v___x_1919_ = lean_obj_once(&l_Lean_IR_findEnvDecl___closed__2, &l_Lean_IR_findEnvDecl___closed__2_once, _init_l_Lean_IR_findEnvDecl___closed__2);
v___x_1920_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1919_, v_toEnvExtension_1915_, v_env_1911_, v_asyncMode_1916_, v___x_1917_, v___x_1918_);
v_state_1921_ = lean_ctor_get(v___x_1920_, 1);
lean_inc(v_state_1921_);
lean_dec(v___x_1920_);
v_snd_1922_ = lean_ctor_get(v_state_1921_, 1);
lean_inc(v_snd_1922_);
lean_dec(v_state_1921_);
v___x_1923_ = lean_thunk_get_own(v_snd_1922_);
lean_dec(v_snd_1922_);
v___x_1924_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3___redArg(v___x_1923_, v_constName_1912_);
lean_dec(v___x_1923_);
if (v___x_1924_ == 0)
{
uint8_t v___x_1925_; 
v___x_1925_ = 1;
return v___x_1925_;
}
else
{
return v___x_1918_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_hasCompileError___boxed(lean_object* v_env_1927_, lean_object* v_constName_1928_){
_start:
{
uint8_t v_res_1929_; lean_object* v_r_1930_; 
v_res_1929_ = lean_has_compile_error(v_env_1927_, v_constName_1928_);
lean_dec(v_constName_1928_);
lean_dec_ref(v_env_1927_);
v_r_1930_ = lean_box(v_res_1929_);
return v_r_1930_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_findDecl___redArg(lean_object* v_n_1931_, lean_object* v_a_1932_){
_start:
{
lean_object* v___x_1934_; lean_object* v_env_1935_; lean_object* v___x_1936_; uint8_t v_tag_1937_; 
v___x_1934_ = lean_st_ref_get(v_a_1932_);
v_env_1935_ = lean_ctor_get(v___x_1934_, 0);
lean_inc_ref(v_env_1935_);
lean_dec(v___x_1934_);
v___x_1936_ = l_Lean_IR_findEnvDecl(v_env_1935_, v_n_1931_);
lean_dec_ref(v_env_1935_);
v_tag_1937_ = 0;
struct lean_results_1 _res = {v___x_1936_, v_tag_1937_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findDecl___redArg___boxed(lean_object* v_n_1938_, lean_object* v_a_1939_, lean_object* v_a_1940_){
_start:
{
lean_object* v_res_1941_; 
{
struct lean_results_1 _res = l_Lean_IR_findDecl___redArg(v_n_1938_, v_a_1939_);
v_res_1941_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1941_, 0, _res.v0);
}
lean_dec(v_a_1939_);
lean_dec(v_n_1938_);
return v_res_1941_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_findDecl(lean_object* v_n_1942_, lean_object* v_a_1943_, lean_object* v_a_1944_){
_start:
{
return l_Lean_IR_findDecl___redArg(v_n_1942_, v_a_1944_);
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findDecl___boxed(lean_object* v_n_1948_, lean_object* v_a_1949_, lean_object* v_a_1950_, lean_object* v_a_1951_){
_start:
{
lean_object* v_res_1952_; 
{
struct lean_results_1 _res = l_Lean_IR_findDecl(v_n_1948_, v_a_1949_, v_a_1950_);
v_res_1952_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1952_, 0, _res.v0);
}
lean_dec(v_a_1950_);
lean_dec_ref(v_a_1949_);
lean_dec(v_n_1948_);
return v_res_1952_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_containsDecl___redArg(lean_object* v_n_1953_, lean_object* v_a_1954_){
_start:
{
lean_object* v___y_1956_; uint8_t v___y_1957_; 
{
struct lean_results_1 _res = l_Lean_IR_findDecl___redArg(v_n_1953_, v_a_1954_);
v___y_1956_ = _res.v0;
v___y_1957_ = _res.v1;
}
if (!lean_is_scalar(v___y_1956_))
{
uint8_t v___x_1961_; uint8_t v_tag_1962_; lean_object* v___x_1963_; 
lean_dec_ref_known(v___y_1956_, 1);
v___x_1961_ = 1;
v_tag_1962_ = 0;
v___x_1963_ = lean_box(v___x_1961_);
struct lean_results_1 _res = {v___x_1963_, v_tag_1962_};
return _res;
}
else
{
uint8_t v___x_1958_; uint8_t v_tag_1959_; lean_object* v___x_1960_; 
v___x_1958_ = 0;
v_tag_1959_ = 0;
v___x_1960_ = lean_box(v___x_1958_);
struct lean_results_1 _res = {v___x_1960_, v_tag_1959_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_containsDecl___redArg___boxed(lean_object* v_n_1964_, lean_object* v_a_1965_, lean_object* v_a_1966_){
_start:
{
lean_object* v_res_1967_; 
{
struct lean_results_1 _res = l_Lean_IR_containsDecl___redArg(v_n_1964_, v_a_1965_);
v_res_1967_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1967_, 0, _res.v0);
}
lean_dec(v_a_1965_);
lean_dec(v_n_1964_);
return v_res_1967_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_containsDecl(lean_object* v_n_1968_, lean_object* v_a_1969_, lean_object* v_a_1970_){
_start:
{
return l_Lean_IR_containsDecl___redArg(v_n_1968_, v_a_1970_);
}
}
LEAN_EXPORT lean_object* l_Lean_IR_containsDecl___boxed(lean_object* v_n_1974_, lean_object* v_a_1975_, lean_object* v_a_1976_, lean_object* v_a_1977_){
_start:
{
lean_object* v_res_1978_; 
{
struct lean_results_1 _res = l_Lean_IR_containsDecl(v_n_1974_, v_a_1975_, v_a_1976_);
v_res_1978_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1978_, 0, _res.v0);
}
lean_dec(v_a_1976_);
lean_dec_ref(v_a_1975_);
lean_dec(v_n_1974_);
return v_res_1978_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_IR_getDecl_spec__0___redArg(lean_object* v_msg_1979_, lean_object* v___y_1980_, lean_object* v___y_1981_){
_start:
{
lean_object* v_ref_1983_; lean_object* v___y_1984_; uint8_t v___y_1985_; lean_object* v___x_1986_; uint8_t v_tag_1987_; 
v_ref_1983_ = lean_ctor_get(v___y_1980_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0(v_msg_1979_, v___y_1980_, v___y_1981_);
v___y_1984_ = _res.v0;
v___y_1985_ = _res.v1;
}
lean_inc(v_ref_1983_);
v___x_1986_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1986_, 0, v_ref_1983_);
lean_ctor_set(v___x_1986_, 1, v___y_1984_);
v_tag_1987_ = 1;
struct lean_results_1 _res = {v___x_1986_, v_tag_1987_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_IR_getDecl_spec__0___redArg___boxed(lean_object* v_msg_1988_, lean_object* v___y_1989_, lean_object* v___y_1990_, lean_object* v___y_1991_){
_start:
{
lean_object* v_res_1992_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_IR_getDecl_spec__0___redArg(v_msg_1988_, v___y_1989_, v___y_1990_);
v_res_1992_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1992_, 0, _res.v0);
}
lean_dec(v___y_1990_);
lean_dec_ref(v___y_1989_);
return v_res_1992_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_getDecl(lean_object* v_n_1995_, lean_object* v_a_1996_, lean_object* v_a_1997_){
_start:
{
lean_object* v___y_1999_; uint8_t v___y_2000_; 
{
struct lean_results_1 _res = l_Lean_IR_findDecl___redArg(v_n_1995_, v_a_1997_);
v___y_1999_ = _res.v0;
v___y_2000_ = _res.v1;
}
if (lean_obj_tag(v___y_1999_) == 1)
{
lean_object* v_val_2001_; uint8_t v_tag_2002_; 
lean_dec(v_n_1995_);
v_val_2001_ = lean_ctor_get(v___y_1999_, 0);
lean_inc(v_val_2001_);
lean_dec_ref_known(v___y_1999_, 1);
v_tag_2002_ = 0;
struct lean_results_1 _res = {v_val_2001_, v_tag_2002_};
return _res;
}
else
{
lean_object* v___x_2003_; uint8_t v___x_2004_; lean_object* v___x_2005_; lean_object* v___x_2006_; lean_object* v___x_2007_; lean_object* v___x_2008_; lean_object* v___x_2009_; lean_object* v___x_2010_; 
lean_dec(v___y_1999_);
v___x_2003_ = ((lean_object*)(l_Lean_IR_getDecl___closed__0));
v___x_2004_ = 1;
v___x_2005_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_n_1995_, v___x_2004_);
v___x_2006_ = lean_string_append(v___x_2003_, v___x_2005_);
lean_dec_ref(v___x_2005_);
v___x_2007_ = ((lean_object*)(l_Lean_IR_getDecl___closed__1));
v___x_2008_ = lean_string_append(v___x_2006_, v___x_2007_);
v___x_2009_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2009_, 0, v___x_2008_);
v___x_2010_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2010_, 0, v___x_2009_);
return l_Lean_throwError___at___00Lean_IR_getDecl_spec__0___redArg(v___x_2010_, v_a_1996_, v_a_1997_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_getDecl___boxed(lean_object* v_n_2013_, lean_object* v_a_2014_, lean_object* v_a_2015_, lean_object* v_a_2016_){
_start:
{
lean_object* v_res_2017_; 
{
struct lean_results_1 _res = l_Lean_IR_getDecl(v_n_2013_, v_a_2014_, v_a_2015_);
v_res_2017_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2017_, 0, _res.v0);
}
lean_dec(v_a_2015_);
lean_dec_ref(v_a_2014_);
return v_res_2017_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_IR_getDecl_spec__0(lean_object* v_00_u03b1_2018_, lean_object* v_msg_2019_, lean_object* v___y_2020_, lean_object* v___y_2021_){
_start:
{
return l_Lean_throwError___at___00Lean_IR_getDecl_spec__0___redArg(v_msg_2019_, v___y_2020_, v___y_2021_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_IR_getDecl_spec__0___boxed(lean_object* v_00_u03b1_2025_, lean_object* v_msg_2026_, lean_object* v___y_2027_, lean_object* v___y_2028_, lean_object* v___y_2029_){
_start:
{
lean_object* v_res_2030_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_IR_getDecl_spec__0(v_00_u03b1_2025_, v_msg_2026_, v___y_2027_, v___y_2028_);
v_res_2030_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2030_, 0, _res.v0);
}
lean_dec(v___y_2028_);
lean_dec_ref(v___y_2027_);
return v_res_2030_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_findLocalDecl___redArg(lean_object* v_n_2031_, lean_object* v_a_2032_){
_start:
{
lean_object* v___x_2034_; lean_object* v_env_2035_; lean_object* v___x_2036_; lean_object* v_toEnvExtension_2037_; lean_object* v_asyncMode_2038_; lean_object* v___x_2039_; uint8_t v___x_2040_; lean_object* v___x_2041_; lean_object* v___x_2042_; lean_object* v_state_2043_; lean_object* v_snd_2044_; lean_object* v___x_2045_; lean_object* v___x_2046_; uint8_t v_tag_2047_; 
v___x_2034_ = lean_st_ref_get(v_a_2032_);
v_env_2035_ = lean_ctor_get(v___x_2034_, 0);
lean_inc_ref(v_env_2035_);
lean_dec(v___x_2034_);
v___x_2036_ = l_Lean_IR_declMapExt;
v_toEnvExtension_2037_ = lean_ctor_get(v___x_2036_, 0);
v_asyncMode_2038_ = lean_ctor_get(v_toEnvExtension_2037_, 2);
v___x_2039_ = lean_box(0);
v___x_2040_ = 0;
v___x_2041_ = lean_obj_once(&l_Lean_IR_findEnvDecl___closed__2, &l_Lean_IR_findEnvDecl___closed__2_once, _init_l_Lean_IR_findEnvDecl___closed__2);
v___x_2042_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_2041_, v_toEnvExtension_2037_, v_env_2035_, v_asyncMode_2038_, v___x_2039_, v___x_2040_);
lean_dec_ref(v_env_2035_);
v_state_2043_ = lean_ctor_get(v___x_2042_, 1);
lean_inc(v_state_2043_);
lean_dec(v___x_2042_);
v_snd_2044_ = lean_ctor_get(v_state_2043_, 1);
lean_inc(v_snd_2044_);
lean_dec(v_state_2043_);
v___x_2045_ = lean_thunk_get_own(v_snd_2044_);
lean_dec(v_snd_2044_);
v___x_2046_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0___redArg(v___x_2045_, v_n_2031_);
lean_dec(v___x_2045_);
v_tag_2047_ = 0;
struct lean_results_1 _res = {v___x_2046_, v_tag_2047_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findLocalDecl___redArg___boxed(lean_object* v_n_2048_, lean_object* v_a_2049_, lean_object* v_a_2050_){
_start:
{
lean_object* v_res_2051_; 
{
struct lean_results_1 _res = l_Lean_IR_findLocalDecl___redArg(v_n_2048_, v_a_2049_);
v_res_2051_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2051_, 0, _res.v0);
}
lean_dec(v_a_2049_);
lean_dec(v_n_2048_);
return v_res_2051_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_findLocalDecl(lean_object* v_n_2052_, lean_object* v_a_2053_, lean_object* v_a_2054_){
_start:
{
return l_Lean_IR_findLocalDecl___redArg(v_n_2052_, v_a_2054_);
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findLocalDecl___boxed(lean_object* v_n_2058_, lean_object* v_a_2059_, lean_object* v_a_2060_, lean_object* v_a_2061_){
_start:
{
lean_object* v_res_2062_; 
{
struct lean_results_1 _res = l_Lean_IR_findLocalDecl(v_n_2058_, v_a_2059_, v_a_2060_);
v_res_2062_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2062_, 0, _res.v0);
}
lean_dec(v_a_2060_);
lean_dec_ref(v_a_2059_);
lean_dec(v_n_2058_);
return v_res_2062_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_getDecls(lean_object* v_env_2063_){
_start:
{
lean_object* v___x_2064_; lean_object* v_toEnvExtension_2065_; lean_object* v_asyncMode_2066_; lean_object* v___x_2067_; lean_object* v___x_2068_; 
v___x_2064_ = l_Lean_IR_declMapExt;
v_toEnvExtension_2065_ = lean_ctor_get(v___x_2064_, 0);
v_asyncMode_2066_ = lean_ctor_get(v_toEnvExtension_2065_, 2);
v___x_2067_ = lean_obj_once(&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0, &l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0_once, _init_l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0);
v___x_2068_ = l_Lean_SimplePersistentEnvExtension_getEntries___redArg(v___x_2067_, v___x_2064_, v_env_2063_, v_asyncMode_2066_);
return v___x_2068_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_getDecls___boxed(lean_object* v_env_2069_){
_start:
{
lean_object* v_res_2070_; 
v_res_2070_ = l_Lean_IR_getDecls(v_env_2069_);
lean_dec_ref(v_env_2069_);
return v_res_2070_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_addDecl___redArg___lam__0(lean_object* v_addEntryFn_2071_, lean_object* v___x_2072_, lean_object* v_s_2073_){
_start:
{
lean_object* v_importedEntries_2074_; lean_object* v_state_2075_; lean_object* v___x_2077_; uint8_t v_isShared_2078_; uint8_t v_isSharedCheck_2083_; 
v_importedEntries_2074_ = lean_ctor_get(v_s_2073_, 0);
v_state_2075_ = lean_ctor_get(v_s_2073_, 1);
v_isSharedCheck_2083_ = !lean_is_exclusive(v_s_2073_);
if (v_isSharedCheck_2083_ == 0)
{
v___x_2077_ = v_s_2073_;
v_isShared_2078_ = v_isSharedCheck_2083_;
goto v_resetjp_2076_;
}
else
{
lean_inc(v_state_2075_);
lean_inc(v_importedEntries_2074_);
lean_dec(v_s_2073_);
v___x_2077_ = lean_box(0);
v_isShared_2078_ = v_isSharedCheck_2083_;
goto v_resetjp_2076_;
}
v_resetjp_2076_:
{
lean_object* v_state_2079_; lean_object* v___x_2081_; 
v_state_2079_ = lean_apply_2(v_addEntryFn_2071_, v_state_2075_, v___x_2072_);
if (v_isShared_2078_ == 0)
{
lean_ctor_set(v___x_2077_, 1, v_state_2079_);
v___x_2081_ = v___x_2077_;
goto v_reusejp_2080_;
}
else
{
lean_object* v_reuseFailAlloc_2082_; 
v_reuseFailAlloc_2082_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2082_, 0, v_importedEntries_2074_);
lean_ctor_set(v_reuseFailAlloc_2082_, 1, v_state_2079_);
v___x_2081_ = v_reuseFailAlloc_2082_;
goto v_reusejp_2080_;
}
v_reusejp_2080_:
{
return v___x_2081_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_addDecl___redArg___lam__1(lean_object* v_addEntryFn_2084_, lean_object* v_decl_2085_, lean_object* v_s_2086_){
_start:
{
lean_object* v_importedEntries_2087_; lean_object* v_state_2088_; lean_object* v___x_2090_; uint8_t v_isShared_2091_; uint8_t v_isSharedCheck_2096_; 
v_importedEntries_2087_ = lean_ctor_get(v_s_2086_, 0);
v_state_2088_ = lean_ctor_get(v_s_2086_, 1);
v_isSharedCheck_2096_ = !lean_is_exclusive(v_s_2086_);
if (v_isSharedCheck_2096_ == 0)
{
v___x_2090_ = v_s_2086_;
v_isShared_2091_ = v_isSharedCheck_2096_;
goto v_resetjp_2089_;
}
else
{
lean_inc(v_state_2088_);
lean_inc(v_importedEntries_2087_);
lean_dec(v_s_2086_);
v___x_2090_ = lean_box(0);
v_isShared_2091_ = v_isSharedCheck_2096_;
goto v_resetjp_2089_;
}
v_resetjp_2089_:
{
lean_object* v_state_2092_; lean_object* v___x_2094_; 
v_state_2092_ = lean_apply_2(v_addEntryFn_2084_, v_state_2088_, v_decl_2085_);
if (v_isShared_2091_ == 0)
{
lean_ctor_set(v___x_2090_, 1, v_state_2092_);
v___x_2094_ = v___x_2090_;
goto v_reusejp_2093_;
}
else
{
lean_object* v_reuseFailAlloc_2095_; 
v_reuseFailAlloc_2095_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2095_, 0, v_importedEntries_2087_);
lean_ctor_set(v_reuseFailAlloc_2095_, 1, v_state_2092_);
v___x_2094_ = v_reuseFailAlloc_2095_;
goto v_reusejp_2093_;
}
v_reusejp_2093_:
{
return v___x_2094_;
}
}
}
}
static lean_object* _init_l_Lean_IR_addDecl___redArg___closed__0(void){
_start:
{
lean_object* v___x_2097_; lean_object* v___x_2098_; 
v___x_2097_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__0);
v___x_2098_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2098_, 0, v___x_2097_);
return v___x_2098_;
}
}
static lean_object* _init_l_Lean_IR_addDecl___redArg___closed__1(void){
_start:
{
lean_object* v___x_2099_; lean_object* v___x_2100_; 
v___x_2099_ = lean_obj_once(&l_Lean_IR_addDecl___redArg___closed__0, &l_Lean_IR_addDecl___redArg___closed__0_once, _init_l_Lean_IR_addDecl___redArg___closed__0);
v___x_2100_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2100_, 0, v___x_2099_);
lean_ctor_set(v___x_2100_, 1, v___x_2099_);
return v___x_2100_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_addDecl___redArg(lean_object* v_decl_2101_, lean_object* v_a_2102_){
_start:
{
lean_object* v___y_2105_; lean_object* v___y_2106_; lean_object* v_nextMacroScope_2107_; lean_object* v_ngen_2108_; lean_object* v_auxDeclNGen_2109_; lean_object* v_traceState_2110_; lean_object* v_recordedDeps_2111_; lean_object* v_messages_2112_; lean_object* v_infoState_2113_; lean_object* v_snapshotTasks_2114_; lean_object* v___y_2115_; lean_object* v___x_2122_; lean_object* v_env_2123_; lean_object* v_nextMacroScope_2124_; lean_object* v_ngen_2125_; lean_object* v_auxDeclNGen_2126_; lean_object* v_traceState_2127_; lean_object* v_recordedDeps_2128_; lean_object* v_messages_2129_; lean_object* v_infoState_2130_; lean_object* v_snapshotTasks_2131_; lean_object* v___x_2133_; uint8_t v_isShared_2134_; uint8_t v_isSharedCheck_2180_; 
v___x_2122_ = lean_st_ref_take(v_a_2102_);
v_env_2123_ = lean_ctor_get(v___x_2122_, 0);
v_nextMacroScope_2124_ = lean_ctor_get(v___x_2122_, 1);
v_ngen_2125_ = lean_ctor_get(v___x_2122_, 2);
v_auxDeclNGen_2126_ = lean_ctor_get(v___x_2122_, 3);
v_traceState_2127_ = lean_ctor_get(v___x_2122_, 4);
v_recordedDeps_2128_ = lean_ctor_get(v___x_2122_, 6);
v_messages_2129_ = lean_ctor_get(v___x_2122_, 7);
v_infoState_2130_ = lean_ctor_get(v___x_2122_, 8);
v_snapshotTasks_2131_ = lean_ctor_get(v___x_2122_, 9);
v_isSharedCheck_2180_ = !lean_is_exclusive(v___x_2122_);
if (v_isSharedCheck_2180_ == 0)
{
lean_object* v_unused_2181_; 
v_unused_2181_ = lean_ctor_get(v___x_2122_, 5);
lean_dec(v_unused_2181_);
v___x_2133_ = v___x_2122_;
v_isShared_2134_ = v_isSharedCheck_2180_;
goto v_resetjp_2132_;
}
else
{
lean_inc(v_snapshotTasks_2131_);
lean_inc(v_infoState_2130_);
lean_inc(v_messages_2129_);
lean_inc(v_recordedDeps_2128_);
lean_inc(v_traceState_2127_);
lean_inc(v_auxDeclNGen_2126_);
lean_inc(v_ngen_2125_);
lean_inc(v_nextMacroScope_2124_);
lean_inc(v_env_2123_);
lean_dec(v___x_2122_);
v___x_2133_ = lean_box(0);
v_isShared_2134_ = v_isSharedCheck_2180_;
goto v_resetjp_2132_;
}
v___jp_2104_:
{
lean_object* v___x_2116_; lean_object* v___x_2117_; uint8_t v_tag_2118_; 
lean_inc_ref(v___y_2106_);
v___x_2116_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_2116_, 0, v___y_2115_);
lean_ctor_set(v___x_2116_, 1, v_nextMacroScope_2107_);
lean_ctor_set(v___x_2116_, 2, v_ngen_2108_);
lean_ctor_set(v___x_2116_, 3, v_auxDeclNGen_2109_);
lean_ctor_set(v___x_2116_, 4, v_traceState_2110_);
lean_ctor_set(v___x_2116_, 5, v___y_2106_);
lean_ctor_set(v___x_2116_, 6, v_recordedDeps_2111_);
lean_ctor_set(v___x_2116_, 7, v_messages_2112_);
lean_ctor_set(v___x_2116_, 8, v_infoState_2113_);
lean_ctor_set(v___x_2116_, 9, v_snapshotTasks_2114_);
v___x_2117_ = lean_st_ref_put(v_a_2102_, v___x_2116_);
v_tag_2118_ = 0;
struct lean_results_1 _res = {v___y_2105_, v_tag_2118_};
return _res;
}
v___jp_2119_:
{
lean_object* v___x_2120_; uint8_t v_tag_2121_; 
v___x_2120_ = lean_box(0);
v_tag_2121_ = 0;
struct lean_results_1 _res = {v___x_2120_, v_tag_2121_};
return _res;
}
v_resetjp_2132_:
{
lean_object* v___y_2136_; lean_object* v___x_2169_; lean_object* v_toEnvExtension_2170_; lean_object* v_addEntryFn_2171_; lean_object* v_asyncMode_2172_; uint8_t v_logWrites_2173_; lean_object* v___f_2174_; lean_object* v___x_2175_; uint8_t v___x_2176_; 
v___x_2169_ = l_Lean_IR_declMapExt;
v_toEnvExtension_2170_ = lean_ctor_get(v___x_2169_, 0);
v_addEntryFn_2171_ = lean_ctor_get(v___x_2169_, 3);
v_asyncMode_2172_ = lean_ctor_get(v_toEnvExtension_2170_, 2);
v_logWrites_2173_ = lean_ctor_get_uint8(v_toEnvExtension_2170_, sizeof(void*)*6);
lean_inc_ref(v_decl_2101_);
lean_inc(v_addEntryFn_2171_);
v___f_2174_ = lean_alloc_closure((void*)(l_Lean_IR_addDecl___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2174_, 0, v_addEntryFn_2171_);
lean_closure_set(v___f_2174_, 1, v_decl_2101_);
v___x_2175_ = lean_box(0);
v___x_2176_ = 1;
if (v_logWrites_2173_ == 0)
{
lean_object* v___x_2177_; 
lean_inc_ref(v_toEnvExtension_2170_);
v___x_2177_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2170_, v_env_2123_, v___f_2174_, v_asyncMode_2172_, v___x_2175_, v___x_2176_);
v___y_2136_ = v___x_2177_;
goto v___jp_2135_;
}
else
{
lean_object* v___x_2178_; lean_object* v___x_2179_; 
lean_inc_ref_n(v_toEnvExtension_2170_, 2);
v___x_2178_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_2170_, v_env_2123_);
lean_dec_ref(v_env_2123_);
v___x_2179_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2170_, v___x_2178_, v___f_2174_, v_asyncMode_2172_, v___x_2175_, v___x_2176_);
v___y_2136_ = v___x_2179_;
goto v___jp_2135_;
}
v___jp_2135_:
{
lean_object* v___x_2137_; lean_object* v___x_2139_; 
v___x_2137_ = lean_obj_once(&l_Lean_IR_addDecl___redArg___closed__1, &l_Lean_IR_addDecl___redArg___closed__1_once, _init_l_Lean_IR_addDecl___redArg___closed__1);
if (v_isShared_2134_ == 0)
{
lean_ctor_set(v___x_2133_, 5, v___x_2137_);
lean_ctor_set(v___x_2133_, 0, v___y_2136_);
v___x_2139_ = v___x_2133_;
goto v_reusejp_2138_;
}
else
{
lean_object* v_reuseFailAlloc_2168_; 
v_reuseFailAlloc_2168_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2168_, 0, v___y_2136_);
lean_ctor_set(v_reuseFailAlloc_2168_, 1, v_nextMacroScope_2124_);
lean_ctor_set(v_reuseFailAlloc_2168_, 2, v_ngen_2125_);
lean_ctor_set(v_reuseFailAlloc_2168_, 3, v_auxDeclNGen_2126_);
lean_ctor_set(v_reuseFailAlloc_2168_, 4, v_traceState_2127_);
lean_ctor_set(v_reuseFailAlloc_2168_, 5, v___x_2137_);
lean_ctor_set(v_reuseFailAlloc_2168_, 6, v_recordedDeps_2128_);
lean_ctor_set(v_reuseFailAlloc_2168_, 7, v_messages_2129_);
lean_ctor_set(v_reuseFailAlloc_2168_, 8, v_infoState_2130_);
lean_ctor_set(v_reuseFailAlloc_2168_, 9, v_snapshotTasks_2131_);
v___x_2139_ = v_reuseFailAlloc_2168_;
goto v_reusejp_2138_;
}
v_reusejp_2138_:
{
lean_object* v___x_2140_; 
v___x_2140_ = lean_st_ref_put(v_a_2102_, v___x_2139_);
if (lean_ptr_tag(v_decl_2101_) == 0)
{
lean_object* v_info_2141_; lean_object* v_sorryDep_x3f_2142_; 
v_info_2141_ = lean_ctor_get(v_decl_2101_, 4);
v_sorryDep_x3f_2142_ = lean_ctor_get(v_info_2141_, 0);
lean_inc(v_sorryDep_x3f_2142_);
if (lean_obj_tag(v_sorryDep_x3f_2142_) == 1)
{
lean_object* v_f_2143_; lean_object* v_val_2144_; lean_object* v___x_2145_; lean_object* v_env_2146_; lean_object* v_nextMacroScope_2147_; lean_object* v_ngen_2148_; lean_object* v_auxDeclNGen_2149_; lean_object* v_traceState_2150_; lean_object* v_recordedDeps_2151_; lean_object* v_messages_2152_; lean_object* v_infoState_2153_; lean_object* v_snapshotTasks_2154_; lean_object* v___x_2155_; lean_object* v_toEnvExtension_2156_; lean_object* v_addEntryFn_2157_; lean_object* v_asyncMode_2158_; uint8_t v_logWrites_2159_; lean_object* v___x_2160_; lean_object* v___x_2161_; lean_object* v___f_2162_; lean_object* v___x_2163_; uint8_t v___x_2164_; 
v_f_2143_ = lean_ctor_get(v_decl_2101_, 0);
lean_inc(v_f_2143_);
lean_dec_ref_known(v_decl_2101_, 5);
v_val_2144_ = lean_ctor_get(v_sorryDep_x3f_2142_, 0);
lean_inc(v_val_2144_);
lean_dec_ref_known(v_sorryDep_x3f_2142_, 1);
v___x_2145_ = lean_st_ref_take(v_a_2102_);
v_env_2146_ = lean_ctor_get(v___x_2145_, 0);
lean_inc_ref(v_env_2146_);
v_nextMacroScope_2147_ = lean_ctor_get(v___x_2145_, 1);
lean_inc(v_nextMacroScope_2147_);
v_ngen_2148_ = lean_ctor_get(v___x_2145_, 2);
lean_inc_ref(v_ngen_2148_);
v_auxDeclNGen_2149_ = lean_ctor_get(v___x_2145_, 3);
lean_inc_ref(v_auxDeclNGen_2149_);
v_traceState_2150_ = lean_ctor_get(v___x_2145_, 4);
lean_inc_ref(v_traceState_2150_);
v_recordedDeps_2151_ = lean_ctor_get(v___x_2145_, 6);
lean_inc_ref(v_recordedDeps_2151_);
v_messages_2152_ = lean_ctor_get(v___x_2145_, 7);
lean_inc_ref(v_messages_2152_);
v_infoState_2153_ = lean_ctor_get(v___x_2145_, 8);
lean_inc_ref(v_infoState_2153_);
v_snapshotTasks_2154_ = lean_ctor_get(v___x_2145_, 9);
lean_inc_ref(v_snapshotTasks_2154_);
lean_dec(v___x_2145_);
v___x_2155_ = l_Lean_IR_sorryDepExt;
v_toEnvExtension_2156_ = lean_ctor_get(v___x_2155_, 0);
v_addEntryFn_2157_ = lean_ctor_get(v___x_2155_, 3);
v_asyncMode_2158_ = lean_ctor_get(v_toEnvExtension_2156_, 2);
v_logWrites_2159_ = lean_ctor_get_uint8(v_toEnvExtension_2156_, sizeof(void*)*6);
v___x_2160_ = lean_box(0);
v___x_2161_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2161_, 0, v_f_2143_);
lean_ctor_set(v___x_2161_, 1, v_val_2144_);
lean_inc(v_addEntryFn_2157_);
v___f_2162_ = lean_alloc_closure((void*)(l_Lean_IR_addDecl___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2162_, 0, v_addEntryFn_2157_);
lean_closure_set(v___f_2162_, 1, v___x_2161_);
v___x_2163_ = lean_box(0);
v___x_2164_ = 1;
if (v_logWrites_2159_ == 0)
{
lean_object* v___x_2165_; 
lean_inc_ref(v_toEnvExtension_2156_);
v___x_2165_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2156_, v_env_2146_, v___f_2162_, v_asyncMode_2158_, v___x_2163_, v___x_2164_);
v___y_2105_ = v___x_2160_;
v___y_2106_ = v___x_2137_;
v_nextMacroScope_2107_ = v_nextMacroScope_2147_;
v_ngen_2108_ = v_ngen_2148_;
v_auxDeclNGen_2109_ = v_auxDeclNGen_2149_;
v_traceState_2110_ = v_traceState_2150_;
v_recordedDeps_2111_ = v_recordedDeps_2151_;
v_messages_2112_ = v_messages_2152_;
v_infoState_2113_ = v_infoState_2153_;
v_snapshotTasks_2114_ = v_snapshotTasks_2154_;
v___y_2115_ = v___x_2165_;
goto v___jp_2104_;
}
else
{
lean_object* v___x_2166_; lean_object* v___x_2167_; 
lean_inc_ref_n(v_toEnvExtension_2156_, 2);
v___x_2166_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_2156_, v_env_2146_);
lean_dec_ref(v_env_2146_);
v___x_2167_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2156_, v___x_2166_, v___f_2162_, v_asyncMode_2158_, v___x_2163_, v___x_2164_);
v___y_2105_ = v___x_2160_;
v___y_2106_ = v___x_2137_;
v_nextMacroScope_2107_ = v_nextMacroScope_2147_;
v_ngen_2108_ = v_ngen_2148_;
v_auxDeclNGen_2109_ = v_auxDeclNGen_2149_;
v_traceState_2110_ = v_traceState_2150_;
v_recordedDeps_2111_ = v_recordedDeps_2151_;
v_messages_2112_ = v_messages_2152_;
v_infoState_2113_ = v_infoState_2153_;
v_snapshotTasks_2114_ = v_snapshotTasks_2154_;
v___y_2115_ = v___x_2167_;
goto v___jp_2104_;
}
}
else
{
lean_dec(v_sorryDep_x3f_2142_);
lean_dec_ref_known(v_decl_2101_, 5);
goto v___jp_2119_;
}
}
else
{
lean_dec_ref(v_decl_2101_);
goto v___jp_2119_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_addDecl___redArg___boxed(lean_object* v_decl_2182_, lean_object* v_a_2183_, lean_object* v_a_2184_){
_start:
{
lean_object* v_res_2185_; 
{
struct lean_results_1 _res = l_Lean_IR_addDecl___redArg(v_decl_2182_, v_a_2183_);
v_res_2185_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2185_, 0, _res.v0);
}
lean_dec(v_a_2183_);
return v_res_2185_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_addDecl(lean_object* v_decl_2186_, lean_object* v_a_2187_, lean_object* v_a_2188_){
_start:
{
return l_Lean_IR_addDecl___redArg(v_decl_2186_, v_a_2188_);
}
}
LEAN_EXPORT lean_object* l_Lean_IR_addDecl___boxed(lean_object* v_decl_2192_, lean_object* v_a_2193_, lean_object* v_a_2194_, lean_object* v_a_2195_){
_start:
{
lean_object* v_res_2196_; 
{
struct lean_results_1 _res = l_Lean_IR_addDecl(v_decl_2192_, v_a_2193_, v_a_2194_);
v_res_2196_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2196_, 0, _res.v0);
}
lean_dec(v_a_2194_);
lean_dec_ref(v_a_2193_);
return v_res_2196_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_addDecls_spec__0___redArg(lean_object* v_as_2197_, size_t v_i_2198_, size_t v_stop_2199_, lean_object* v_b_2200_, lean_object* v___y_2201_){
_start:
{
uint8_t v___x_2203_; 
v___x_2203_ = lean_usize_dec_eq(v_i_2198_, v_stop_2199_);
if (v___x_2203_ == 0)
{
lean_object* v___x_2204_; lean_object* v___y_2205_; uint8_t v___y_2206_; 
v___x_2204_ = lean_array_uget_borrowed(v_as_2197_, v_i_2198_);
lean_inc(v___x_2204_);
{
struct lean_results_1 _res = l_Lean_IR_addDecl___redArg(v___x_2204_, v___y_2201_);
v___y_2205_ = _res.v0;
v___y_2206_ = _res.v1;
}
if (v___y_2206_ == 0)
{
size_t v___x_2207_; size_t v___x_2208_; 
v___x_2207_ = ((size_t)1ULL);
v___x_2208_ = lean_usize_add(v_i_2198_, v___x_2207_);
v_i_2198_ = v___x_2208_;
v_b_2200_ = v___y_2205_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_2205_, v___y_2206_};
return _res;
}
}
else
{
uint8_t v_tag_2211_; 
v_tag_2211_ = 0;
struct lean_results_1 _res = {v_b_2200_, v_tag_2211_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_addDecls_spec__0___redArg___boxed(lean_object* v_as_2212_, lean_object* v_i_2213_, lean_object* v_stop_2214_, lean_object* v_b_2215_, lean_object* v___y_2216_, lean_object* v___y_2217_){
_start:
{
size_t v_i_boxed_2218_; size_t v_stop_boxed_2219_; lean_object* v_res_2220_; 
v_i_boxed_2218_ = lean_unbox_usize(v_i_2213_);
lean_dec(v_i_2213_);
v_stop_boxed_2219_ = lean_unbox_usize(v_stop_2214_);
lean_dec(v_stop_2214_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_addDecls_spec__0___redArg(v_as_2212_, v_i_boxed_2218_, v_stop_boxed_2219_, v_b_2215_, v___y_2216_);
v_res_2220_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2220_, 0, _res.v0);
}
lean_dec(v___y_2216_);
lean_dec_ref(v_as_2212_);
return v_res_2220_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_addDecls(lean_object* v_decls_2221_, lean_object* v_a_2222_, lean_object* v_a_2223_){
_start:
{
lean_object* v___x_2225_; lean_object* v___x_2226_; lean_object* v___x_2227_; uint8_t v___x_2228_; 
v___x_2225_ = lean_unsigned_to_nat(0u);
v___x_2226_ = lean_array_get_size(v_decls_2221_);
v___x_2227_ = lean_box(0);
v___x_2228_ = lean_nat_dec_lt(v___x_2225_, v___x_2226_);
if (v___x_2228_ == 0)
{
uint8_t v_tag_2229_; 
v_tag_2229_ = 0;
struct lean_results_1 _res = {v___x_2227_, v_tag_2229_};
return _res;
}
else
{
size_t v___x_2230_; size_t v___x_2231_; 
v___x_2230_ = ((size_t)0ULL);
v___x_2231_ = lean_usize_of_nat(v___x_2226_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_addDecls_spec__0___redArg(v_decls_2221_, v___x_2230_, v___x_2231_, v___x_2227_, v_a_2223_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_addDecls___boxed(lean_object* v_decls_2234_, lean_object* v_a_2235_, lean_object* v_a_2236_, lean_object* v_a_2237_){
_start:
{
lean_object* v_res_2238_; 
{
struct lean_results_1 _res = l_Lean_IR_addDecls(v_decls_2234_, v_a_2235_, v_a_2236_);
v_res_2238_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2238_, 0, _res.v0);
}
lean_dec(v_a_2236_);
lean_dec_ref(v_a_2235_);
lean_dec_ref(v_decls_2234_);
return v_res_2238_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_addDecls_spec__0(lean_object* v_as_2239_, size_t v_i_2240_, size_t v_stop_2241_, lean_object* v_b_2242_, lean_object* v___y_2243_, lean_object* v___y_2244_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_addDecls_spec__0___redArg(v_as_2239_, v_i_2240_, v_stop_2241_, v_b_2242_, v___y_2244_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_addDecls_spec__0___boxed(lean_object* v_as_2248_, lean_object* v_i_2249_, lean_object* v_stop_2250_, lean_object* v_b_2251_, lean_object* v___y_2252_, lean_object* v___y_2253_, lean_object* v___y_2254_){
_start:
{
size_t v_i_boxed_2255_; size_t v_stop_boxed_2256_; lean_object* v_res_2257_; 
v_i_boxed_2255_ = lean_unbox_usize(v_i_2249_);
lean_dec(v_i_2249_);
v_stop_boxed_2256_ = lean_unbox_usize(v_stop_2250_);
lean_dec(v_stop_2250_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_addDecls_spec__0(v_as_2248_, v_i_boxed_2255_, v_stop_boxed_2256_, v_b_2251_, v___y_2252_, v___y_2253_);
v_res_2257_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2257_, 0, _res.v0);
}
lean_dec(v___y_2253_);
lean_dec_ref(v___y_2252_);
lean_dec_ref(v_as_2248_);
return v_res_2257_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_IR_findEnvDecl_x27_spec__0(lean_object* v_n_2261_, lean_object* v_as_2262_, size_t v_sz_2263_, size_t v_i_2264_, lean_object* v_b_2265_){
_start:
{
uint8_t v___x_2266_; 
v___x_2266_ = lean_usize_dec_lt(v_i_2264_, v_sz_2263_);
if (v___x_2266_ == 0)
{
lean_inc_ref(v_b_2265_);
return v_b_2265_;
}
else
{
lean_object* v___x_2267_; lean_object* v___x_2268_; lean_object* v_a_2269_; uint8_t v___y_2271_; lean_object* v_f_2278_; uint8_t v___x_2279_; 
v___x_2267_ = lean_box(0);
v___x_2268_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_IR_findEnvDecl_x27_spec__0___closed__0));
v_a_2269_ = lean_array_uget_borrowed(v_as_2262_, v_i_2264_);
v_f_2278_ = lean_ctor_get(v_a_2269_, 0);
v___x_2279_ = lean_name_eq(v_f_2278_, v_n_2261_);
v___y_2271_ = v___x_2279_;
goto v___jp_2270_;
v___jp_2270_:
{
if (v___y_2271_ == 0)
{
size_t v___x_2272_; size_t v___x_2273_; 
v___x_2272_ = ((size_t)1ULL);
v___x_2273_ = lean_usize_add(v_i_2264_, v___x_2272_);
v_i_2264_ = v___x_2273_;
v_b_2265_ = v___x_2268_;
goto _start;
}
else
{
lean_object* v___x_2275_; lean_object* v___x_2276_; lean_object* v___x_2277_; 
lean_inc(v_a_2269_);
v___x_2275_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2275_, 0, v_a_2269_);
v___x_2276_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2276_, 0, v___x_2275_);
v___x_2277_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2277_, 0, v___x_2276_);
lean_ctor_set(v___x_2277_, 1, v___x_2267_);
return v___x_2277_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_IR_findEnvDecl_x27_spec__0___boxed(lean_object* v_n_2280_, lean_object* v_as_2281_, lean_object* v_sz_2282_, lean_object* v_i_2283_, lean_object* v_b_2284_){
_start:
{
size_t v_sz_boxed_2285_; size_t v_i_boxed_2286_; lean_object* v_res_2287_; 
v_sz_boxed_2285_ = lean_unbox_usize(v_sz_2282_);
lean_dec(v_sz_2282_);
v_i_boxed_2286_ = lean_unbox_usize(v_i_2283_);
lean_dec(v_i_2283_);
v_res_2287_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_IR_findEnvDecl_x27_spec__0(v_n_2280_, v_as_2281_, v_sz_boxed_2285_, v_i_boxed_2286_, v_b_2284_);
lean_dec_ref(v_b_2284_);
lean_dec_ref(v_as_2281_);
lean_dec(v_n_2280_);
return v_res_2287_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findEnvDecl_x27(lean_object* v_env_2288_, lean_object* v_n_2289_, lean_object* v_decls_2290_){
_start:
{
lean_object* v___x_2291_; size_t v_sz_2292_; size_t v___x_2293_; lean_object* v___x_2294_; lean_object* v_fst_2295_; 
v___x_2291_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_IR_findEnvDecl_x27_spec__0___closed__0));
v_sz_2292_ = lean_array_size(v_decls_2290_);
v___x_2293_ = ((size_t)0ULL);
v___x_2294_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_IR_findEnvDecl_x27_spec__0(v_n_2289_, v_decls_2290_, v_sz_2292_, v___x_2293_, v___x_2291_);
v_fst_2295_ = lean_ctor_get(v___x_2294_, 0);
lean_inc(v_fst_2295_);
lean_dec_ref(v___x_2294_);
if (!lean_is_scalar(v_fst_2295_))
{
lean_object* v_val_2297_; 
v_val_2297_ = lean_ctor_get(v_fst_2295_, 0);
lean_inc(v_val_2297_);
lean_dec_ref_known(v_fst_2295_, 1);
if (!lean_is_scalar(v_val_2297_))
{
return v_val_2297_;
}
else
{
lean_object* v___x_2298_; 
v___x_2298_ = l_Lean_IR_findEnvDecl(v_env_2288_, v_n_2289_);
return v___x_2298_;
}
}
else
{
lean_object* v___x_2296_; 
v___x_2296_ = l_Lean_IR_findEnvDecl(v_env_2288_, v_n_2289_);
return v___x_2296_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findEnvDecl_x27___boxed(lean_object* v_env_2299_, lean_object* v_n_2300_, lean_object* v_decls_2301_){
_start:
{
lean_object* v_res_2302_; 
v_res_2302_ = l_Lean_IR_findEnvDecl_x27(v_env_2299_, v_n_2300_, v_decls_2301_);
lean_dec_ref(v_decls_2301_);
lean_dec(v_n_2300_);
lean_dec_ref(v_env_2299_);
return v_res_2302_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_findDecl_x27___redArg(lean_object* v_n_2303_, lean_object* v_decls_2304_, lean_object* v_a_2305_){
_start:
{
lean_object* v___x_2307_; lean_object* v_env_2308_; lean_object* v___x_2309_; uint8_t v_tag_2310_; 
v___x_2307_ = lean_st_ref_get(v_a_2305_);
v_env_2308_ = lean_ctor_get(v___x_2307_, 0);
lean_inc_ref(v_env_2308_);
lean_dec(v___x_2307_);
v___x_2309_ = l_Lean_IR_findEnvDecl_x27(v_env_2308_, v_n_2303_, v_decls_2304_);
lean_dec_ref(v_env_2308_);
v_tag_2310_ = 0;
struct lean_results_1 _res = {v___x_2309_, v_tag_2310_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findDecl_x27___redArg___boxed(lean_object* v_n_2311_, lean_object* v_decls_2312_, lean_object* v_a_2313_, lean_object* v_a_2314_){
_start:
{
lean_object* v_res_2315_; 
{
struct lean_results_1 _res = l_Lean_IR_findDecl_x27___redArg(v_n_2311_, v_decls_2312_, v_a_2313_);
v_res_2315_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2315_, 0, _res.v0);
}
lean_dec(v_a_2313_);
lean_dec_ref(v_decls_2312_);
lean_dec(v_n_2311_);
return v_res_2315_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_findDecl_x27(lean_object* v_n_2316_, lean_object* v_decls_2317_, lean_object* v_a_2318_, lean_object* v_a_2319_){
_start:
{
return l_Lean_IR_findDecl_x27___redArg(v_n_2316_, v_decls_2317_, v_a_2319_);
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findDecl_x27___boxed(lean_object* v_n_2323_, lean_object* v_decls_2324_, lean_object* v_a_2325_, lean_object* v_a_2326_, lean_object* v_a_2327_){
_start:
{
lean_object* v_res_2328_; 
{
struct lean_results_1 _res = l_Lean_IR_findDecl_x27(v_n_2323_, v_decls_2324_, v_a_2325_, v_a_2326_);
v_res_2328_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2328_, 0, _res.v0);
}
lean_dec(v_a_2326_);
lean_dec_ref(v_a_2325_);
lean_dec_ref(v_decls_2324_);
lean_dec(v_n_2323_);
return v_res_2328_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_IR_containsDecl_x27_spec__0(lean_object* v_n_2329_, lean_object* v_as_2330_, size_t v_i_2331_, size_t v_stop_2332_){
_start:
{
uint8_t v___x_2333_; 
v___x_2333_ = lean_usize_dec_eq(v_i_2331_, v_stop_2332_);
if (v___x_2333_ == 0)
{
uint8_t v___x_2334_; uint8_t v___y_2336_; lean_object* v___x_2340_; lean_object* v_f_2341_; uint8_t v___x_2342_; 
v___x_2334_ = 1;
v___x_2340_ = lean_array_uget_borrowed(v_as_2330_, v_i_2331_);
v_f_2341_ = lean_ctor_get(v___x_2340_, 0);
v___x_2342_ = lean_name_eq(v_f_2341_, v_n_2329_);
v___y_2336_ = v___x_2342_;
goto v___jp_2335_;
v___jp_2335_:
{
if (v___y_2336_ == 0)
{
size_t v___x_2337_; size_t v___x_2338_; 
v___x_2337_ = ((size_t)1ULL);
v___x_2338_ = lean_usize_add(v_i_2331_, v___x_2337_);
v_i_2331_ = v___x_2338_;
goto _start;
}
else
{
return v___x_2334_;
}
}
}
else
{
uint8_t v___x_2343_; 
v___x_2343_ = 0;
return v___x_2343_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_IR_containsDecl_x27_spec__0___boxed(lean_object* v_n_2344_, lean_object* v_as_2345_, lean_object* v_i_2346_, lean_object* v_stop_2347_){
_start:
{
size_t v_i_boxed_2348_; size_t v_stop_boxed_2349_; uint8_t v_res_2350_; lean_object* v_r_2351_; 
v_i_boxed_2348_ = lean_unbox_usize(v_i_2346_);
lean_dec(v_i_2346_);
v_stop_boxed_2349_ = lean_unbox_usize(v_stop_2347_);
lean_dec(v_stop_2347_);
v_res_2350_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_IR_containsDecl_x27_spec__0(v_n_2344_, v_as_2345_, v_i_boxed_2348_, v_stop_boxed_2349_);
lean_dec_ref(v_as_2345_);
lean_dec(v_n_2344_);
v_r_2351_ = lean_box(v_res_2350_);
return v_r_2351_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_containsDecl_x27___redArg(lean_object* v_n_2352_, lean_object* v_decls_2353_, lean_object* v_a_2354_){
_start:
{
lean_object* v___x_2356_; lean_object* v___x_2357_; uint8_t v___x_2358_; 
v___x_2356_ = lean_unsigned_to_nat(0u);
v___x_2357_ = lean_array_get_size(v_decls_2353_);
v___x_2358_ = lean_nat_dec_lt(v___x_2356_, v___x_2357_);
if (v___x_2358_ == 0)
{
return l_Lean_IR_containsDecl___redArg(v_n_2352_, v_a_2354_);
}
else
{
if (v___x_2358_ == 0)
{
return l_Lean_IR_containsDecl___redArg(v_n_2352_, v_a_2354_);
}
else
{
size_t v___x_2363_; size_t v___x_2364_; uint8_t v___x_2365_; 
v___x_2363_ = ((size_t)0ULL);
v___x_2364_ = lean_usize_of_nat(v___x_2357_);
v___x_2365_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_IR_containsDecl_x27_spec__0(v_n_2352_, v_decls_2353_, v___x_2363_, v___x_2364_);
if (v___x_2365_ == 0)
{
return l_Lean_IR_containsDecl___redArg(v_n_2352_, v_a_2354_);
}
else
{
uint8_t v_tag_2368_; lean_object* v___x_2369_; 
v_tag_2368_ = 0;
v___x_2369_ = lean_box(v___x_2358_);
struct lean_results_1 _res = {v___x_2369_, v_tag_2368_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_containsDecl_x27___redArg___boxed(lean_object* v_n_2370_, lean_object* v_decls_2371_, lean_object* v_a_2372_, lean_object* v_a_2373_){
_start:
{
lean_object* v_res_2374_; 
{
struct lean_results_1 _res = l_Lean_IR_containsDecl_x27___redArg(v_n_2370_, v_decls_2371_, v_a_2372_);
v_res_2374_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2374_, 0, _res.v0);
}
lean_dec(v_a_2372_);
lean_dec_ref(v_decls_2371_);
lean_dec(v_n_2370_);
return v_res_2374_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_containsDecl_x27(lean_object* v_n_2375_, lean_object* v_decls_2376_, lean_object* v_a_2377_, lean_object* v_a_2378_){
_start:
{
return l_Lean_IR_containsDecl_x27___redArg(v_n_2375_, v_decls_2376_, v_a_2378_);
}
}
LEAN_EXPORT lean_object* l_Lean_IR_containsDecl_x27___boxed(lean_object* v_n_2382_, lean_object* v_decls_2383_, lean_object* v_a_2384_, lean_object* v_a_2385_, lean_object* v_a_2386_){
_start:
{
lean_object* v_res_2387_; 
{
struct lean_results_1 _res = l_Lean_IR_containsDecl_x27(v_n_2382_, v_decls_2383_, v_a_2384_, v_a_2385_);
v_res_2387_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2387_, 0, _res.v0);
}
lean_dec(v_a_2385_);
lean_dec_ref(v_a_2384_);
lean_dec_ref(v_decls_2383_);
lean_dec(v_n_2382_);
return v_res_2387_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_getDecl_x27(lean_object* v_n_2388_, lean_object* v_decls_2389_, lean_object* v_a_2390_, lean_object* v_a_2391_){
_start:
{
lean_object* v___y_2393_; uint8_t v___y_2394_; 
{
struct lean_results_1 _res = l_Lean_IR_findDecl_x27___redArg(v_n_2388_, v_decls_2389_, v_a_2391_);
v___y_2393_ = _res.v0;
v___y_2394_ = _res.v1;
}
if (lean_obj_tag(v___y_2393_) == 1)
{
lean_object* v_val_2395_; uint8_t v_tag_2396_; 
lean_dec(v_n_2388_);
v_val_2395_ = lean_ctor_get(v___y_2393_, 0);
lean_inc(v_val_2395_);
lean_dec_ref_known(v___y_2393_, 1);
v_tag_2396_ = 0;
struct lean_results_1 _res = {v_val_2395_, v_tag_2396_};
return _res;
}
else
{
lean_object* v___x_2397_; uint8_t v___x_2398_; lean_object* v___x_2399_; lean_object* v___x_2400_; lean_object* v___x_2401_; lean_object* v___x_2402_; lean_object* v___x_2403_; lean_object* v___x_2404_; 
lean_dec(v___y_2393_);
v___x_2397_ = ((lean_object*)(l_Lean_IR_getDecl___closed__0));
v___x_2398_ = 1;
v___x_2399_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_n_2388_, v___x_2398_);
v___x_2400_ = lean_string_append(v___x_2397_, v___x_2399_);
lean_dec_ref(v___x_2399_);
v___x_2401_ = ((lean_object*)(l_Lean_IR_getDecl___closed__1));
v___x_2402_ = lean_string_append(v___x_2400_, v___x_2401_);
v___x_2403_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2403_, 0, v___x_2402_);
v___x_2404_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2404_, 0, v___x_2403_);
return l_Lean_throwError___at___00Lean_IR_getDecl_spec__0___redArg(v___x_2404_, v_a_2390_, v_a_2391_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_getDecl_x27___boxed(lean_object* v_n_2407_, lean_object* v_decls_2408_, lean_object* v_a_2409_, lean_object* v_a_2410_, lean_object* v_a_2411_){
_start:
{
lean_object* v_res_2412_; 
{
struct lean_results_1 _res = l_Lean_IR_getDecl_x27(v_n_2407_, v_decls_2408_, v_a_2409_, v_a_2410_);
v_res_2412_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2412_, 0, _res.v0);
}
lean_dec(v_a_2410_);
lean_dec_ref(v_a_2409_);
lean_dec_ref(v_decls_2408_);
return v_res_2412_;
}
}
LEAN_EXPORT lean_object* lean_decl_get_sorry_dep(lean_object* v_env_2413_, lean_object* v_declName_2414_){
_start:
{
lean_object* v___x_2418_; 
v___x_2418_ = l_Lean_IR_findEnvDecl(v_env_2413_, v_declName_2414_);
if (lean_obj_tag(v___x_2418_) == 1)
{
lean_object* v_val_2419_; 
v_val_2419_ = lean_ctor_get(v___x_2418_, 0);
lean_inc(v_val_2419_);
lean_dec_ref_known(v___x_2418_, 1);
if (lean_obj_tag(v_val_2419_) == 0)
{
lean_object* v_info_2420_; lean_object* v_sorryDep_x3f_2421_; 
v_info_2420_ = lean_ctor_get(v_val_2419_, 4);
lean_inc_ref(v_info_2420_);
lean_dec_ref_known(v_val_2419_, 5);
v_sorryDep_x3f_2421_ = lean_ctor_get(v_info_2420_, 0);
lean_inc(v_sorryDep_x3f_2421_);
lean_dec_ref(v_info_2420_);
if (lean_obj_tag(v_sorryDep_x3f_2421_) == 1)
{
return v_sorryDep_x3f_2421_;
}
else
{
lean_dec(v_sorryDep_x3f_2421_);
goto v___jp_2415_;
}
}
else
{
lean_dec(v_val_2419_);
goto v___jp_2415_;
}
}
else
{
lean_dec(v___x_2418_);
goto v___jp_2415_;
}
v___jp_2415_:
{
lean_object* v___x_2416_; lean_object* v___x_2417_; 
v___x_2416_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_2413_, v_declName_2414_);
lean_inc(v_declName_2414_);
v___x_2417_ = l_Lean_IR_findRecordedSorryDep_x3f(v_env_2413_, v_declName_2414_, v___x_2416_);
lean_dec(v___x_2416_);
return v___x_2417_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_getSorryDep___boxed(lean_object* v_env_2422_, lean_object* v_declName_2423_){
_start:
{
lean_object* v_res_2424_; 
v_res_2424_ = lean_decl_get_sorry_dep(v_env_2422_, v_declName_2423_);
lean_dec(v_declName_2423_);
lean_dec_ref(v_env_2422_);
return v_res_2424_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getIRExtraConstNames_spec__1(uint8_t v_level_2425_, lean_object* v_env_2426_, uint8_t v_includeDecls_2427_, lean_object* v_as_2428_, size_t v_i_2429_, size_t v_stop_2430_, lean_object* v_b_2431_){
_start:
{
lean_object* v___y_2433_; uint8_t v___x_2437_; 
v___x_2437_ = lean_usize_dec_eq(v_i_2429_, v_stop_2430_);
if (v___x_2437_ == 0)
{
lean_object* v___x_2438_; 
v___x_2438_ = lean_array_uget_borrowed(v_as_2428_, v_i_2429_);
if (v_includeDecls_2427_ == 0)
{
uint8_t v___x_2449_; uint8_t v___x_2450_; 
v___x_2449_ = 1;
v___x_2450_ = l_Lean_Environment_contains(v_env_2426_, v___x_2438_, v___x_2449_);
if (v___x_2450_ == 0)
{
goto v___jp_2439_;
}
else
{
v___y_2433_ = v_b_2431_;
goto v___jp_2432_;
}
}
else
{
goto v___jp_2439_;
}
v___jp_2439_:
{
lean_object* v___x_2440_; lean_object* v___x_2441_; lean_object* v___x_2442_; uint8_t v___x_2443_; 
v___x_2440_ = lean_box(v_level_2425_);
v___x_2441_ = lean_obj_tag_nat(v___x_2440_);
lean_dec(v___x_2440_);
v___x_2442_ = lean_unsigned_to_nat(2u);
v___x_2443_ = lean_nat_dec_eq(v___x_2441_, v___x_2442_);
if (v___x_2443_ == 0)
{
uint8_t v___x_2444_; 
v___x_2444_ = l_Lean_Compiler_LCNF_isDeclPublic(v_env_2426_, v___x_2438_);
if (v___x_2444_ == 0)
{
uint8_t v___x_2445_; 
v___x_2445_ = l_Lean_isDeclMeta(v_env_2426_, v___x_2438_);
if (v___x_2445_ == 0)
{
v___y_2433_ = v_b_2431_;
goto v___jp_2432_;
}
else
{
lean_object* v___x_2446_; 
lean_inc(v___x_2438_);
v___x_2446_ = lean_array_push(v_b_2431_, v___x_2438_);
v___y_2433_ = v___x_2446_;
goto v___jp_2432_;
}
}
else
{
lean_object* v___x_2447_; 
lean_inc(v___x_2438_);
v___x_2447_ = lean_array_push(v_b_2431_, v___x_2438_);
v___y_2433_ = v___x_2447_;
goto v___jp_2432_;
}
}
else
{
lean_object* v___x_2448_; 
lean_inc(v___x_2438_);
v___x_2448_ = lean_array_push(v_b_2431_, v___x_2438_);
v___y_2433_ = v___x_2448_;
goto v___jp_2432_;
}
}
}
else
{
return v_b_2431_;
}
v___jp_2432_:
{
size_t v___x_2434_; size_t v___x_2435_; 
v___x_2434_ = ((size_t)1ULL);
v___x_2435_ = lean_usize_add(v_i_2429_, v___x_2434_);
v_i_2429_ = v___x_2435_;
v_b_2431_ = v___y_2433_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getIRExtraConstNames_spec__1___boxed(lean_object* v_level_2451_, lean_object* v_env_2452_, lean_object* v_includeDecls_2453_, lean_object* v_as_2454_, lean_object* v_i_2455_, lean_object* v_stop_2456_, lean_object* v_b_2457_){
_start:
{
uint8_t v_level_boxed_2458_; uint8_t v_includeDecls_boxed_2459_; size_t v_i_boxed_2460_; size_t v_stop_boxed_2461_; lean_object* v_res_2462_; 
v_level_boxed_2458_ = lean_unbox(v_level_2451_);
v_includeDecls_boxed_2459_ = lean_unbox(v_includeDecls_2453_);
v_i_boxed_2460_ = lean_unbox_usize(v_i_2455_);
lean_dec(v_i_2455_);
v_stop_boxed_2461_ = lean_unbox_usize(v_stop_2456_);
lean_dec(v_stop_2456_);
v_res_2462_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getIRExtraConstNames_spec__1(v_level_boxed_2458_, v_env_2452_, v_includeDecls_boxed_2459_, v_as_2454_, v_i_boxed_2460_, v_stop_boxed_2461_, v_b_2457_);
lean_dec_ref(v_as_2454_);
lean_dec_ref(v_env_2452_);
return v_res_2462_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getIRExtraConstNames_spec__0(size_t v_sz_2463_, size_t v_i_2464_, lean_object* v_bs_2465_){
_start:
{
uint8_t v___x_2466_; 
v___x_2466_ = lean_usize_dec_lt(v_i_2464_, v_sz_2463_);
if (v___x_2466_ == 0)
{
return v_bs_2465_;
}
else
{
lean_object* v_v_2467_; lean_object* v___x_2468_; lean_object* v_bs_x27_2469_; lean_object* v___y_2471_; lean_object* v_f_2476_; 
v_v_2467_ = lean_array_uget(v_bs_2465_, v_i_2464_);
v___x_2468_ = lean_unsigned_to_nat(0u);
v_bs_x27_2469_ = lean_array_uset(v_bs_2465_, v_i_2464_, v___x_2468_);
v_f_2476_ = lean_ctor_get(v_v_2467_, 0);
lean_inc(v_f_2476_);
lean_dec(v_v_2467_);
v___y_2471_ = v_f_2476_;
goto v___jp_2470_;
v___jp_2470_:
{
size_t v___x_2472_; size_t v___x_2473_; lean_object* v___x_2474_; 
v___x_2472_ = ((size_t)1ULL);
v___x_2473_ = lean_usize_add(v_i_2464_, v___x_2472_);
v___x_2474_ = lean_array_uset(v_bs_x27_2469_, v_i_2464_, v___y_2471_);
v_i_2464_ = v___x_2473_;
v_bs_2465_ = v___x_2474_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getIRExtraConstNames_spec__0___boxed(lean_object* v_sz_2477_, lean_object* v_i_2478_, lean_object* v_bs_2479_){
_start:
{
size_t v_sz_boxed_2480_; size_t v_i_boxed_2481_; lean_object* v_res_2482_; 
v_sz_boxed_2480_ = lean_unbox_usize(v_sz_2477_);
lean_dec(v_sz_2477_);
v_i_boxed_2481_ = lean_unbox_usize(v_i_2478_);
lean_dec(v_i_2478_);
v_res_2482_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getIRExtraConstNames_spec__0(v_sz_boxed_2480_, v_i_boxed_2481_, v_bs_2479_);
return v_res_2482_;
}
}
LEAN_EXPORT lean_object* lean_get_ir_extra_const_names(lean_object* v_env_2485_, uint8_t v_level_2486_, uint8_t v_includeDecls_2487_){
_start:
{
lean_object* v___x_2488_; lean_object* v_toEnvExtension_2489_; lean_object* v_asyncMode_2490_; lean_object* v___x_2491_; lean_object* v___x_2492_; lean_object* v___x_2493_; lean_object* v___x_2494_; uint8_t v___x_2495_; lean_object* v_env_2496_; lean_object* v___x_2497_; lean_object* v___x_2498_; size_t v_sz_2499_; size_t v___x_2500_; lean_object* v___x_2501_; lean_object* v___x_2502_; lean_object* v___x_2503_; uint8_t v___x_2504_; 
v___x_2488_ = l_Lean_IR_declMapExt;
v_toEnvExtension_2489_ = lean_ctor_get(v___x_2488_, 0);
v_asyncMode_2490_ = lean_ctor_get(v_toEnvExtension_2489_, 2);
v___x_2491_ = lean_obj_once(&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0, &l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0_once, _init_l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0);
v___x_2492_ = lean_box(v_level_2486_);
v___x_2493_ = lean_obj_tag_nat(v___x_2492_);
lean_dec(v___x_2492_);
v___x_2494_ = lean_unsigned_to_nat(0u);
v___x_2495_ = lean_nat_dec_eq(v___x_2493_, v___x_2494_);
v_env_2496_ = l_Lean_Environment_setExporting(v_env_2485_, v___x_2495_);
v___x_2497_ = l_Lean_SimplePersistentEnvExtension_getEntries___redArg(v___x_2491_, v___x_2488_, v_env_2496_, v_asyncMode_2490_);
v___x_2498_ = lean_array_mk(v___x_2497_);
v_sz_2499_ = lean_array_size(v___x_2498_);
v___x_2500_ = ((size_t)0ULL);
v___x_2501_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getIRExtraConstNames_spec__0(v_sz_2499_, v___x_2500_, v___x_2498_);
v___x_2502_ = lean_array_get_size(v___x_2501_);
v___x_2503_ = ((lean_object*)(l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getIRExtraConstNames___closed__0));
v___x_2504_ = lean_nat_dec_lt(v___x_2494_, v___x_2502_);
if (v___x_2504_ == 0)
{
lean_dec_ref(v___x_2501_);
lean_dec_ref(v_env_2496_);
return v___x_2503_;
}
else
{
size_t v___x_2505_; lean_object* v___x_2506_; 
v___x_2505_ = lean_usize_of_nat(v___x_2502_);
v___x_2506_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getIRExtraConstNames_spec__1(v_level_2486_, v_env_2496_, v_includeDecls_2487_, v___x_2501_, v___x_2500_, v___x_2505_, v___x_2503_);
lean_dec_ref(v___x_2501_);
lean_dec_ref(v_env_2496_);
return v___x_2506_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getIRExtraConstNames___boxed(lean_object* v_env_2507_, lean_object* v_level_2508_, lean_object* v_includeDecls_2509_){
_start:
{
uint8_t v_level_boxed_2510_; uint8_t v_includeDecls_boxed_2511_; lean_object* v_res_2512_; 
v_level_boxed_2510_ = lean_unbox(v_level_2508_);
v_includeDecls_boxed_2511_ = lean_unbox(v_includeDecls_2509_);
v_res_2512_ = lean_get_ir_extra_const_names(v_env_2507_, v_level_boxed_2510_, v_includeDecls_boxed_2511_);
return v_res_2512_;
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
res = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_IR_declMapExt = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_IR_declMapExt);
lean_dec_ref(res);
res = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2____boxed(lean_box(0));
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
